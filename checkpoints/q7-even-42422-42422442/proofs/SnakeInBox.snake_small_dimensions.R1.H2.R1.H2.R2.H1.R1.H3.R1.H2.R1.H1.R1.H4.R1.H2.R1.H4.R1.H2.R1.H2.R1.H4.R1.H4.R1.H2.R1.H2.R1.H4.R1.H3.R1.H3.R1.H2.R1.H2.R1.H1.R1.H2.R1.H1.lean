import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 15100797073) (lf 94568603549726) (lf 15100797073) (lf 15100797073)) (node (lf 4362592303) (lf 972867689868099620) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 8560181044298291658772) (lf 1990851) (lf 1990851))) (node (node (lf 4899086345) (lf 783715955829489692) (lf 4899086345) (lf 4899086345)) (node (lf 26940786647049) (lf 7822230229749414133804) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 828739306377019400) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788191944442740780) (lf 7969885242734605287460) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 87420906365063) (lf 963875884313002048) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 138550545711156) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852466261) (lf 8560262102494514708488) (lf 7852466261) (lf 7852466261)) (node (lf 7986815065) (lf 1044943972181082182) (lf 7986815065) (lf 7986815065))) (node (node (lf 954862087049461892) (lf 8265042144118633463824) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 1062934733338279944) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 8707836057283482812428) (lf 123159866671304) (lf 123159866671304)) (lf 3522845))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 105563719991326) (lf 1368227) (lf 1368227)) (node (lf 4362592305) (lf 1098969578946330662) (lf 4362592305) (lf 4362592305)) (node (lf 15906676901) (lf 7305649325995941199894) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 1134996726899245086) (lf 1138699) (lf 1138699)) (node (lf 1044928033423917192) (lf 9298113870836938735660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 666607514862911496) (lf 1925323) (lf 1925323)) (node (lf 201218077802542) (lf 9076843009546522525732) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 26939175854093) (lf 14228676692) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 7822338327135587500096) (lf 26941055115281) (lf 26941055115281)) (node (lf 1761367) (lf 6124985642184786214924) (lf 1761367) (lf 1761367)) (lf 139104597278908)) (node (node (lf 118209782210711) (lf 86871887822876) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 1044920335097200652) (lf 106115288719529) (lf 106115288719529)) (node (lf 120960373571738) (lf 9002749776382260445198) (lf 120960373571738) (lf 120960373571738)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 8264916056523206393896) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 127555698122856) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1107986673470193686) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 918828892922937388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 7896107279136445759534) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 738665111048454152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566549) (lf 1098969576328790054) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956873) (lf 7526983229984559317008) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412517) (lf 9298113886230101524552) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 828752500785184780) (lf 135804250415255) (lf 135804250415255)) (lf 3326211)) (node (node (lf 237595) (lf 8264952078723155656732) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 1071941932995690510) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 972855590743834638) (lf 16980353237) (lf 16980353237)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 774708755769425936) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 135250333057104) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 9002758795676143108132) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7526974222789667537028) (lf 864790095440904244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 8265006135112823734324) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791060552) (lf 1098953083654111240) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041811574325428) (lf 129749620490288) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46731190509587) (lf 7527055287578597376016) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 123159664394326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729175) (lf 972854491231944716) (lf 729175) (lf 729175)) (lf 3375377)) (node (node (lf 12684861581) (lf 8265096193911231774748) (lf 12684861581) (lf 12684861581)) (node (lf 8389107765) (lf 1107970730417373204) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 8560027921910960783380) (lf 876645) (lf 876645)) (lf 3293509)))) (node (node (node (node (lf 9518673074317735018500) (lf 3424599) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15101075613) (lf 7379508364282998194206) (lf 15101075613) (lf 15101075613)) (node (lf 4228243487) (lf 1062939682415673380) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1098959680724140052) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 900805692213190684) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335525) (lf 100067101294636) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 9002641686692668473352) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 9076689887159191650340) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671497359) (lf 13087801408) (lf 10671497359) (lf 10671497359)) (node (lf 855780147877691534) (lf 7822338321638029361206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 9076842994153359736840) (lf 134704738771155) (lf 134704738771155)) (node (lf 860249) (lf 1107994367903793222) (lf 860249) (lf 860249))) (node (node (lf 3691241495) (lf 7896161305839299887120) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 698136016963354636) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 828743704826249230) (lf 778323) (lf 778323)) (lf 3473695))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 8265060166213724373022) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 10402529328) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 8781388851895389683734) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 810740302842593320) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 5436448843) (lf 8559955857719852957704) (lf 5436448843) (lf 5436448843)) (node (lf 1958119) (lf 972868784883105830) (lf 1958119) (lf 1958119))) (node (node (lf 44533509398543) (lf 15033983072) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 116561118134336) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 65427317907527) (lf 666609716033650700) (lf 65427317907527) (lf 65427317907527)) (lf 16510730430)) (node (node (lf 963870386419851410) (lf 7527028272577902870556) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717040857256) (lf 1107970729880502284) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389402717) (lf 101164599607310) (lf 8389402717) (lf 8389402717)) (lf 3359023))) (node (node (node (lf 738671712145571973) (lf 3187075) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8412526037914533249156) (lf 7822230227550390878248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504451858438) (lf 108859906195526) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911015) (lf 1044917583902015510) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 11544059948) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421184014633310388236) (lf 112161863598126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624729743) (lf 828753600028393480) (lf 13624729743) (lf 13624729743)) (node (lf 68727329169461) (lf 12348686384) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675923) (lf 7379454313390888255504) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764785684) (lf 8265096220299510841420) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116066455) (lf 8560027917512914272268) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 738675560972320788) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1098956382189256718) (lf 16980353181) (lf 16980353181)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 819744752043212816) (lf 10134610055) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 8265096200508301541416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 1062977065811017832) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 90165322580004) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980976582788) (lf 13087703092) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189316623) (lf 7822320306140008218676) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791027728) (lf 1044936277747367944) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880247) (lf 1108016358136594480) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 7379508356586416799760) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 698134917183275016) (lf 1499191) (lf 1499191)) (node (lf 729173) (lf 101164465651724) (lf 729173) (lf 729173)) (lf 3277077)) (node (node (lf 10551816850382935736334) (lf 123155772080156) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 891797948437413910) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 747678907372978196) (lf 1892581) (lf 1892581)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 123158188507292) (lf 7084369466302363254814) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581247) (lf 91269867372582) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 9002983966861419020308) (lf 893029) (lf 893029))) (node (node (lf 110512261111941) (lf 10940022812) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160359) (lf 109962706092076) (lf 128105521160359) (lf 128105521160359)) (node (lf 127556839325832) (lf 828740405888663560) (lf 127556839325832) (lf 127556839325832)) (node (lf 1135037413930598604) (lf 1071946878650286116) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 963880277192015907) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 116560447045686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237781) (lf 6124958620587021942796) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007723) (lf 1071975465952673872) (lf 1007723) (lf 1007723))) (node (node (lf 47832446984211) (lf 123154966773776) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 738675560435449868) (lf 105015642742935) (lf 105015642742935)) (node (lf 679963) (lf 6125057700878335901710) (lf 679963) (lf 679963)) (lf 3227941))) (node (node (node (lf 73733) (lf 3309933) (lf 73733) (lf 73733)) (node (lf 88255274414891845003001860) (lf 8265105202209998159902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 130852286480432) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 101165136478230) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 1008913530189774888) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 7527091332868290822190) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 828744803935240200) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 1044936279760633894) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 6198808649475800924176) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 9002677717688710758412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1024097)) (node (node (lf 1543675913) (lf 7527046286976412385308) (lf 1543675913) (lf 1543675913)) (node (lf 499763) (lf 747682759824424974) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1044913185855242254) (lf 8389369933) (lf 8389369933)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 25841275035655) (lf 7896026211044618059816) (lf 25841275035655) (lf 25841275035655)) (node (lf 13490512007) (lf 1071965573368102982) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 8707908120375079010326) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 900815593925050414) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 8265105211006091182126) (lf 130303739125925) (lf 130303739125925)) (node (lf 13557612686) (lf 8560036922513145774088) (lf 13557612686) (lf 13557612686)) (node (lf 139104664461525) (lf 134152767569968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 8264898028930557345808) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 123158993305676) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108004270018969750) (lf 747674507178983436) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3293449)) (node (node (lf 33537050976269) (lf 7527172387765978988572) (lf 33537050976269) (lf 33537050976269)) (node (lf 855787295240175770) (lf 101165472841748) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054815) (lf 675621311187435540) (lf 6376054815) (lf 6376054815)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 954852740864573456) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 123156577386536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 1071986464089030764) (lf 7047094345) (lf 7047094345)) (node (lf 15906726059) (lf 1071946878650023972) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 954863187500105782) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 7822338320538517733428) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430150867) (lf 8707754990291166740488) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 118759604551760) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 7527091316375616405520) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 738675560167014408) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509781) (lf 891789697402585100) (lf 123709622509781) (lf 123709622509781)) (lf 3424537)) (node (node (lf 10671546511) (lf 6641584558137745408030) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 1062934734277804054) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1062930883168043028) (lf 1876131) (lf 1876131)) (lf 3539273)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 9297978755151535980574) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 972868789379727398) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 9076897043945958047764) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454313395251101828) (lf 864780749256523806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 8265060173910305767468) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 9002650693891923230728) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 8781623046772594769956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 13691543628) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622121) (lf 9298167919530025418806) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406036) (lf 7969633027961332547596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664527069) (lf 1071986461069115472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 118208171532435) (lf 6641539521041959993372) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 891797947766325260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 738668409583337486) (lf 1810587) (lf 1810587)) (lf 3162407))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 138549069316126) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857270788) (lf 12348686363) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7986798631) (lf 891813891356016662) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 878297596391964716) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 8265006131814288850990) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 9002686722688942260232) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 972868784883367974) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750792) (lf 7822122127965194256400) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308920467) (lf 112163608428616) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415315) (lf 8559964867118130970636) (lf 135804250415315) (lf 135804250415315)) (lf 3195139)) (node (node (lf 153937533648916) (lf 8264925057125391384604) (lf 153937533648916) (lf 153937533648916)) (node (lf 417835) (lf 85221681266702) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 972878684111962126) (lf 15101305037) (lf 15101305037)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 734172510832263184) (lf 4764852231) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 7527172394363048755240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777927) (lf 127553751547984) (lf 15503777927) (lf 15503777927)) (node (lf 128108474212521) (lf 747687703466000420) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112710479093893) (lf 1008901984982138926) (lf 112710479093893) (lf 112710479093893)) (node (lf 846771849111306380) (lf 138550143057966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 74772159791112) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980628) (lf 1062958370958917680) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 7379472327789397770256) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 8560036924712169029644) (lf 5973401685) (lf 5973401685)) (lf 3162383)) (node (node (lf 10478164998020038606860) (lf 7822338307344378200092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 1044920335634071572) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 738671705970737172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567))) (node (node (node (lf 1140924423) (lf 13087408144) (lf 1140924423) (lf 1140924423)) (node (lf 57727112241189) (lf 7527055302971760164908) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 5239505895649074839560) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 101166076264484) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 13087719478) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 9298113875234985246772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1062924286098538504) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 135252279214160) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283269) (lf 105562780467216) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 891797947497889800) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008925627905638600) (lf 1044912086343876620) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3391773)) (node (node (lf 10671595665) (lf 8264898036627138740254) (lf 10671595665) (lf 10671595665)) (node (lf 16980091053) (lf 90170355744804) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 972878684514615316) (lf 1892515) (lf 1892515)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 15101075615) (lf 7084333437505344225310) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 1044925280483049499) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 972858889278717972) (lf 1990819) (lf 1990819))) (node (node (lf 4899282953) (lf 810737553593761820) (lf 4899282953) (lf 4899282953)) (node (lf 57727649128485) (lf 8264952087519248678956) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 630578719991365640) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127639757) (lf 8560181053094384680996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 1008911880586788928) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 8265006136212335362102) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385237) (lf 9002983960264349253640) (lf 5973385237) (lf 5973385237)) (node (lf 958569) (lf 1062958370958999622) (lf 958569) (lf 958569))) (node (node (lf 954862087519248516) (lf 109960827043856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091735) (lf 1071941932593037320) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 9076842996352382992396) (lf 778333) (lf 778333)) (lf 3359007))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 7822320294045380313118) (lf 1400995) (lf 1400995)) (node (lf 4362575921) (lf 1107976778201088038) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 738672807629848598) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 774711505823563816) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468488) (lf 117659287601196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663115) (lf 828743704423596040) (lf 1663115) (lf 1663115)) (node (lf 1958123) (lf 9076870031144286797860) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898509) (lf 1135023665269669972) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 8265060184905422045248) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426915254343) (lf 666609713886167052) (lf 65426915254343) (lf 65426915254343)) (lf 139104060407996)) (node (node (lf 118209782145159) (lf 9297870667660967264284) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703145) (lf 1062934733606715404) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 9076536752677232869390) (lf 1810525) (lf 1810525)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 7379481348182792060968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468229559387750471) (lf 129754721378412) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257831) (lf 891795194960723990) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 918841537910636588) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 109962840309806) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 8560027915313891016712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566517) (lf 1107976775717748774) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731940489) (lf 86871082516496) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 117661166649416) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 7305649320498383061004) (lf 135804116164807) (lf 135804116164807)) (lf 3350935)) (node (node (lf 253979) (lf 98966515908636) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 1098963530759962638) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1044913185855504398) (lf 14832803997) (lf 14832803997)) (lf 3473719))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 9298059825442386935848) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028807) (lf 1044953871208480856) (lf 7047028807) (lf 7047028807)) (node (lf 128108541313192) (lf 9076545771971115532324) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7527046280383705464964) (lf 954862087988478004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 891813890416492552) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 130849266335792) (lf 2023543) (lf 2023543))) (node (node (lf 3557007381) (lf 7895990169053459496976) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 138552827412566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1044912086343614476) (lf 6510288981) (lf 6510288981)) (lf 3408145)) (node (node (lf 14832345229) (lf 116558702215196) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 738675561106538518) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 9002749779680795328532) (lf 827427) (lf 827427)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 15101075601) (lf 7822230222052832739358) (lf 15101075601) (lf 15101075601)) (node (lf 12953575607) (lf 1071946881670430756) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1107966880113098772) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111943) (lf 918841536836894748) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 7527136367765052981292) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 5460875831733246869512) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 972867685371740196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 1135012670153392192) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 8265060179407863906358) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 5460875833932270125068) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693418338862825560) (lf 8560262136579375169606) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5838725143) (lf 116557896908816) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669463) (lf 698139315498287116) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 666610815545278478) (lf 778315) (lf 778315)) (lf 3490079))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 112160789856286) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304824) (lf 118757658394672) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 747680004737122326) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 900812289282998307) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 8264952088618760306734) (lf 11745468587) (lf 11745468587)) (node (lf 5167996941) (lf 9002677715489687502856) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 1044926379994775590) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 1135030262339436640) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 9298113881832055013440) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 7969660049559096819724) (lf 52232641372183) (lf 52232641372183)) (lf 2015422)) (node (node (lf 963870385950048390) (lf 8264898035527627112476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 698139315632504846) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321693) (lf 891790796242944014) (lf 6510321693) (lf 6510321693)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 8264952085320225423400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229559387742214) (lf 972886381565771846) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781959) (lf 1062931982679932950) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 1135001675037114412) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 8265096203806836424750) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040681615) (lf 7305658325498614562824) (lf 16040681615) (lf 16040681615)) (node (lf 139104664576213) (lf 118759604551728) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82814444134824463330082835) (lf 7527028265980833103888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363716799950764670996) (lf 116561923440716) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1108004270019068102) (lf 8781388846397831544844) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178761)) (node (node (lf 1269907) (lf 8265006121918684200988) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 747682760227078164) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 8560262105793049591822) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 116559507521576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 1071984265065775208) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 972867685371478052) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 1135006073083625524) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 8265042163909842763828) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396644407632368042000) (lf 891787498379329544) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 135805995245751) (lf 108863999836230) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 83418980840616371454885892) (lf 7822230214356251344912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 30239992635415) (lf 698136016694919176) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 972878683977744396) (lf 6510288969) (lf 6510288969)) (lf 3277079)) (node (node (lf 10551960965571011592206) (lf 9298167905236374257692) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 85222218137622) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 101165002260500) (lf 1925349) (lf 1925349)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 1008911880251736208) (lf 7527091324072197799966) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12819292335) (lf 101166211096614) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 9003056024455457079316) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 13087506460) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 9298059827641410191404) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258696) (lf 639585919246123016) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135037413930598572) (lf 1098968476817162276) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911367) (lf 13423370312) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365801) (lf 8265105215404137693238) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771093) (lf 639588116121894924) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566573) (lf 1098997064119550032) (lf 8389566573) (lf 8389566573))) (node (node (lf 47832447049751) (lf 138548129792016) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 747682759690207244) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 738668407435853838) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 117658348077086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5704884297) (lf 134150821412912) (lf 5704884297) (lf 5704884297)) (node (lf 7449927751) (lf 82468741185558) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 11275624488) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772016811) (lf 8264961095818015064110) (lf 15772016811) (lf 15772016811)) (node (lf 7315628109) (lf 7305586267904576503816) (lf 7315628109) (lf 7315628109)) (node (lf 16443662547) (lf 891803991053746214) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244958226898321416) (lf 6420169578360718196752) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16308936883) (lf 9298167925027583557696) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 6051207673089068548108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024065)) (node (node (lf 5972877333) (lf 8264916049926136627228) (lf 5972877333) (lf 5972877333)) (node (lf 499755) (lf 85221681004558) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 1062927584633159694) (lf 6241755165) (lf 6241755165)) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 8264961092519480180776) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 1098987171132375110) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047028777) (lf 747687701318516772) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479126669) (lf 918829992434565166) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 117659421818926) (lf 130303739125901) (lf 130303739125901)) (node (lf 15973564558) (lf 9002758780282980319240) (lf 15973564558) (lf 15973564558)) (node (lf 139104664461493) (lf 108857020432432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 92368640737296) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 9298167931624653324364) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 828753600296828940) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217)) (node (node (lf 10478020865789331144716) (lf 7822320292945868685340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 891797948303196180) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 675621313334919188) (lf 1843297) (lf 1843297)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 963859940119330832) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 9298167911833444024360) (lf 1384489) (lf 1384489)) (node (lf 5436416009) (lf 1099008061853302892) (lf 5436416009) (lf 5436416009)) (node (lf 16040943819) (lf 1098968476816900132) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 963870386754863158) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 9002902895471056437256) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 127555697705040) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626117) (lf 7896026197850478526480) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544503578662) (lf 747682759421771784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764553) (lf 8560181039900245147660) (lf 119311441764553) (lf 119311441764553)) (lf 3490073)) (node (node (lf 12819095703) (lf 7379454321087469649950) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 1071941933532561430) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1098959680723877908) (lf 1925351) (lf 1925351)) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 7822284265248361283614) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 1044926383417786406) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 6125057705276382412822) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 954852741804097566) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128105521160329) (lf 112161729380396) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679563) (lf 5534689829625983565832) (lf 1679563) (lf 1679563)) (node (lf 1135037413527748780) (lf 9076770951952484466724) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6420178585566483398790) (lf 13691805772) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189333009) (lf 138550679928886) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098997070630109332) (lf 8559928838321111941132) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664527037) (lf 1099008059235991632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118209782145171) (lf 7084261378811794538524) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 85221547048972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 7969732108252646506510) (lf 1728715) (lf 1728715)) (lf 3211559))) (node (node (node (lf 303109) (lf 3342703) (lf 303109) (lf 303109)) (node (lf 99517145063557) (lf 6420241649148895789096) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459221259950292996) (lf 12349300816) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 6912794663) (lf 101165136740374) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 810742501865848876) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 105564793733166) (lf 24741897609229) (lf 24741897609229)) (node (lf 129757137707210) (lf 6125057697579801018376) (lf 129757137707210) (lf 129757137707210)) (node (lf 1108019665060905138) (lf 1044926379995037734) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10035389090457605734408) (lf 85771570872336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929043885775664726162) (lf 9298077857433082495048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 8707538819708075819020) (lf 119311441748119) (lf 119311441748119)) (lf 3219847)) (node (node (lf 153937533648904) (lf 95667980976156) (lf 153937533648904) (lf 153937533648904)) (node (lf 94905178124558540946620442) (lf 972862741193359374) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 1044936278150021134) (lf 16980386013) (lf 16980386013)) (lf 3506485))) (node (node (node (lf 2617434119) (lf 734173610343907344) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 7822320299542938452008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 129752774836304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 7969741127546529169444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 1008913530592428078) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 8264961099116549947444) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388905489) (lf 972852292208689160) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135041812513980596) (lf 1098987168514752560) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946329107) (lf 7527046280379342618640) (lf 1946329107) (lf 1946329107)) (node (lf 134702591025317) (lf 123159530176596) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 101164465389580) (lf 5973401685) (lf 5973401685)) (lf 3211535)) (node (node (lf 85837127663780156267462668) (lf 8265060165114212745244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 1062934734143586324) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 828752501322055700) (lf 15101305049) (lf 15101305049)) (lf 3178821))) (node (node (node (lf 2751537159) (lf 1134996725959720976) (lf 2751537159) (lf 2751537159)) (node (lf 26940786663433) (lf 8264925065921484406828) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333810761) (lf 5460866824533992112136) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792233005) (lf 972878685588357156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448981879765196810) (lf 1135007172595253302) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 91277957943849737030778894) (lf 117659824472116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 1071931485487497224) (lf 16309182611) (lf 16309182611)) (node (lf 7986913369) (lf 1044953873154637912) (lf 7986913369) (lf 7986913369))) (node (node (lf 810733704834072708) (lf 7527172381168909221904) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 85221278613512) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687700) (lf 1062926485121794060) (lf 123159866687700) (lf 123159866687700)) (lf 3440925)) (node (node (lf 12953313437) (lf 92369580261406) (lf 12953313437) (lf 12953313437)) (node (lf 16980091037) (lf 101166076878884) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1062950677062189076) (lf 1990891) (lf 1990891)) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 90119) (lf 90119)) (node (lf 12953297041) (lf 7379481342685233922078) (lf 12953297041) (lf 12953297041)) (node (lf 4228309039) (lf 1044925283906158628) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1044916484390387732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605864921497911300) (lf 819744752848519196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 7969624018563054534664) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639725) (lf 8707755005684329529380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956871) (lf 1008913531800387648) (lf 9731956871) (lf 9731956871)) (node (lf 131404458746023) (lf 105565330604086) (lf 131404458746023) (lf 131404458746023)) (node (lf 7852433429) (lf 8707908112678497615880) (lf 7852433429) (lf 7852433429)) (node (lf 958553) (lf 1071965570347958342) (lf 958553) (lf 958553))) (node (node (lf 1237015) (lf 9298059812248247402512) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 1098963530357309448) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 6051198666989325418510) (lf 761939) (lf 761939)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 12349300784) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1099008067021611172) (lf 7969732112650693017622) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9597722763) (lf 783718705078321192) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962452104) (lf 123156845821996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772246155) (lf 7305577260705321746440) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 101166210220070) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854089) (lf 14362632278) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 112163071557696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 828743704692031500) (lf 48934106488855) (lf 48934106488855)) (lf 1139544861982818492)) (node (node (lf 819742003734659206) (lf 6346436651858344083484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864792845495992488) (lf 1071941932861472780) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 747675606690611214) (lf 6510321749) (lf 6510321749)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 8264925063722461151272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1468220762355195910) (lf 130854233006190) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577847527) (lf 8560181045397803286550) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 954857689941966892) (lf 112709673787531) (lf 112709673787531)) (node (lf 90671650296583557193433100) (lf 9298059828740921819182) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129757137707148) (lf 9002749773083725561864) (lf 129757137707148) (lf 129757137707148)) (node (lf 7852564533) (lf 8560262118987189125158) (lf 7852564533) (lf 7852564533))) (node (node (lf 79724123619464) (lf 6346436645261274316816) (lf 79724123619464) (lf 79724123619464)) (node (lf 11363464594523139899412) (lf 9298122893429356281928) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211661586583) (lf 738667310071709708) (lf 118211661586583) (lf 118211661586583)) (lf 3449251)) (node (node (lf 221203) (lf 9297969746852769595420) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 1107970730014720014) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1062927584633421838) (lf 16980353229) (lf 16980353229)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 11208302727) (lf 11208302727)) (node (lf 127004935774343) (lf 7822338313941447966760) (lf 127004935774343) (lf 127004935774343)) (node (lf 4899528713) (lf 1062968269717995608) (lf 4899528713) (lf 4899528713)) (node (lf 128108407095464) (lf 101166076002340) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7527046286980976582794) (lf 1008905283517022260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189349415) (lf 9298023803242437673012) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513254010118275088) (lf 101164197216264) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986667575) (lf 134148203872304) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704491029) (lf 95667175669776) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 138553498501216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 1098955282677366796) (lf 6510288981) (lf 6510288981)) (lf 3457297)) (node (node (lf 8117414155484147122316) (lf 9298113862040845713436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 747682760361295894) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 9076536755975767752724) (lf 843811) (lf 843811)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 105563720745104) (lf 98966650126366) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953575599) (lf 1098968479434702884) (lf 12953575599) (lf 12953575599)) (node (lf 860261) (lf 8560262109091584475156) (lf 860261) (lf 860261))) (node (node (lf 92918464454789) (lf 954852741669879836) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402149) (lf 105564659515436) (lf 128104447402149) (lf 128104447402149)) (node (lf 127557845983430) (lf 5534662808028219293704) (lf 127557845983430) (lf 127557845983430)) (node (lf 130307497500845) (lf 1044925280483409956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 918844280247222307) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 112162400469046) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 5534662810227242549260) (lf 134704470319253) (lf 134704470319253)) (node (lf 1024123) (lf 1044953867785797712) (lf 1024123) (lf 1024123))) (node (node (lf 5838921751) (lf 8265105194513416765456) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 666609718919331852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 6051207674188580175886) (lf 1007711) (lf 1007711)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 116558836432926) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 127553751547952) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 7305658333195195957270) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 918841537642201128) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 98967723868206) (lf 11611234443) (lf 11611234443)) (node (lf 7315529805) (lf 6124994647185017716744) (lf 7315529805) (lf 7315529805)) (node (lf 16040911023) (lf 1098969576328527910) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 16912769148) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 8265105220901695832128) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 8559955859918876213260) (lf 65426780905495) (lf 65426780905495)) (lf 1949886)) (node (node (lf 963870386419851398) (lf 92369446043676) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532881064) (lf 698140415144149006) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369941) (lf 78070694674446) (lf 8389369941) (lf 8389369941)) (lf 3506479))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1044943975603830854) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 1098960780235767830) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 819750800632234030) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 116559910174766) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040648847) (lf 747672310303211528) (lf 16040648847) (lf 16040648847)) (node (lf 139104664576181) (lf 127555697705008) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 7822176171160722800656) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 9298113888429124780108) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 9002749775282748817420) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211529)) (node (node (lf 1269899) (lf 105563585773596) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 85222083657748) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 9002983963562884136974) (lf 6510338135) (lf 6510338135)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 918813493921341456) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 8265105207707556298792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1099005862830047336) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1044925280483147812) (lf 16040960235) (lf 16040960235))) (node (node (lf 25839664226315) (lf 864791194952532022) (lf 25839664226315) (lf 25839664226315)) (node (lf 34637904994319) (lf 109963242962996) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 972886383511928902) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 98965710602256) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 698139315229851656) (lf 34638307581975) (lf 34638307581975)) (node (lf 794713) (lf 1044936278015803404) (lf 794713) (lf 794713)) (lf 3375385)) (node (node (lf 10551960982613777399830) (lf 138548935098396) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 972862741730230294) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 81369229557780) (lf 1990885) (lf 1990885)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 123158188507280) (lf 8264961087021922041886) (lf 123158188507280) (lf 123158188507280)) (node (lf 12819292319) (lf 891803996086911014) (lf 12819292319) (lf 12819292319)) (node (lf 958565) (lf 9076843000750429503508) (lf 958565) (lf 958565))) (node (node (lf 756683911430455428) (lf 1134996726765027356) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168319113) (lf 7822338316140471222316) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874296258696) (lf 7969633025762309292040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1067481769849749676) (lf 1107975676206120996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671480967) (lf 1135017068199903304) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622125) (lf 117659958689846) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269854716114) (lf 828740406157099020) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8389501021) (lf 1062977062656868432) (lf 8389501021) (lf 8389501021))) (node (node (lf 84023517546408279781031942) (lf 6198817663272125448220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 85221546786828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 828752500919402510) (lf 1810643) (lf 1810643)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 123155906297886) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167980549) (lf 135250333057072) (lf 5167980549) (lf 5167980549)) (node (lf 7449927719) (lf 972859988790083606) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 1134999476013858856) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 100067235512366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315496973) (lf 675614716265152520) (lf 7315496973) (lf 7315496973)) (node (lf 16443662515) (lf 7969885243834116915238) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 6641530507245635469328) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 138551351017536) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 675616913140924428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 794689)) (node (node (lf 5972877321) (lf 94568469331996) (lf 5972877321) (lf 5972877321)) (node (lf 1007677) (lf 101165472792590) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 1098956382188994574) (lf 8389369885) (lf 8389369885)) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 8265006128515753967656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909063) (lf 1107994370387132486) (lf 15503909063) (lf 15503909063)) (node (lf 13282128667113555558440) (lf 828753601907441700) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 918841538044854318) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 123156980039726) (lf 130304812884133) (lf 130304812884133)) (node (lf 15973531790) (lf 101164196954120) (lf 15973531790) (lf 15973531790)) (node (lf 139104664330421) (lf 972886377069330480) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 6420241635954756255760) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 138552156323916) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 747674509326467084) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 10478164980977407000588) (lf 109961632350236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 85222083919892) (lf 4362575925) (lf 4362575925)) (node (lf 6510321745) (lf 9002686729286012026900) (lf 6510321745) (lf 6510321745)) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 1008895936393117712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 138549740404776) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047159881) (lf 1099009161364930670) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 1107975676205858852) (lf 16040943787) (lf 16040943787))) (node (node (lf 81604190059559036492267526) (lf 1008913531129298998) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91276186993368266130636814) (lf 8265096207105371308084) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 972852292208951304) (lf 14295916691) (lf 14295916691)) (node (lf 1112522164304265398) (lf 129754720993360) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108525670533) (lf 100065222246416) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 85221278351368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 8707754992490189996044) (lf 123709622509769) (lf 123709622509769)) (lf 3522841)) (node (node (lf 12819095695) (lf 7527028273677414498334) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 1098963531296833558) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 891813891221798932) (lf 1990887) (lf 1990887)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 7896071241543333707806) (lf 417827) (lf 417827)) (node (lf 1564831) (lf 1062940781927301158) (lf 1564831) (lf 1564831)) (node (lf 15638241445) (lf 738672805482364950) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294115631238) (lf 10940039198) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 828755251310133384) (lf 9298077842039919706156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772262603) (lf 6051198663690790535176) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8781695104366632828964) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1008922875703066708) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 109964048269376) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364884) (lf 5534689831825006821388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104597410012) (lf 1099009158747635792) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 100615985488007) (lf 7526983236581629083676) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 972862741059141644) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 8560027918612425900046) (lf 1728667) (lf 1728667)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 7527046293573482151976) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459221260487163908) (lf 12349038672) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040927463) (lf 972878684648833046) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 819749701120606252) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 7527172397661583638574) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960038027404) (lf 738665108900970504) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007157) (lf 1062940778772955174) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 6198817656675055681552) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 8265096218100487585864) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 6125057699778824273932) (lf 135804250415303) (lf 135804250415303)) (lf 3227907)) (node (node (lf 153937533632520) (lf 7379508363183486566428) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564861) (lf 1044920335231418382) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 891790796914212878) (lf 15101304989) (lf 15101304989)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 756694357259911184) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 7896107275837910876200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 130852286480464) (lf 1646665) (lf 1646665)) (node (lf 128108541542568) (lf 8560036937906308562980) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552966797) (lf 11678277678) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 100067638165556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 1044909887320358920) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041812513849524) (lf 118753162035248) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5704425491) (lf 94567664025616) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025301) (lf 9298167936022699835476) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 891789696731316236) (lf 6510288983) (lf 6510288983)) (lf 3244303)) (node (node (lf 10537312397) (lf 112160655638556) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 1071941933398343700) (lf 4094074925) (lf 4094074925)) (node (lf 15101296856) (lf 7305649324896429572116) (lf 15101296856) (lf 15101296856)) (lf 3195205))) (node (node (node (lf 4899020807) (lf 756694358065217564) (lf 4899020807) (lf 4899020807)) (node (lf 57727649128487) (lf 95669054717996) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852041) (lf 5534653800828964536328) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429788191944845590572) (lf 1044936279626416164) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879765196806) (lf 918839888039215168) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 96218744414351) (lf 123157382692916) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1098953083654373384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974953) (lf 1098997068683182168) (lf 974953) (lf 974953))) (node (node (lf 954848892909928580) (lf 7822320286348798918672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 972862740790706184) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374647496) (lf 1098955282677628940) (lf 119311374647496) (lf 119311374647496)) (lf 3473693)) (node (node (lf 15100797085) (lf 9297915704756752678942) (lf 15100797085) (lf 15100797085)) (node (lf 1564735) (lf 891802896575283236) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1098979474081218580) (lf 1925315) (lf 1925315)) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 15100780689) (lf 95668115193886) (lf 15100780689) (lf 15100780689)) (node (lf 4228309023) (lf 1044925281758674980) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 1062930883168305172) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 864780749122306076) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 8264961094718503436332) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125705) (lf 8559919828922833928200) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900154029) (lf 9002902910864219226148) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938927759) (lf 12886237248) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 109963377180726) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 9003056017858387312648) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597337) (lf 1098987168514834502) (lf 7852597337) (lf 7852597337))) (node (node (lf 2080563219) (lf 112159850332176) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 1107970729612066824) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 666610813397794830) (lf 1007709) (lf 1007709)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 9298059819944828796958) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 108862053597232) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 8560027923010472411158) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 878297596123529256) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 9298167914032467279916) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 666607517010395144) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 91264834207782) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 15033720928) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132681310224) (lf 8265096213702441074752) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 65426915254295) (lf 7305577262904345001996) (lf 65426915254295) (lf 65426915254295)) (lf 2015470)) (node (node (lf 963857191810515078) (lf 7379454319987958022172) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532897460) (lf 1098963530625744908) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321741) (lf 747675608838094862) (lf 6510321741) (lf 6510321741)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 7527082322370501181480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229558448218118) (lf 108862053679174) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040911047) (lf 972859988790345750) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 1008900885470511148) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 7822338317239982850094) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040681671) (lf 747672308155727880) (lf 16040681671) (lf 16040681671)) (node (lf 7852433461) (lf 108863999754288) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 6420223621556246741008) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764785700) (lf 138551887888456) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116164759) (lf 7969732107153134878732) (lf 135804116164759) (lf 135804116164759)) (lf 3514795)) (node (node (lf 1286299) (lf 8264961085922410414108) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 698140415546802196) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1071934784022380558) (lf 14832738461) (lf 14832738461)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 810737552788455440) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 112161460944936) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 1071975468972752984) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 891802890870849572) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 12080930868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189349391) (lf 7527172400960118521908) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513262256791060496) (lf 972878683709308936) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16577880279) (lf 1044953867785797680) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704687637) (lf 9297942718657935556624) (lf 5704687637) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 85221547401228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 1107962482066325516) (lf 5973385289) (lf 5973385289)) (lf 3358995)) (node (node (lf 1302559) (lf 117658213859356) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 85222217875478) (lf 8389107741) (lf 8389107741)) (node (lf 13060808272824844976162) (lf 828753600833699860) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 123155906789520) (lf 9297969747952281223198) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953575583) (lf 1107975678689460260) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 8707836061681529323540) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 1008895937198424092) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335497) (lf 7527172396562072010796) (lf 101716168335497) (lf 101716168335497)) (node (lf 118760746303624) (lf 639585917098639368) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127393965) (lf 1062939679261327396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 918844288233209928) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176664227982) (lf 8265096208204882935862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007239381) (lf 6051171644292049518604) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007731) (lf 1062968266563715152) (lf 1007731) (lf 1007731))) (node (node (lf 30238650327059) (lf 117657408552976) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418967) (lf 698140415009931276) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007699) (lf 675618012652552206) (lf 1007699) (lf 1007699)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 9298113863140357341214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 129752774836272) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 747680006884605974) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 1008898686447255592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7084369475098456277038) (lf 15772000427) (lf 15772000427)) (node (lf 5436448781) (lf 675614714117668872) (lf 5436448781) (lf 5436448781)) (node (lf 1958063) (lf 101166210482214) (lf 1958063) (lf 1958063))) (node (node (lf 44533509398541) (lf 16913031292) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405043) (lf 117660629778496) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 8707529812508821061644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16510730430)) (node (node (lf 7896026205551422750854) (lf 6420241642551826022428) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 738675560569667598) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 972855590743572494) (lf 6241820701) (lf 6241820701)) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 30239724216359) (lf 7379517376979811090472) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 1062958374113345606) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 8560262110191096102934) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 864786796906020910) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 9298113871936450363438) (lf 95119232770189) (lf 95119232770189)) (node (lf 15973564614) (lf 7969741112153366380552) (lf 15973564614) (lf 15973564614)) (node (lf 134706483601589) (lf 129754720993328) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 7895963147455695224848) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 117661435084876) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 9076536751577721241612) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227913)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 81372115238932) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 6051207677487115059220) (lf 6510338079) (lf 6510338079)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 918841536031588368) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 117659019165736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 1108013062084804712) (lf 5973352521) (lf 5973352521)) (node (lf 15906726091) (lf 1062939679261065252) (lf 15906726091) (lf 15906726091))) (node (node (lf 25839664226311) (lf 900819991971561526) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060943) (lf 9298059832039456702516) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 8560181037701221892104) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1044943977549987910) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 7379517363785671557136) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 698140414741495816) (lf 65424633159703) (lf 65424633159703)) (node (lf 729161) (lf 1062950676525318156) (lf 729161) (lf 729161)) (lf 3408153)) (node (node (lf 10551960982613777399822) (lf 6346436652957855711262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 1044920335768289302) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 972858889278455828) (lf 1876163) (lf 1876163)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 123158188490896) (lf 100066161770526) (lf 123158188490896) (lf 123158188490896)) (node (lf 1564855) (lf 91269867634726) (lf 1564855) (lf 1564855)) (node (lf 827429) (lf 9003074038853966594068) (lf 827429) (lf 827429))) (node (node (lf 900799099506311300) (lf 819744752982736926) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128105521160357) (lf 7896125292435443646508) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557845983368) (lf 8707502788712033533960) (lf 127557845983368) (lf 127557845983368)) (node (lf 1135037413930401964) (lf 8560262117887677497380) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745222791) (lf 1008918479804039244) (lf 11745222791) (lf 11745222791)) (node (lf 26941189365777) (lf 123157516910646) (lf 26941189365777) (lf 26941189365777)) (node (lf 990910679573217428) (lf 639588118269378572) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 114852565098911132447113276) (lf 1108013059601662032) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615985488019) (lf 6346391615862070296604) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 101165472776204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 7305649321597894688782) (lf 1810635) (lf 1810635)) (lf 3326245))) (node (node (node (lf 106501) (lf 3244399) (lf 106501) (lf 106501)) (node (lf 95119098552453) (lf 9298167906335885885470) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221260487196744) (lf 108864000450630) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7986798663) (lf 1098960780235505686) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 783720904101576748) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 7527136368864564609070) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8559964864919107715080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880275) (lf 8560181054193896308774) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090457605750796) (lf 7379400270195359711248) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 7822338331533634011208) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 7969669056758351577100) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 5972860937) (lf 6715398554930970476572) (lf 5972860937) (lf 5972860937)) (node (lf 516147) (lf 891797947900542990) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 101164599869454) (lf 15101305045) (lf 15101305045)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 105564391079976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430036103) (lf 118757658394704) (lf 14430036103) (lf 14430036103)) (node (lf 128108608430249) (lf 7305658340891777351716) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293049477) (lf 954858789453594670) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 9298167915131978907694) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855441318030) (lf 891787497708060680) (lf 130855441318030) (lf 130855441318030)) (node (lf 134705544077493) (lf 1044943972181000240) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7748434236364146507923) (lf 6641602564839673528336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 8265105231896812109908) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348821) (lf 7969741114352389636108) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 10478164998020038606868) (lf 9298059818845317169180) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 972862741596012564) (lf 4362575917) (lf 4362575917)) (node (lf 6510288977) (lf 6125057704176870785044) (lf 6510288977) (lf 6510288977)) (lf 3473729))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 6715398563727063498796) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973286921) (lf 1108016360619688046) (lf 5973286921) (lf 5973286921)) (node (lf 1071986469458493610) (lf 891813892295540772) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9961376916589078724614) (lf 12215148598) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 1044909887320621064) (lf 16309215443) (lf 16309215443)) (node (lf 974965) (lf 134152767570000) (lf 974965) (lf 974965))) (node (node (lf 117110136348821) (lf 7379562399781945344016) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512780695877238806) (lf 101165472743432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 972854491232206860) (lf 123709622493385) (lf 123709622493385)) (lf 3375389)) (node (node (lf 855771350710796430) (lf 7895963155152276619294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 747687708499165220) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 101165002522644) (lf 1892547) (lf 1892547)) (lf 3178833)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 8265006123018195828766) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1071947981182058534) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 828752501456273430) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294115631236) (lf 13087522846) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1044936279962468516) (lf 116559775957036) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 6124985639985762959368) (lf 13758980235) (lf 13758980235)) (node (lf 1648378493627318318) (lf 9003056033251550101540) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9346855575561) (lf 14228414548) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605737) (lf 9298059838636526469184) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269854716052) (lf 6051198665889813790732) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 139104597409980)) (node (node (lf 118208171532423) (lf 8264852999531353325596) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974313) (lf 972854493581082636) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 8781388847497343172622) (lf 1663131) (lf 1663131)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 7822194198753371848744) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221260487196676) (lf 118759605100632) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16577798375) (lf 1044936278686892054) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 864785697394393132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 7822320302841473335342) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756131049612) (lf 828752500516749320) (lf 129756131049612) (lf 129756131049612)) (node (lf 7852679221) (lf 1071947978161913894) (lf 7852679221) (lf 7852679221))) (node (node (lf 9731956877) (lf 7379409277394614468624) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 738667307924226060) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 1269787) (lf 7822230220953321111580) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 1062934733740933134) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 7969885230639977381902) (lf 14832804045) (lf 14832804045)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 878294295977984016) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 8265042157312772997160) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416071) (lf 134150821412944) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 8781397866791225835556) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6346382602072256233604) (lf 13087653934) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 7822284277342989189172) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 1062924286098276360) (lf 53331750363153) (lf 53331750363153)) (node (lf 1103514964915290292) (lf 127550328799280) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004465171) (lf 9297933711458680799248) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 138552693194836) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 76971183046668) (lf 5973401673) (lf 5973401673)) (lf 3326223)) (node (node (lf 12684861589) (lf 9298077833243826683932) (lf 12684861589) (lf 12684861589)) (node (lf 4094074909) (lf 1098963531162615828) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 738671708118220820) (lf 843877) (lf 843877)) (lf 3227973))) (node (node (node (lf 2751602697) (lf 774708756574732316) (lf 2751602697) (lf 2751602697)) (node (lf 57727112241161) (lf 7527082324569524437036) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 630578717843881992) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 891802891542118436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956875) (lf 954868685058244672) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 9298167918430513791028) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 1107960283043332104) (lf 1744981) (lf 1744981)) (node (lf 974937) (lf 972886377069412422) (lf 974937) (lf 974937))) (node (node (lf 954862087519248530) (lf 7896107262643771342864) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669491) (lf 1044920334828765192) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687688) (lf 8560262104693537964044) (lf 123159866687688) (lf 123159866687688)) (lf 3490077)) (node (node (lf 12953313425) (lf 7527046288075924013086) (lf 12953313425) (lf 12953313425)) (node (lf 4362592311) (lf 90170356006948) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 891794095449096212) (lf 1925283) (lf 1925283)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p35673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14473c90970ea220443cf874d10961f74028821b216a3a5431c90b984b242e474882eb1cd142d6018843d20e2140c85a8e9306ba377a85cc4cd1b320ba47345091a1663a2c32090911cf142de3bc87849ff73fec3ee50b5806210f483884ff1d26186c80f50b38c8210b4242845b0a7e14f47118e95009e425c3a888110f3e42c472c821b0c720dbc12d50b1890a39e4857c2910cc5424e73f90931d1942b610d863b04b542ae3218fb6a12700c48498e95215318dc7f850a789fe10f2849d0931cb2428685090a5871239e2851c0311fe14286321822104de0a4473c509f9f6e39e2849c0530062424c042509d85d2096284dc21b0c76096c22483690a421bd284cc8490e96425e0188084a12b1fb483e8258a1271d4c3e787ef201942467db81b51c45423e31b8523089142363818e9283e70e2c2a081a903e61cb4845c6450e063e5c7495089887a421e7b287e6a10b3a4c2828ddea1071f3c3f750818016005c289835d030141fe37a86451f9141f6408879ea0f7409c3ed50798dfa3a5229dc53b0b4141de1c58e94a0eb0bac12c50738bf61b62838c6150a0210f2837c7cf0fde111a836c503087941ae2c0844d0af541a602780310876021425381b1023a04940958ddf1b3241946a25067808641960ee9016a0c70dbc41c5061805e00ac6a2505f8c6e41762968448a0b720443a8505980c6026a82bc64b00ce116a811c03d027a408a82ac61b0cc1414e02a80a3001120e610d8838a0a31e74827c83f0eb9413630085f5209714fc22d5049801e002c0d250478016069a41cc62f00b6096a3b5c8390ed5411614d848b0139410e226854a9ec701cc7b14f7388363dca0d6c4170e5506a60d680170351410610f804504851b8624d84d08dbb05340bd469b8dc217b436e46978d3617ac34b503f8b72131281ec8510f4f20f43d34b2b8d861b1c59540ad89aa133c056811aa0770aa417c503987160a7a81bc0a501bd40d635886daa0670e141bf83d084e3105420c8270a063104c1ca502f8c06009a816c14d034d40ae05d89daa0531f3c414502790921f94223422f843200d4161822ea04b029408d5023814a038a810cf4b07a21ae419d501f8d621b7a80ec221203719341384f77881a3dda3e0c8470f81406616d82e1055a038280bc0a501c140560e681c701c1404e27986baa023088c15680269fe3014c7f8500f80321812806c63b088d402e02f8448a0130cbc1e8500787860f3c16c50058442192430250039e561d2a800c1550a7613f27ffc28f0c9201941364ffd80c23f5a3c7c0850f1e3fee425874c8f6720fc3d94ff98caa09647fbcf2b10413fd642487ae9fe73f943fb4ff1888e02143f28fef90921d2a400c84710013fb608d84d09fd7181435b85a09fd318f432e4fe787761f4442b87c6908b08647ad82328e8b1d144224fe590921f927f1c5990b3e12f27f0c219045d3f7e03180969fbb1834238843a9fb73db43c84fd98d6616827ebc2ab0156046a7eac6d50e413f4e0a6817c81d3107439640e581ca00340744fd189ba04da378c6f10e553f3e0e18407031207b27e6c6d10d9618127e5c4110e5619141f785bb0e4619b47df4fc988221cb27e3c5d10386062c0f58fc58a663d743c34fc38b8a1c8a7e0c4a10d461cb41e386769f7f1c8439186b10c3e18120bfc17f001e060a04fc21f0082188c1ad82950491027604f800b01393ef6031809c8e77002439d87388ee3211c3b84fbb88361cba7dcc61d051a197a7dbc221070e0a441374fb58c1e08ba7d9c4170e513ec6289857a9f5f14f422d4fad81560bf408d4fab842a16f41064337866e0f421cbc32f072d3e9e0f88fa702353ea67788ef30e023be27d3c01d034d3e960a681aa9f4713c42d04fa18b7e168241ac84910693e7e2a285a097832f042d04f9d90221f827cdc1f1034a007408d4f9990961e3a7cbc6b10de91e5e19e83a68e871d0c3cb40af839a02ba7cac0b9017626d2774c6290c563ba27c9c6470c9e0c2a7c8c5b91efb126c25e47839efa1e0a7c7c2710c9219343974f8d8c9a09ba7c5c6af1f013e2611082709f0f0fa42154f8582a606927c1c14d03493e0624d84d29eff1abc08c830c9efb215c409416f82ea05bc0134f7b87a21ae437a4f798bf61b6a7bbc2ab06193dd62df85169ee71abc3964f718442193c1384f6f8fbe3db641f87568ed320e43b4482f907e20ba7b5c6b10db13da62dc84bc9ecf16ec1fa87229ecb212c3ee4f638c9e09ba7b0c0010c2219fc21d882f107e1f7a403c857100d3d7e3bc88148f4b21343d24f5d8e8a20227adc7e110221e527acc3eb1e913d5e3dc88470ef53d563ee884b10453d4e33686929ea30aac1854f4f8c7e196a332c61b0db617d432d46638cc617a43324f4d8e8e214a188c39b07960c427a5c223044a0f427a4c2ab05bd127e24f85a09e8f1f4c3bcc84d0ef13d1611a83f105b13d0e1a487d30f6f21343db4f41885e10c42d04f3f865a0d2279ec55909de141a79dc4ef0a653ce61a68f349e6f0cbc79a49d787b60f644eb4f3585560fc41e84f33838216d40eb47498e92201c2994f3185f20ee41ba4f2f865a0dd2796c78d1e5721243cc47ab907a1eaa3d4c8570f513ca627885189e4f1f44792c8570f051e2e40d878a8eff0fc416d47478e8e1dfa791c779109a1d8a790c677079e168278fc4a1099d) (ReplayFast.packedGroup 6 0x429e7498389219d0d3e5ff83a9075609ac1a78355081a0b8c1e882ff1d2243443f387e9109620fc3ee875d20a603e40be80a303ba3512844c6192189414e36e90a68eaf177c22340799d1a01e46608757023a414c2448e790536027283ec03f012d414e3ab811d00f233047468e7f1cf20a6c04a907d215639648298e68a0fb01e46608e8d0eae39e414d811d012a00fc6ef90451d1606cc71150538c76017c10d811d001a003c01e8d45024236640f8811b034a4034171836920fa1fb23abc07919823a343ab9052a10708847b15077a0a203e23abc641091239e414d90550cc23a4c30386191d1e026c014803f007a377c6a28505096a10f43f087df102220fc418875720ee0b0473450778cfe030433480a32191147e01f80948a37146c2ca851ea0df0fac16c50539cfe01e46608e8d1cf20a6c8448e232156396402f863b20a6122c745906f012a003c01e90771a8a11243f4883f0eba420c82481e703e2366473480a305d203d2841c38b218d41be8488d45006e420a829d0891c4642ac72c829b01360a6c04e863b00be086c829814106d239a46cc82e920dd422614d805d2112122c74581b30a4a377c848803f1a8a025401b81411cd2366405191031cb218ec39c82e90892061c85a87e8a2070174110864304de09b41c482e31d2a433482f508980ba0a6c04e809b002200a401f803d1bbe35140a481411cd2366439c8e590c8609bc33090550712181c7498e950a0a422482f50778a42148c83b81aaa10718ec02f821b028239a46cc80a305d2440c1d581ff034a06a40a38521001211248418740a20718ec10d83690716097474a87a12106423a85ac83f0eba03d2829d0b520911ce631d805f0436028c17490530e821cfc39c87cf1022212c3f7879f0eb6112412e819301e943f631d805f0f361e8442587cf0fba1fbc22485210afa00dc85350f1888e433607c904f0fd141f683e825ca18718fc32e509f8fba212c02f90cca12300f40a180949feb09641938fb79fea1e622f1c03d05fb050c04b40799d1a178c84f82fd1cf201e47db8e2320963a2c0db8ddf008618548488e929f6f0bf48788e6885fb39fc17e8e688dbb144c86142fd823a04940958d991a8a0bf474581b7036a39e46ef8e23008607740f886dd1f060e7410642fda1fa04946cc807f00f22ffc73c90f71d2a428472c82210c863edc136826f1c460c0c17e837b03620f446ef910188520d541d650f78c0e43da87ec12b1a8a04946cc811d21fa3a2c0db81b51cf2377c711804303ba07c436e90ff8746083287ec1251b3201fc03c86071cf20a4472c90a11d2a43de30a8e930d6243dc6ef81b11c4607c487dc54121f30e2c0d450f786ba144c36f50f586ba0eb2879c38b075543be1aa834f07a143b62db85dca1c719a433f50d583ba0382834c369075501e603f807920d2427e8778d44a0d343b473490e31cfe41a474a909f1cb218e410d811d21e2388c0f8902505c609643cd884b0fba412c86a8e8aa0971904216904aa1e319042168bff036a06c47458ddf090a419422d849b0a6e1684858c5db0a22160284fd0e31cfe190484f90b0a097121482550ef825639a2876cd9921d7049473450b19c46438c73f81b521623a2a872c5f70bf2009a871d0e321ca3962874c36f20be42b4873d07d0fd943968348e951cd2428610d863700a604740928d9921421fb4408879f215a09641b4836f05c63e6c71150e3a0d23a540298e69024a04ac6cc8d4521421f9c42587dd0062190c1108bff1cf23edc1488e2304da09bc0d8841305fa0dec6ef83d10086077485383550305428631b8446a0d339a40928d9920d239fc7d78e8b1cf206d47118549071607c40d45069a14239647348e79025635140928d990c76014410d863f023a00c486b908504b20b8c80687e510921d2c8345085825635143cd87a110961f3c3ee87ef087610f422484a70a4241947cb9084a1bf1414749506980a23e6c711900d03621f9c6ef884b00861f7483450d780a20da41c590ad1c461e6c3cc884b10921f743a590690362010c6ef50d5806204ac6a2843b087a129c28190651bbd3ebe216863f090a3eba868c633088d4196021811d024a41946cc4f3783ba010c07045e39d1a3cdc2f190d121a941be12e906f0f4143462f186430c2243447475099a1321e62861c6151d25178e2f1860721be438c86b50b98d6a0f422f1c5df21be178c8618e5900a2425c3a888110f3e42e2861d0c321bd438e32084850cb543862ef8ff0a1bf39fc2ef90a2a1bb02140da81b70052418473c8e231bbe42460ee835d0db93cde74690911e6e434432190d4a1b71bdc74950d98362388a868c61904e61972852c22104dd3cde79b90d1214a435e74a86ff1d15429686a864104e60884852826ea1a33cdc320842d04e6121422d90550a7a434279bce7f1d1e09cc73c8f3721ab3964869c27b1cd1434674990cf8dee3a52866c7e720193cde02982210c863edc137826d1c460e241c08e9520be1f9c42587dd1e6d432e0da8e8a9e6f00c40d88ddf214e2ffc21d84a7096a351402181dd030605f479b801d01cd432674884cd1b31431e37f8e94a18b19b434a50c38c82088473c829121830e2413750bf8c8242f624290bb8c32196a85ac1ff075542ce15b8694a12718ec7f85073a0e61a42848ce8d212642cc74590911cb2)) (q (ReplayFast.packedGroup 6 0x18b402984490fca21240da81b70e9639e47118ddf029a1c1c749835d21ba04ac6a2804303ba05ea304c075198207843048e79036a388c03881b71bbe3e941c587dd8e023a523a8c2211ec51b7608880268c1301d466081e10aaa194424a8e790c120a8403a8287090229742aa855d0ab6297c8768a5a8c131b740da8e2300de0e1c7d24303843641d20f0ccc100ea11e40f08e8b198218246ef83030a7e4362181ccc11d160c0c0f086091bbe39e40d88e230f3201c432590f3071610a41d481ab1f2e054c1b3452f8a5e164c4048847101918260f08e8b210239e40f08cc10c12388c038814d03560e2c3cc4609809e425c72c8075050e00c43048085024a36643ee8bfe8c1301d431782870ea61d443e7881110521e7c5ff86089ec70e1c7b14e8f8c5e414a5ffc075099a3a443acc60d0c5219520f0c1e11d1518268298d9883c3330473f805300ea11b43168303050e078472c8e790c12148422487ed0fca2044424879f0e9642b482983691b320ea43ac8e230a8201a474a86f91d260d746ef802d214202123acc0750362377c1ae908c8c1339e40f08e591cfe01d466083030c12388c83c805300ea18b414390fb21e607c420f8d99024a0ba47fa4609998201d4328849103623a3c6ef41e19cfe330403a86511cf218240f08e228c1301d473f8cc100a619440c281b12052377a29dc64d21810c0e03a8651054a0a8466082872096388c0378387060610b4327853f1ee2116c0d482e3023211740f38d99009a049401880fd010a3fbc3ac430380ea1944152904b1c460a846608e7f03c312440f041f385a60f420f0c05300ea11b4316838700de08840f9852108921f94424874b03c2377c0a6805317fe42c429d8f410c1200a483080a9004d0786029807508da0e1c037828717fe00b4042811d024a04ac6cc8d4503e23e6c7c28fad06060f440f08429041907ce03a857f035208040f88d99024a25fc4b786e503e63a52825c0750ca20a94150909720951f7601880750c1a0a1c4118827109620443ee875108760214253812b20ca351284bc0730f3208841c48f732035420629e87998f323a52825ccc10362377c027818500ea19441509029892239fc8588e8f205200c403a8e7f0c5a11b429084490fca21243a58221050e2ffc0428125025636646a28f410aa601ac052804309f2009a814ce8f21622ffc29c85a10062182603a862d08da0a1c747852108921f94424874b0fda204441380850256351483284b90c113a3e03a857d0a264232746c753205219523ccc6fd00e91a8681487528d031abc7dd46099d1e182432a434f8b72437a03ace6900ea117473c834f1982425c0338e8d0536435c6ef86410d02432404d434fa15e434c746909700ea0d3c711807120961e621a7c6a1215e0dbc74a90cb0d420da474690970c8201d422e834e907701c482546a18d4239a23d7c50b0b411a8603a86a10f3311dc74546dd836e377a350c6dd1d2a425c73c86a100e2388c0d88ddf2102436a350d0af0436014436e8e950c72096c3d087cf107601d422e8e8d212e19042168bff08b6412c29b8e230362377c85885a10992131c6cc8e9105d21a8236ec07508ba3a3484b86410eba388c86590af00a2086c84b8e8d1f5e1b74036910304a91d7621680710a92116a36ec79d107e1d743cc88490f5e1e6c42587dd215e0144746909700ea11747d780310a7a0054005807100da388c6cc812505d203e419280a3056e06c46a2857d1bbe077427f86dd01ce129c21f50af9cb23a3473c807508ba42ba881c2e91b31425e84b8cc11cf23a3403a829b08ba198a87ec41f0419425e84b8e7e905b212c41650f78526026a875c1e7034d438e07c90a790921d6241bc83f106d1f861608611096a438a340c07508ba3a3433090550c0e18647498e8f058212d485387e1102220c43898680a1bf126c2d04fb79f6e0c927fac21b1fe9435e01f809aa19f1a7c3d087cf1075429e30390a7007210fa864c03d1a89431e35b851ca13b050404b509788ca01d2842c26d0f8f042c04e407990ae1f1c1dd40759d1a01e403a806d1b32019c66080711c4601cc72c804b219639a4242821b0c8209ec09282e9212e1d44408879f20a6095431c83691d2a0d3e29e86f50bda196a03ac0791d1a39fc73c807500ca39640308d991cd20ba402580631c4618ec10d829b001600541a78e8b0a4a11243f387ed109620443ee879f04ba0da41d481b31bbe0d7474990710a02185401b84371a8a129c0ee814301c10d3e0328e5900c2366473482e90096018c711863b04360a6c00580170916411408e81431a8a0d3c6ef90811d26185487e825d06d20dbc1d483ab1d2a0d54102863f02fa19842888fd50c323a3c17084c5058212d439cc71315390d3e0a480330e7101d674680791cfe0d3c72c863b198201d473480691b32012c13d81252132414e10d827b213901d6734834f1cb2012c7118e7f1982431c03f90e91d2a18fc0da8e8b006206c46ef80750c7639e400580170256351487b81dd02fa414c86b87db210a212485687e5031a1122863ccc11c4600c41a78e7f1cb2012c86980850c761d4c3a887cf10221fbc3cf8449031a42b285acfab0bba0852853c61b21bd0d3e660806f1c46432c0358d9900de388c73c82910c8639fc02580190016005c01881b11bbe420485390eb069d) (q (ReplayFast.packedGroup 6 0x3da7cdc4711a912b06860860d0072208c7b2843c8e83018c04d80630e82212c03a827305260a6c72a8d951cca39dc31d82e900ae04a412c879d209e03e40518097028635023a0c06300ee01d404b809b023a050c7cd8ac10e820a3c6ca8e7d1cee18b402c84470fd21f3427485d30ada15fc73d474184e6301c3a090d12142174c2bf88888e83394c3a090791f960da47d250a18ada43423a0c2e11b26394c69f821b1cfe41e405180330fde0da43a0814703552b0608e818508b61d7442690af0c4e2b042aa857f041608045128b43163a06ec2e884030eda3c940f64ac1853e42845608d9b215736743808da2a143396c72e87011cc52b061398fad00ae0ba4828825903ce1e740d4904f070603e418780a3158215846a34fad9b26394c7388d3f00ae3eb27cdc063013609cc04b8143023a01d486b90ad21564284603846905c239747cd8d48a1af018c857875d0e4d43468688d971b22434e8428e7ea1a313a43fb8f2b1fca43447418e7f1cb943468658e5705c21202865c05705d218bc12c50c98f9a13a2860c60d0ca942be323845aa15b0a3c73e84691ced42ae6ce84691b2d428673384691cd9426e2388d9ca12f11c472e509588e239b2842cff309d1414602b82e904b2414407e50799cfe439c7b84f9b85d2028c31d8fa6980f365c6a180a31cae399c1748057200203e40a6904f03561e741b48254980712bc7ee488985c2366c7358fb51cb514a60198503095e10e2176c0591f6908767cd8e7e83a306147368d9d1806301c7508d491bc2016431b80a30066111c3f487ef209e03e407b82e705da079c0d381470e820874488852903da1e1439e83d303a207944445077895e418627287f920af3d947ee505380661cea826c2010afd40362cd84d0a003399c6cb8e571bba350c10d82e900ae00cc05180f90eb6413c3ce825506d206ac0a3873a9fff11c47414fcb85c237646c28dd71f6b39fc31d82e91f353eb605182f31f4f03e482882589f371fbc84582589f1f19241364e8f88de117c7404bffa0ee097252dc3690351215e41b869e909b193c22d484b8c82116a424c59709a1211e02f909a907f18bc52d483d8c662ffa40fc0691f3520760348fa6903708847c74811809a3a3a407c05120a5202e02f90e8900708647da47fb9f963f220ebc1c103ad07a60e181e883df070c0f747178e1a1c5a119c219046508c610c823083b307040ec41db8382076a0e9c1c103a507560e081d483db070c0f641eb838607aa12ec21b04b9095610d825484b3086c12c42578436095a3ecc4751f591e063ec87808eeb1f643ba47cf9036200a3b9c81b0ee51d063e787408ebf1f3c3af47538f9e1d4a39fc8110e7d1fb640887ec8feb20f43fa4765907a1d923dcc8470f711cf6426873c8fe721343f947c990ae1f220a5c85702951ef642b87bc8f9b20fc3fd475590961d5239bc8490e6d179e40f85e68f9720742f34593901e164a3e4c80b0b250eee3e683ba8ecf1f2c1dd473d8f920eea0a5c7670295002639e80088e6f1cdc004473f8e7e00223a0c74100113fe602c90d09f7301c48264f8d80c642427b8c05f21593a56216905684e308841384e9384423ffa117c613045d3a2e21890009cff017c8064e798c863ee20abc1cb02ad0ad611182b484db0884136426b844209aa0f2c1c703c9092e10f824a8493087c1244245843e0912123c21f048d09a6110826888b710b422d433b844a0cea27ec43109f9090e10f824283ef07240fb4e5980de3e323aec64b0eb9366603790aa8de3105c378460980e63dc2170c05900be364203ac0751b3239fc304805f1cb2078417080631cf23e3483c4e799b3239fc304805f1cb207841478e789cd313c42a54d9983c2366403a4e23a14e1f6a6cccd991cd23a2a6efc28f0ea1366617080750e021c1c73c8e951d2620262a487dd8c960e2c7cb42e18fba39e216ec2dd07820b823eec7dd1d1641840f087dd1d16202414780650442388c02e80551cfe3664327848721091f760f08809051e019471187dd00aa36640d98ddf0282147a3eec7dd1013388c72c880903c2016c7fc47dd80ea078473c90611d1642343ee4fad80723eb283ac01d01bd41860f08ff98c1201d4734c7a120f1296e13e8ff88f43121c216853d20ad182603a8e7f08c601d484a8e6900ea182483c47998cda1a42304d0751cf2182403a8e7f0c5a078484685410716396413e8ff914b518267348e7f00ea118c71180750f3239643068e7f00ea09f431686090f9e1e84856818d20c11e6673c81e1211a1e62182c14109a909be147806504423ffc32482ff060a09ba84ac7091d154236032828f0a75422e3e787a084df09bc840c37b07a141d63068074a0cb126c2604ff984360bac7fc506188921fb440888270ca9412e3368f1ea053191433686049f1b08841c98f8ca037166c2a94ff584420e24326826a9fdf061c07b4e918936133a0c1c35503be060a29dc2210a75296e52d8e908fff21343ff4fad8c1a41b27a3cf47084920264048e8a9ec719341c48f969a8b086c17982589983131c2d0425b8436096a0f0c1e11cd12ffe10d90d105e6425252dd08b00e920a608f8084901b01bc1108393203518263f78075090318b422341e1998207843048521090239fc03a81b51c4615243ee48098e1201d23f2c5e10ca9120603a8481050e) (ReplayFast.packedGroup 6 0x111c69f87e7107b3d943f2c0371805139e032884d09ce026c01e910489cf0a3c70f40f381e61f948008d970ebe01d4273809d023a050c68784af2159139e14d8d9481e71f943af80bf00ea20f404e811d09ce03cc70d81431a7a028c02c8a4f00e903ce273805900ea02fc3af87e5107a027408e821b0c7639fc3f387ef211622240a18fad0312061c12e82e901e634fc01b873a92df185421e48899cfe1fa48278059013a047470e82e901f2028c0a18d3289cf1f948008e571cce0ba405f8e2100aa01d43af883d013a047427381431d02350c05184af01f2429c3fb85d709c520f6139829b107a016470f88891ca604a44b781431a7a028c527c969006e4134272818703161fe4488873a911301647da8e64907b0a6c8008e768fcb1f9405f8d910ebe36746c98d8d107a365c13e862f10ad20f6033883c90af434473f483d84fa18bc02d8e95215e368c6cf906305d620fc3ce85e110ad1f963af80bf00ea1f9441e809d0286447402a809d023a293c72f88891cba18b422387e90f9a25fe4b484e4911301548288e7f1f5a1fbc0c4818b211609741748e6d221a34fa41ec7e50ebe02fc03a911d00aa09cc44481291cda399c729862d107a41e473f880b1ce20da47f28e75104219147cb8e730c161952444d11d00aa09cc4b7814312fe222452e8e5d221a34f252ed07903123eb2444c0550a4a222452e8e5d0aff18b4223857f0fd2174c8644a5da0f2064c7d6497f9d06395c7338d430c5e42523f2c75f017e019c857845b0c4e25fc3f24a4f949e15e452e47e59c4e386c3f2827d1c39297652e818b13e5293e52e818d149d25fe5a1818d03162c1c2bc8a2492df25fc0c6818b12de15e449f4bff85d209623f2ce271c3638a402b82f304b21e74795883710421f9434f475f8ebe01d484d9001180d1d7e03a875f00ca21345ff82930c86415488c908d08be3a1c37b8e8897ff1d7c032884d1f951d7e5ff80bf00ea1d7c84b911108be139a004c00901f1139e02a809d0286047403a8e571cce350c17480a30afe174c25784e701f1425e03a875f212e0a6c88c50978ebe3f2e7e58074a12b028c7d350518c5e18ec7414f9b865e0d8a4b9c18b12e51d7e05f807500ce3a5442590af08b6189c887805520a2026c04e803d023a425c7cd80a3212a0bcc3af84711d4142562388e9ca0a301d405f80671096116c313910f00aa09cc2f190951f3604a405190971f4f0ba47d34e8f825241425ffce8f00e91d7e1b78bfe89cf139c3af87fca23b386c02b8e211c4e387413e8fb4a237140c560511988be39da88bc2210c924294013833502ad445673e8e5504fa3992889c5df0875444622f8e208013413c004510f88e2389a886c0370c5a300c885d087089144262cd84bca20f00dc601862d20f544166998e271c42440e3168059006e41ec60150e98f9a1f7a747ce8f00ce212c23784711d2d439e69985251a8d4006033884a8e831bd42bcc41503ed0c465fe85a083a3104c18840bf80ea018c3a0800f005200f405f81d1034e079c800809d023a15e43ad8d0f095e42b486dcd991b2942b66c88e7f061f0c3c3f4475b80b23eb48268e590c8609b417180fd0eb6413c7b287e9088e177c31b8d4f20ef12bc21d504d80b234f44b480a301ee3e963ad904f1eca1fa43abc757087515e6800809d023a1d040078063034e079c0d581d1017e212c01f803d005201d46cb8d431bba028c25782011f4a190c13682e30af210e43ed90a701f515e627f85030af23a027d2ce671b2e350c05183691cae39dc02b82e9071603d4744904f0c723e92800c0bf05261d04046827300c6003c0d5836903a2212c01f803d00ea400483c8d9121ba25a4370897aa003365c6a181232001074603180bf10961d0401e800f00ea3a3c0d381d1209a02720e8cc0700c609cc14981d0980f117c6cb41d1a1ba117c60340bf817e027408e80750e82003c01e90ad005207446ce90771a1d2af63ef830f8f9a13920e8c0bf013a04740318741001e06ac1b481a703ce0c3c03a803d215a00fc01484d510921b8455e8e59070e192413682e31cee01640e880fd0c5a413c3f48446957b2af472f80591f5a34f472e80a31806388c07b4fad80b239fc3f4904f01ee03f405182e91a7d397e7418e5704fa399a55ecc0714b241e44b4430f80ea1d04007803d017e42b4031845b109a42bc31381a7035602740f38415023a134c187849b157a36746878d911b2612bc13e8a58957b3eb486d89691cbe394c1778abca1b7439c13e82e921b63522873ce711a7e0bcc86dc4af15793eb67d68a5920a225a2856c06321363e6c7e581230146116c4268627212e015c0d381ab03ce0da407b9095209e0ba47d2c79d04b902fe3a0803d0052003c031807504e6069c0d581e706d23e9485680bf1b3a365c687862d2142300a05fd0ad00ea018c3a0803d04e6003c0d381e703560da47d2808d007e02fc86e88490dc2436a86ec129024634fa86dc27300c60da47d2907900b225ec4b4839303a2436631690d7888e43467f28821218125a62578d3c817f00a47418d431bba048c05184af18061f7c7b680bf02c625a41cf8e76a15b018c3a0800f034e06ac20a875d215e1cba850cf5521813fde7fb90c09fff12bc6a04fa5a1363e6c09180a31f4a3f2e22f8ffe9f4b116c4268627212e015c12d879d209e)))) (q (q (ReplayFast.packedGroup 6 0x1d421b812f1a1e3e346c68d91017e061c6cb863b05c2117429284490fde422c3848d9d1b2a138c18d825d06d20dbc6d1863f1f2e1c146d044e384b60da40c4856d075627dc1018a6c886f03dc6c88075017e053c0c38d970c760b846c9845d086e366c2458d9d04fa430441188211eca3cac7f287e504b611246878f8d031a363221bc0f71b2201d405f814f030e365c22e85d721a5061e6c9845d0912019c6ce862f04fa43044118f650fca424468740f7829e02fc22e80751bba01640c38e53025203dc72d848b1cba18b430684470fce1fa47b287cd086e13a4272803d028642442e984a7002a15ec86a907881ef01d40c38e530252377402c814f017e117407b8e1b0a4a11143f487cd086e050c8488015007a138a21bc12912fd03de094845d00c63e3469e805912d200dc82681e7205a375c28180f70872179483d41879bba016403a80bf08ba18ec73f87e90fde413c8458e5f0916061c09482e901fa097452d84370312389221bcddd017e117403a8e7f030e1fa43e681290ada13a20c3c0bf1cbe122c22e8ddd00ea39fc3f38f65029e395c7358e1d030e047486e81b3007a42446ec8e65002a005c0ee90d502f605f4253835d09fe39cc30a8436830f377403a80bf08ba053c72b8e1d1cbe122c73585250882061c0a1898c830f39fc3f3821b00b23eb469f80a3006e061c39d4e5f817e11746ee80751cfe1fbc84587e9209e18ec02c84411cbe04a417480fd04ba296c0c4911c9cbf02fc22e8ddd00ea39fc3f7908b0fce3d9431d821b00b211040a78e6d1cae44747328e5f023a437401e9091002a426c735860d1f96129c86a80e11bb200e40a4843d0e7613fc076857b04ba08248344e5f817e11746ee80751cfe39b402c814f0fd21f343f38f65213639ac488860d007a050c84880151f9613a425385d321aa15ec7fb8dd89caf39fc3f3821b00b2018c7c690dd1f5a34fc0f380a3205a069c6ec814720a5296e52d80fc9bbb053c05f845d00ea37747298e57025212240338e5d212225a469e84e521d21f92710c611014600dc16080c11ede10ea6eec075017e053c8648e5f09163a04733845d20a2350c01e81431f1a42447108015002e39dc0d98ddd03ba43540bd817d0b7e0d748068514a0a30ba409480572159397e733845d1d06397c8288a4ea193015c22e84870912019c84890dd2192351c74b8e6b01464346317827d1f4d432686e909b219218bc13e8a4ea1930ba402b8d49215b028c25780f9214e1fdc272509b8e1239b284bc5d30421296e0f38a5b04b9425631e86190cb9138e2b684e30366129c86a8dd6a0f3375c7fbc4ff007210f27e5c7e90f9a1f9c7b2843709c213fc2e9857a9f6b048c37e8d4e9f4b1c2473e4dcf895a3f72294cd330a52373a7b6c50308713a7e30d90c29d1f0da419e83a49d0f16e42ee4e638b7e38a624d84ba9c3f105c1e84de18ba6083a6cfc063012926362aa88490bae17744c649898b761c724b9c8490bb90df61be81aa92c734cc0d98d1e870b1f641c247dd86ba145207bc123014612bc07b87db087103de853873701ee051c87543858fca347a0a7c0bf08ba09cc0a78489053639546ca8e6505da39da0a7c0bf0116024c048827308ba01d414f87dd1b3a397473682ed1d06121c74b8989029e189c31c8ea11b3e0e841c281f72169053e71382731cba0bb4741842d05d204a402b8bff1d1e3e9c3cd81e70142000c0518f6520e2352474f814f1d42192c7cb83a1041a0774601414f9c4e3974371836f0a4e25cc43989630366009c2098de1029e0e6a4c4ce971312189c31c8ea10716367e7cb87051d3d262674b81291d1e079c0d3902d02aa15a42b6856113122634603c5b70a2d29762db85a08fbb02fc139845d0fba29746c88d9300b618bc6038d971016368c30690c1107e20846cf8f2b1fca191442386b10e063682603c4870e12366a52ec0bf0fba09cc22e805514ba301c86c8e56980f02fc139845d0c5e293c317845d1c3d297622e848714ba1c2472d4a5d84e629723eec29f017e09cc22e87dd180e36446cb862f05c2435a603c0bf053e1f74139845d223a301c72b8e2380b24362603c07508ba015c3178273180e0da40d481e71d1e387e42b8e66980f18bc22e8ff704b51f76139845d090e301c52e8d8d1b361c043838da30fba3682603ce1b1cb61c043838e630fba398252ec62f0e1239ac527cff721951d7e7f28e7e89cf16e425d40f38b7e3df205fc075017e1d7c0798065109a139c6c68d9700ba293c04d8029007a00fc6878d85095e29746ce864320aa36546d0908d0c2a14146d1843f210e417a52ec05d220d293e032884d1b2e09cc1498d9d0c5a43044118f650bc61f9468744e781e6139c1498662915703e47118438911338846998059014612bc2bfcfa501f1139e0798065109a1d7c05f807509ce0154444809d01360474014803d007e22ac527908d14ba15fc6a48ea1095e0c3c82f4a5d94ba3a5c601c1b31bc1297631684470fce1fa47b287cd09d218343f2843d0aca351a527ce7d220e3502488ce6d220e34fa455c09d023a01547418d431bba1f9425780a302921f6c3ef90a70e6e3db448888ab0182062c07a83131ccd222603a80bf0ebe03cc273805500ca21341478e77111204a4527857f1cf9293e73e8e7b0c5a111c3f4856d21912226736862d0bc6) (ReplayFast.packedGroup 6 0x18841245119846a0d8a888c4f10a99443e22a8604a21b093c1b950ab8bda42aa883c0f11b1d44163d587c29b2f0a546cb510382c6075a880c36707960b6a878c3c705b543ae2c584b6a1cf19ec4f650e38a12168286ec18d06e9436e1a08078a1b30cb403c50d7820e0c3286ac6230489214642887f5096d434e3bc876ea19b0b64864c2af0d2142b630f86db215717ec3484fd1940202f44d04e2d84be0c22665c0bb01e20c5c0f78fd119671d943c44cad9c5a32cc02f805d195932ce7168ccb00b632ca716c04f00a2014c71650a18c2e3672847c041048d40062449000a10f18ec12c507b9b3a04ac3c750798bbe0962838c06b06f541b6017812b0f1e409a4b7c50512dd03f603580fca0d317ec36f5053831e1cea828c02d08ee41b2750c0471d41413e037838721494136023862306be0922297c5cd09de14ba813c60f1b393ffe15b8607048d3fe63d983249d1b183c7464ff78cea0ad27e5c5fb0bd61b7a527c60f0c52293c6ce482980560134414475185121d42746ce8d01093ed629b85a09f5b129c21d4fa586b205ea7c7c61720d93e36813878c9edf12bc2724f6d89921682181c63506053a8e04284e50f9a1d3a750c2970c3a3a761ac82489d37185c21d4e998c2e41da749c633005604b47f84677893a19da744c63500a2049c17980852006096273bc7ed088d397e3208e5d890a198272bc64f04d938862e982169bcb11a432a4ddd825e053a6ebc4af097e28f26d1c4a7088e421c21d4da188763d5432a4d9b80ae366a6cec035057a3f826cdc0a302423e9a6cbc04101353646032809a9b1b18741234d858fc61d0c1184d4f80be18ec1814d4d84e602526a5c1dd041d351e1fb82da9a6700f404b45258a4a119c2244c038c2e3f847ad843c949f3e64411865484870104121498d9f3208c2488c041012922263178a4e8f5f0e1c30480fb21051316317827f04b112fe25f859709891d6e31d805f05d60872288c0391ed91116327810b04d90dee18381878c923e2207ec3071f1d03ee12f8119035103e685087e481ef14443d740bf867a05fa001c0bf023a000c07b806500ea03ec04a803d1a1e04bc6c940bf800603dc05f80fd1b2e061c6c6837b01f2366c22284d5175e09bc0d991011b0915fe0f38210888b000c6ca40f9800602fc2458d9d00ea03dc07e8d97030e0dec22e80f886f7363402e845d04e60a4c86c8d9c830f000c07b90db000603dc07d8075017e061c6cd8e592155061e22e848b01f2367207dc00301f603da07ec00301ee02fc22e80750912367407c80fb851e365207cc0652122053c687400381ee019403a80fd0526424486e80f701fa0a4c03290910c8609b417180bf0912122c22e807506f6016407d81870006351c05184af006e15fa001c0650526190c13682e3212201643ad90e71a662e4422287e70fd23d9482780f90366000c68f90711a9a35041ae826f08520eb23adc059014600dc07c8889209e14943f4844481f70dec02c807501ee03f414980652122190c13682e3017e122c22e8d991cb203ec6a38e9b014618dc87840fb80b2244481681e701f61d6c82780370fd2423c6a749119a820164051803701f222ac82785030fd2423c6f2437b81ee03f405f8489052601948488d4300ea12bc22e84d51cce388484a8e84830f02fc07e848909a903f607b8065017e117403a80fd088201641bd828f211a42440c38ea11a9218dc09180a3088e1fa482780f905c63a4c26a418786f603dc032828f2122423403a8fb500ea03f402c80bf08ba18b422387e90f9a413c3f38f6506f603dc032828f2122061c27485d3122218342bd84ff131a3a4c17180f9000610f24c6c0590c5a111c3f38f652206352c21e800305c1061e02c845d0c5a111c3f4904f00ca0a3c848908d030e300c05182e101f226341718e929807351c3808d4e931b3a8c3808e9886f703f403a80f700ca02fc22e837b1cf9258e16984378ce210da455c0a3095e22aa2f0c40b085514a601b84af070b13943fc87f71eca3f943ab437b80b218b422387e91fca1f344108e65218204a4272827321223ffa0c3c1871cd50b8602c8ff905de4332138c32f06c1060e326826c81fb03dc03280bf08ba01d407e8555090e0b840c1828f2122350c091814e830702fc07e84871ced03f64c680fd1d063a0407b908d0e023a2207ec0bf01fa023c03a80f7131a0a3c032909121ba193c3a8826d05c614a407b80650c9e0a3c136908306f60e043a88271017e10b403a909121ba088422e85e1098e0bfc057802703960e140a88182870b01d41c28c031c4d060e1e885a10852077c0c185b704210e161c287df0f9a139425789628bc30b8c03a828f00ca424486e87091a9200dc2f040fd80ea03dc4c6828f00ca424486e80bf08ba147c246864f0ea209b413882e301fa14a61708d471c4a028c3f2805521c61f6a07ed0dd131e03f44a1818b09d243a429445e19a9212bc74e84e50ff21fdc7b28835087617842ef869e9a7b0acc3024a5b8b36134a4c6cfa51cf509c613881f681fb15744c740fb81fa001407d497f8b3e13424b4c5f30d21138e33a8437814e0ad2170c2e11d06122c74042e1890e122474b41878e0239948468e74829f1f942578abc81ef02fc22e8075029e03dc6c88d93030e365c31d82e11b36122c6ce827d10ad0b8607b814f1b26)) (q (ReplayFast.packedGroup 6 0x256a415c60522fa1aea318c63116d20b041e183cf05be0f2453c830d0b3e166426184b5021646ac4ad4631879e0f2453c830d028223041e783c914f20c3418587e1105a0f3c1e48a791182010473b85990b3e130c01f87e106160b8c01483c305be18c45c884b5233e256a318c273230a18c233fc50506862a02318c6110cd2071c4d8867f105620c441988351f3a1d0c34f843f0466189c3188169214a2f441c48be0905b2e0c8ce803f05062f746358c451b322fcc0a090450366319a3f0ca79118220b41e183cf05be0b8c3f0859f0b32130c7b091a723572da40978b7aa34f01045c8919f825e01d28cecb830082302a7b0c6110052071c15f8fe10f221e544178f9d1ec22e945c184b5007e26c48ce843e9ec31844334919e8fc300a47b087e116d2010473b8b910c220c947f087b19f321ec27b0c59f0b322e945c182c1098612d451e808d12b520b653c82e3118200a47b08e77105a184c7f087910f6646841924f61879e0f2453c830b11820f0c16f859f0b32130c7b091a1826204ac5cd4f6185c600a47b091a1234e46943f0c2c10fc146a61c39048a34f02143a68f650c22461421d51a1974a0b0425a8a3d051231127b0d1a1009e014c0e581c9234e3d840d291a9070e30da8d4c04f1ec21d448d44f618cd23d845c751a98cd22e5c7b0c2c1096a3d828d3c04f00a631445f987511889468600291a1234b11cc5cd51a185820c943d88755230a0302416ce771722302c09587e1864a1ec441687e0a32b072c0e481b117f62f8c1c381a4a2ff1a8404250cf971606c45c74a7987860f3c16f88c114f245fc73b919517224684139828304ea2e848678b92a343184c334802923423f828d1c11d21f946562cc859f09860f0c1e782df14f239dc8ca51a18f2220bc8cfd1850cfd45fe73b859f0b322e94605919f098612d451e828304ea45fa8cfc613174a09cc11787951f3a2e94014859f038e166426184b5136210ec21f9199170600fc8cec16517b946662398c5c94f323041e183cf05be167c0e385990082011c2618a79174a2e0c5ee84b5058226c48cc823b2337058c53f5199947a09ec143917f983e31ac867c64304d929e62cc859f0986230402083c3079e0b7c3348a79232e2da48678b9304da189c3218ba1050e45fa867c27b219d465e1609195896a2a6a8c3c473182d29e60238041005208ec8c382c1038e12d430887e114f226c453f883105d63e7421d843f02d22f2c5b6828d08f22f628c3c2730cd201045b490cf17260a345d0862922fd433e175863500a2433c12c518187921cb273bce7723022e8a73bc2bd05823022461c8c305de0ba460f48c38b3e16642ce8bb105d62f02460c3c3079e0b7c2cf85991cee30bc5ca88c309822fe416188c1096230a2461cb95185e0f0c1e782df0b3e072c0e38599039a087c8c88027098609cc21684b50c2200dc61388c3111602dc4379195121e10ec04987e316ea1d4c8c3519588c61194616829916e9464e21684d0a323072c0e691909cef39dc1e183cf05be167c2cc84c123260b048ca5193a3262e4415f9195a30a23028c9c1cb039a087c01391851235400e8018084a323091c10f85ef004d23060e581cd1182230c013518ba31609d41408b72a3172fdc13d8b70a307460c141827d17ed460e6028275183539de0e581cd1cee009c1e183cf05be087c6048ba3057a167c2cc84c32312230273bc3c3079e0b7c8c18ba30b3e16642618e772316302273bcc1d085a313c31d80370bde091c1398e7718d20a645c0812b231f11947f84e7784e630742168c4f00be18ec231860d1cee18ec4138de518b5460e2cf81cb0b3207341108027085a17bc26191831746313c01b918b1812091c139828b051a2e04634812b08f246363168ff0a3170af44619189895e316a8c3c0530109460e2cc859f0986460c2cc859f09860afc4619185896a12b45cd51838bde460c16084b51185460e5c8824705122e5a45cc1cb039a22e445b8026a3030afc5c8517f8082011c5b48b8b08f22b042828ba70c462e5c144917c83d7062c0f54fd58b820fd47ea517d86b609128bdc0bd03b145e630f8514a2ef1f043ea46738ce616828bac22304420c228b9c5ab220545c60cc819f004d15462a8855309e216028b7c2b1061945b636686d30c0945ae190807f027545a62fa85e90dbd0b362d5916685930b341d982c8a037406c26b516787c602dc0ec516599ee1194780516388be11cc67151619f6a13428afc3fb0e4121462d88851227544e62e49138a2b70f5c18a915aa2bb0c4c8adc2a90595456633c8722a2af1b8c395515588361cb28a9c5bb0e4509ae326826aa2a313e40ab514f88ae1b828a6c3ef0e45452e2ca854ea29301ac134514787ba08a41a55145894602ba8a1c621048d41a630f90690d29450635b84fca27f0e1c0378f828f5b1eb417c513d8c4209127a6c73d0f7e0dc23d6c78b0f59076e89d8f4d03b51f3e29e845a8b230d243da87bb00f21f3c2c88506a27719ec2d88716a2730fec391513789de156429950c58c3e431289ac4a301fe02ba892c5bb07f2105c391872b0e5a1a14892512f819a44ba899c2ab02161abc20d830ca263190c32d512f8186009a896c235053944ae2dd8720a2531f043c351278c9209aa892c6451f7d448e19a84f502ad448613b8eaaa23f1e04402511d85b2) (q (ReplayFast.packedGroup 6 0x181c310861f05b22e9c4df8b75009211e405f84ff087a1f8c3a98c2513b20214028804f106127660968c28817f30b45ba847917f2071c4ec8795017e08c24eccf9d13b126fe6198bf90786071c2cc83cd0b3a00fc5e6851d06ce14141a18a49137e2a0404680b712d52e9e5fc8c33050a09e46128b75182242345d34dd784e60a146128e9d17f131c60e581c702f92bc60e581cd0c0240ba48bc241185a072c0e68917004e087c1108bf9182218bc13c8af0974f1be461a4af198522e5453fc47101f1245e6148241185a2e542cf8599085a12f46138471095e243c24887e51eca208c3ef87cd0c5a12bc23890c104e6025408e84e484832e542cf81cb0b3207341208a7f004e10b46138c29097a12bc22f890f122e30ac2458b75025a014c29449178aaa30a42cc85dd0bae245a53fc3c3079e087c16c85ff00f61864532cfe30d29276674c8c289183072c0e690e484830904139807b106b42548c0473985b21ce2261c50314c909061208c2b172a130c5ba8c290a2204b423b80290392011c5fc8e990fc61d4c04281b500a23094418cbe7227e3042288c1b71799130e1208c2b007e2f34281859d0b32145c5ca8c291fc612bc2888a64848300a45ca83cf07920904313863d0c8619041858c2709862dd42458c291fc612bc22f851114b1130e261918e848300a403d8b95079e0f0c120803f008e2dd416c8bf9105a30c4614812d08e63a4c74c8c270fc620ec3a98be7009e0212416c6190b3e16643f0c66d0e7312f434a4241805201ec30c8b95038e2f34120866d21761174242848b184e30a47f18b750092014c09684af0d2a021411e82370e9a291c4d48f6502d210e2120cbcd172a30c439c804116ea30a42398e930482309a39cc049091601ec30c86610a230a6c61244c3839a072408e811f02362eca122c1cb0392069a120c83b02b706c45f3407b8a222e5461788c107860f3c16f859f0b32184425a84c30e720b0c5fc8041008e2dd45e6807b036e30aa03dc047179a01045ba8029038e16642ce807b136210ec3ed8f2b02b609143118c330a3a1414578816313b1056e0238bcd00822dd40e581c904e606c45f38c252092069c14483690a7e30447b88c2680f701045ba823b048201ec23c8465185a397c613407b8476011c5e6804116ea00a40e3843b0fb61f844868a5913a201ec059815a8fc3011c5e6804116ea072c0e381c903622f9c6129049034e0e742ba82108e7316642cf84c30a222e5461784b511820f0c1e782df0e72011c61287e1179a0d6c4168a7e8fc32f342cc859d186614743f047398b32167c2618511172a30bc25a8611118200a41e183cf05be2fe44188b750092309441a835d0e4a1ce461949b188e630a241ac4b5039227fc30881c702fe13fc21f87e30e8608bc0418277151e304489f8be7031606d454b8573185520c65fc81c7136200a401f8bcd02c6071c11987951f3a20c421f463188ba20b4422843a8a2323041e183cf05be167c2cc86311746130c2888b81008239dc41a8ba7011e316c4adc12f095e256a5d3cc4f18b612bc22f8a8e957b03ac4bf48358c620f0c1e782df118214445c080411812185c01f8bdb1cee16642cf84c3174620d42668bbf02422af462d84af151e2a542378c64957b023c8c4895a906b18c44608511170201046048ba300522e9c55e883518d211c462d48358c6223042888b81008230241e183cf05be2e8c5d38e77007e2f6c62d85990b3e130c25788351bad2e9e1e783c904e609d41418c1d18d2190c13684890f8e0c3255ed0a10f2a3e745d345118c620f0c1e782df11822e8c014812b1e423024023851118d20a1c23c8abd1ff6313c2668c710c5203e462d4ffb88f23d86143918c957b18c41e183cf05be23040148ba31e423024023851118d211e41438bbf10521d347b287e518b514467908c091ec22af42884f618c3a09cc13d8c1d0c861972288cf21181218745ed8f610e9a1d2c7b28fe512de31cc2888c4f1cfe3074146917d1885144630e86410a2212143308297188514465ed8c65231214427b0c12b036e06c40428c6517e2014c41d8c4e9e430a0485087951f3a2af45d3ce9918b52af62398c5a906305944d8467f81460484060463187860f3c16f88c10c6220c433f85990b3e130c8cb4a9580822af451e8a95011e122c4ad9183024204bc07e8bb8957b071c4d8803f00820f0c1e681c9011a058c53f90ff06c12a5654a8a8f0082071c4d88029147a058c0b2843f0fc61d0c329823318092a56020803f152a18f441a9054952b071c4d883c30b320f342ce83670a3a29fc0b48a94906b071c4d8803f00820f0c1e6829b06c2466a33fc0290b3e16645b48041007e130c73b8b91106a2e8431e867f230a2af4245905505362e5a55ecb8b0b3216745ce85170a062a5233fcb8b17220f0c2cc83cd0b3a2e9c1b3851d0cfd29e630d865a906b0a0c40187951f3a373c5cd4831906223040148b9b026246143088473157a10ea419c47f099a3132418c59f0b32130416083c3079e0b7c8c28a9a82b7056c39b482d838e058c4d8482b9ff602123f0c505152918c6460801100260f0c1e782df0b3e0f242cc859d1e4229e418587e104e618c41408287105a0f342ce8b9117422e5c30e86430a7620aa416c5990b3e0f3c1e48a790c62130c18683c305be04ac8c282c10216) (ReplayFast.packedGroup 6 0x468418780bf2342014c01587570ff213923abcf650ead203e05f807b037e130c40780b2906f20b4605480f856e167c2cc84bd2112133a3a8cc371b323a845f481b117a505866058c451d422f72059c59f0396071c2cc81cd03922e845bf8c59189a00ac8d0846b00a612bc3a882bd180a087c25e849113a2243448780b3004e011c5ec81610e9a021413d81b11836417462041619eca1cec0b084388ea32e845bf8c59189a4684257846b0b3e072c0e38599039a1d44602821f097a12444e88a8f121e009c023823d17b2058c573475180a611ac01582810e73438483d44c3817e06fc39c8c5916fe2e840e681cb085a130c110802700521e74602804717b21d440d88bee8ea307340e5842d0442009c0148ba118b21e74602875118811e762398c6b1bb91ce6261807b079e0f0c30c91810cda425414682d914c91a7e14890948ccf11dc2398c5689871a7c3338b7b16d2203c320807b0c3210b42cf81cb0b3216740e6879d0cda1ce410f8027097a011c8728695095e2db4242823716fa145c261473980f6203c3ce866d0c32167c1e783c30b321ce23cec66716e602fc1e783c906162e0c1758b7b16d2167c2cc84bd095e2b2234fc66716e62dec5b4880f00f6186405f859f079e0f242cc859d04e6462c5bb8ea11cbe12f45b6851716fa12bc281909506162e0c1758ac68ccf01ec4078619017e199c139827b2316304c7508e5f17961a660db8c188ccf02fc8d0880f00f61864216859f079e072c1e18599039a199c5c980510d3212f401880850e963cac1818f6f17491a668d28667901e19042168b8f08ba02fc8d0807b0b3e166425e90e52332461c02883030f363e6433384731bba01d2333c05106061e7441b87b30c6a0bac22e86190786166434f83250cce0adc34c872120aa0a5c2398c3aa1cb01ec30c83cf03960f0c0e6866d0d2a197c16c8237043e009a5c7c0bf2342203c03d8619085a167c1e781cb078616640e684bd171e3dbe336869505b2087c013823721292e3e0158b8f00a202143a5874f1e561f341818f6f18b92e3e5c781cd039610b410f8027008e42ee5e581b1036e2f9441d8c18971f00ac5c78c1717ee4284635cf5b1d312e3e0158051010a1d343a58f991e560c0c8508c0a901f06fc05f8ba116fe316460d90bb18d6014413d812b005612bc23980850e9a1d2c7b28f2b0876177c4078b8ea177014413d812b00560c0c3cf905b08e60212859c1cb038e011c7d2505da3522fba170cb93183e30541708bb0a05f0c544ae4f799ef21a4a5fdc28117f53fee148865c9fb73f6c0604f63805e00ac5c84ddd850242825c7c4cd17792d9e0098604950311742328c4d14b318f432d4a4988c62de20dfc1bf0a5f11e42388b7a86f702f44aa42418eb2319a11dc4a7216506fe05f8a49050e1c240df91a104762d9c5ce8b9b1ec63fec2208b910c1e00bc5c7874d0e9e416c7b287cd104e1954314862b174a090429e84cd09d213940a2843d0b4a12a4297898e847702fc524837b0476167c2cc81cd03960dec25e807b0c42087c52480bf23420a1c216802714b219b434a82371502254a52cc59f0b320dec25e80bf14924684384865114b2377424b84af1671377605f8a49234242ec1bd4a59a176315a1bdc0bf149246843848ddd06f6296482e90e494b302fc524828700ea2964605862901f1296605f80750e12300452491a11bba0dec143902f107b20f43a64a4f860e2fda1bdc2870ca2167c2cc859d062241b45278051009a013c6288c15176e2fa407e837b070e0a9211dd1a1050e19442cf8599097a1244015823b231a311a11dc21f0396071c0e684af01f2243c52c89d10c5a009c11d804715ce058c5e950e5850e41b4527804d18ce13345dd50bb885a0a1c87288231eca42ec3f281b1137e2faa872c759029e317285dc1cb039a087c01380470fca2f52817c02b1052021402789bf205d4176143906d149e013402789bf17e640be2668bac971f02140278b8e9ff70a1c7b1842d0396073410f8027008e2e2c0d88b8f937e2e3a7b1cb991ec318b40298f21806239de8bf90c09bbb00ac7b04ba78b3e133a170c0a302420b82540c4cd028929265b480bf1bba2dea48bc283204d1f8629e8f6284830a1c5d48c0f20da293c029804d18ee31542668bc482b719b480240bf984a02fc1208c2d039607240ad81a507161c0461a415b817e2f9c0ad85550fc220c60e581c70b3216740be87dd02f5056e05f8be702b600fc3f0c1b31799056e5f381b516e902fe1208c2d172a072448b8831017e309c316815b16ea01045fc846304f230946088c29211a1f948d48c350fb62f9c7f2805d20b9056e142827f17f230946088047179a07248d4815a817f20c448b8241185a02fc5ba828514922fe40238bcc817f20c413980bf122e30ac1208c2d00f6167c1e783c30b32010424382d917f209e4608864f04da1f1c3f084d294930a1413f8bf9184a30443a8815a90630904616883108e230a24dfc1cb039214fc0d34831848230b448b860d00522e542cf81c70b3220c4020803f17f22f3461484bd0fca12bc3f187430462058c4d4809113a120c61208c2d122e00a46158b9516ea20c44df89d9010926fe3a68f650fca30a2418c1cb0392014c028804f184e30445f3853f035e0e1c61240bf922e00a41208c2d172a01ec1e783c30392))))) (q (q (q (ReplayFast.packedGroup 6 0x27c63086f918bd02fe0468b9b017e0264060863101fa2ee4090864904da0b8c00280750506245c3c887b3070918c60028099011a0a3c61d44bd8c5a4302046c59f0b32001404c8221097a02fc1e781cb0786071c0e68739025e18c4139829305160b640468825180a31342578037057a185c7f0845f1eb610ea412c59f0b32167423887e501f21f8c3168743122e0c42318c0bf0c621ce43abc12f029f11c40a7463180f602642cf8599000a088425e80c1212a03f405f8739079e072c1e181cd095e00dc4bf842d004e010401f82d9180a2f6415e86170c622a54547846f18c51ce6060807b0e721d5c84a8ba08eaf02fc04c80c10e7203f4324826d05c60014110859f039607343ab80410f8d1d5e2388b8902521d5a3e3d193004d1d5e5c88283007618345cb853b175218ac8608823104a3e643d98231064e0cf420f83ac8e73001404c828f172d030600280990e720a3c5cb80bf000a02640608739051e0a2c61d83c3079e0b642cf8599097a133c097828b0442072c0e381cd011b10b4013808d0122215c456895a8e7303042cf8599000a026411084bd017e0f3c0e583c3038e073439c8757173631645d3842d1cae009c171804105b201d41418917134a28f43c880b91ff11d5e00280990442167c0e581cd0eae01043e34757817e001404c80c10e72167c2cc8221097a0f3c1e183c905b220b4014803f174e395c18687570216256a3abcba108e21d5a416c59f039607343e3c0270f3f10b42674739856e1f1c3cf87388f8f01048c8479f8f3e11c45d082bd18091e7e11081cb039a02cc3cf842d004e00a401f8757025e0af4257906118091d5e0e38b9117422e945c58617050618a456087590a06208c5ce8f99090e08c40b489a68183167c0028099079e0f24149864304da0c3406084ce8e732e6c15e8074818312243e3409981821d5c1e183cf0e720b6404c80bf105a0c3c5cc879f025e2572416c0c1028200123cfc59f0b3216745cc82bd062103061e183cf0e720b6404c80bf00f61e7c06088c3105a1fb441b89170f2a3e743f24837977a0ba460d47ed97ee0ba45d740c18f3e0f241e7830907861ce416c81c7018222dc44080bd1fc6234a060c099017e1e7c09783c9079e0c243ab83c30e720b64002807b0b3e072c2cc81cd097a1fb40608027106e460c43788ad857a11c4602486f92aa023451d48378b3e203a3f6c099017e1e7c09783c9079e0c243ab83c30e720b64002807b0b3e072c0e38599039a12f406080270fda460c407d08909a51fb641b8857011a290a3cfc3cf07861ce416c8099017e01ec2cf859917262e245c8827509a612f43cf908911122e823cfc59f0b3212f4844847117411d5e2cf844109a21d5c22083c3079e1ce416c8099000a02fc03d859f0b321e7c5d387ed097a117c8c1812f038e203c41b814110af25ec49b80bd12b120de048808f1262252c05e8944901f072c0e68027025e050443b47ed80f60f0c1e7873905b220b23cfcb93172209d47f1863b08be1d6c5d2908910ae2e823abc5fd07860f3c39c82d900f617bc53247518b3e11042684739800a167c0e581cd043e0104013842d09a202640e681cb0b3e166425e821f000a010401380c1017e1ce45c9845f028218ec02f81cd0082072408d82e3088e1fbc8458d4d04b11ce60e681cb043e0104013812f028221e2060c42d000a02fc5cc812f095e21bc0a0842d182a0f3c1e48309176e0ba446a4099800a072c0e68099188e10b4060821f0082009a060c0c1182e2e6c00280bf079e0f0c1e482d900ea0af413a814106122ee41748a3b011a22e2060c099188e2e6c05f830f17720484060430f879e0f240e681c9023613341854099982e2e6c00280bf0b3e07340e4844100be18ec187811d02422ee408d84cf0d5a0b8c04c807504ea09643cd879f1f321fb48138d9d1cfe316430384c388ba196a04cc63b00be01046a682590f3e1fb473f845d08c6026414c8c58861f0c3c22080050b3e05042684385864a0adc15e80751876010414a9190861f305c00281cb039a0724060811b05c60c3c10f8041004e353431d805f04b2217c3cf82990fda31642318e7e861f18ec02f8b9b017e01d413a8259037f1e6c7cc90a08183305c5cd8005017e0f3c0e583c3079207341848bb905d22194431802700820b6403a82bd12a902ce2208ba6800b00145bd84c3188e014c01880bf23422e6c0df80b30b3e133c268830f09ca305c07e80c104e61ce403a430f89860014623846516f5001603d80bf037e130c05986190b3e0f3c1e18005094e0c3c8d08031099e134484482d915020304257838489cb09ec849438597322e4c31d8ff104f60a045c98b91172e3a846cc90ce861f00142578b68800b01ec05f81bf098602cc2cf8599061e2da45bc812f097a2e9c84482b70009030614680fc800b117c01b84e50a521fe4002875501810c3e23980bf2342130c1878b9900a600c41c2452d810a1d347b290e108750c3e05f802b0f3a203c05f81bf098602cc03d859f079e0f0c2cc859d061e0b64188875104e6462c5fd8d990a762f8c2a98c0f0a5a3f8c54b47519d2620da187c80f005602fc8d081bf098602cc2cf8599097a0c3c3a88273051a30540288ea28ea307340e5821f038e1d4451e89a9115a009c023823d17a6058c523475184f61d4460a430f817e) (ReplayFast.packedGroup 6 0x3cac41390630caa2f1430586b1178520a6039804b00160e14016874d0e963d9479590cb0fca2e4a016c085105200b241ec00500da0e145d98c2d172a30a423f883d105120d600280c100ee0e1441a8c2d185211fc4a44835800a01b403980c100ee0e1441a8837117225260368451028a252245cc47f182e0ba45dc48358792001403683cf00e60c240608077028a251a1c2c07b04e620d445c838512b62514002807312b309cc41a88b912b62514002838500d625624adc95b185a0a145fc495b850e0a0460249599172167c4ac84d6917320d445c827301f22dd45bf894505062dc24acc83504e60e143248959209e256c143828117de30143108945000a002c124835912c306c45ec495b906a09cc5f38c2d050a2fe43108945000a002c6eb81b1179925666208287184920d6139883485c30b846084945808a25124aac6430c323fea4a8d18b18222fe413b8b749297190c7fd49458c420b5c123493781121f1a48bc13d000922e645c890f801600f400240bf8396073405f490d8786166434b86950c3e1c8245cc32904e602543e3c14300090ca62cf83288f3b167c002832980c20ca203dc07b18b51e3e015882901461d3e07a874a8e6f3cb47f044c1879e0f0c0e381cd01c2039402282da8323427c74d40b5839607341108073004d01ee05a8c090c2e00ec2cc859f097606445df807b17460f0c0e381cd098204743a78b8108e6013439b808508fa1d3415b8f651f32039c21e8231008613fc19e8bdb12de31cc391869a8e9f0f3c1e181c7039a00f416d80e68e6f02d46048281185d130605a807b17460f3c1e1818f85b6063a23ec61700761e3c7f04191816a01ec5d183cf07860b6c09f818f8b3e071c2cc84bb01c902d603d8ba30b3e072c2cc81cd043e011405a8c1d031e064401384bb085a4054627811d185e11f409e8b810062139223ec07b17460734022859f0396064410f87c6832301ec5d180450b32167c25d901503222af409f8bbe8323012c0c780b5183a01ec5d180450b3e071c2cc81cd00ce01b45c08bbf024e12ec01880e7056e30bc174827b010a3fe43a7418f921a0644033818e832301ec5d18045043e072c0e68027085a063e22f8c4e816b167c05a806b0e6d02d603d8ba3008a087c2cf81cb039a009c21684d100f62e8c02285990b3e12ec09f901480f702c423e8bbf121e245c45c8b81031e1e7445c8b81025a11f45df80b1126e31a403d802b00a202143a58fe51e561d3410d859f0b3202c426081c7039201b40348c4f17e2310c31d8f7108920a5c0c9819113ea265405a873a926f22e45c0812d0056014441e8084922f307403580048f3b1e74604490f917224362398b808f3b22e45c0802b0f3a30ba45cc47d177e02c445c447d88fa2e04075859f01621344033807a88fb03ac2cf80b108fa001439bc07309a111f660e818f08e6028c091804d183a11f45f8802b10521d2c07a82e9185d11f660e802b009a1cdc23e88290e9a1d2c7b2890f1e56096c1b4890c921f177c83b447d88d611fc23e8c4f18d220ec632490d8e963f940e581c91cfe313c03881a48e6f30740c7c27b185d03d610d90a71e56095407a818f0e6d235613b847f0c5e3a32469c2e912c122e6030807a906711ac41948b7a1d210ea456c52f1ced20b62eb8950904b01cc72b47d78fa610923d8c7a70fad0e161c28c11050e306a1c2c27b04fe30b2194c06709a10c962cf84d2845f1ec419240f981f222b445b800500162dd44128b6b00d603e41e183cf070a0b7c41680c117022da45b8822f0f221ecc5b48b810582167c1e1859906522dec260872309621ccc54e48ad800a002c5ba882516d601ac07c83c3079e0e1416f882d17022da4160806d16f22dcc0348b6f039227bc6c68b71045e1e3479581891ee120b61398d8d23150e1607c8005104a2dac0368b6916ea002c456882d057a0e145b888b7852e2dda456c59f04e64254267482d800a20945b5806b16e62dd4060804b11022e0c07c886f08ba20b2440c2eb1f6e0c0a437c61914b120b65bd8005104a2dac0368b7916d20304025852881f300144128b6b00da2de40358b730c762da45ba8b7f04fa2dec23480f8904b2da45ba80c1000a012c051882516f201cc5b9882d21a22dfa416cb75000a20945bc807300e20f2407583cf06122dcc174882d16ee2dbc5b4800b078622041c2861910de0b6472f8ea116fa06cc5b6486f9b1a21ba440c82d16ea00144128b7900e62dcc17483c901d60f3c1848b6900160f0c16f8b811b1a0b04437d18b147520b65ba8005104a2de40398b7305d20f2407583cf06122da406083c3105a0b7c5c082c1028a2552416c82516f20014228882d0c3220945bc88578c82196a416c273000a20945bc8b7500e62dcc5b480a30182012c5bf862f1f4d20960758750895712ac3e44385856e0e1239cc1c70392083a37cc6190cbd0e1615e914316e103061c280c10df246845b4402d8396071c0168f631f4a2e2a37cc385018204bc0958b7a8c6318ec2254385818200140308385171204bc5dc4385824204a45cd40c1800a2e540608bb3024630a2060c06113b22dd2046c08d08c611d4625408d811a313205fc5ef0be2009a04fc62f1b35026602b8fa6811b11846314005800a01ec04c80c1011a027c62c82932129027e0028099011a18c405f8c3b0a76)) (q (ReplayFast.packedGroup 6 0x1443058c2d00620e1403d81c7039a1d0c005806d064e0e4c5de8085180a1d343a582d71eca3cac0738bff094e444a3a1c42d0482182c0e581cd0e8630143a7c21f008a009a3a1c60b009e090460d8c2d070a01440188327010a1d347cc8f650c2e0e4c21e82310086059c5ec404f8482182c61681c90e8610b405a83270e9e3104027905c8e9f09043058c2d0e8610b405a8045180a185c0218bd900e600c41c280850e9a3d947cc894908791d0e018838500f6071c0e68c4d00a61d0c60282d7008a039c19384a70a591d0e029839300862f64193861700a600c41c2807b039202143a6874b18823d947cc8fe5087a25bc11884ff18da0cf430f86df0d6231bc82f905c8727185c0188385038e0734193808508fa1d3415b8f651f5a039a193c13118b10906018824110520e141938393009601b46148743182d0e4e193824110520e4c60b805118520e14266874397720494801881087270c9c306824110520e14614839311861d0c026874f024a02123a7c74b20b63cac41384c50e9d1d0e5d88c5d00a220fa1c9c077061e317408e8629182e01444564327848220a4216860b016a010c1938bd50e8610b405a804500e618341c28c5d072618a44118ac11f3225223a1c4cd18521a660928bb8864f182c414842d016a010c1208bd5070a20a4305860d04820c9c3a68f651f3210f4039842d016a01143068948864f10b405a8043008a18344ad8085064e13341c9c75918b90c9e0268bb8848320a430583850062200c0058043008a1a6446a88b907261334306895b0eb243046058bdd0c5631dc6228389203a0b8c12087df0fc61ecc3a183270462107c3cb42418eb225bc3ec8c750fc209024adc00b0392208c4138f651f32416c21e8085009e25245e391a917a125264ca91948727002c46a804500860e144a481c90fc63d943a98823010a4304026804f0c562eb45e28393209125263068385087a25243a68085009a013c2b48bad137e2eea4a4c60d087a0e147cc8949104e416c042804d175e26545d549499f32183421e84ff070a01ec860862b12922f245f08231067a1b1c5ef861f203d25261c290c10c561d647cc860d087a10b403d896f132a302c6078c0d0cda1ac430f90049173182c4148031100623540228043070a2fe43068bcd11722ecc02680850e9a3d947cc8995087922e609f8385038e22e246ac385038e04740988127176622e62668c310c5243044118f651f3225ec4b080e48d33200c00588290d3204740988127061e2eca34cc60b1006010c005803110520e1445c808500a2013c5e58be5137e1a6245cc60b100601140218011006220a41c2905b104e22e44a4805111a9252682d88270e9a3d94216838500f61d3c5e5866d0c8e25bc8608c210c56187c61186b10c0922e65fb860d0c5e1952401c031105210b43058385016a200c25389a51172256c4a4808492b7072c0e6804b00a2009c10f8bf69173182c0188803134a20a421680b500ee0e1411382a112b6021402688b8934b071c0e6811d0262037c4b08f5b12f522e645c808492b7129c4a4d0570e9922e60e581cd009601440138bb1027e2172401c829085a02d4018860b070a071c0e680e7202a0adc08e88b910061e5482d808500a2013409f8bb09173405408e807b039a071c07382d7085a02d41c28bf700a218bc73b48298c162e9c4a4803100ee0e1403d81c7039a26944d488b9023a038406f8829056e0b5c3f1895b03c122e64d488b9188d20a62538828935326941c2813113521d34042804b00a6269e02689a7027e2eda4d4c131070a01ec2cf81c70b3216740e68f651f323f7425380e7056e0b5c40188b9062126961c2800b13a2269425380cf135227667b2882893a301140058077070a167c2cc859d056e03344d48f9910060c4445c813103c126a64d3874d0fce02140988481188d269e0e681c900a601440268c15176e0c1c08d49a5808a010c1c281c70392039408e89a50e9a02140298051009e30545f491a9186d26967cc8f65070a183421e88b917a62ff44cac167046125261c28c2700a618b44a48f2092f7129c7ee8c2892c30e1403d82b705ae200c5fc494980a600c408e838500f6071c0e6894901c2037c2538c29056e0b5c7ee8bf90fc6256e3a18802929304743168385038e01145fc89490c1a18b46d1494981ca0adc7c6880291730e148c6483d856e039a419d0a3184d1e3e0148ff08c174604002878f00d6182c0608833107a30b46268ba1183600ac272483d8c161e3c4198005009603041c29099070a182c3c7883301823d841c2860b0f1e20cc03d866d000a01a4035804b0032006c060859f0b3216746138b99182a2fa48369063062231543108645107a1812419c83318b211b4623483d989a2e6460a8be9188e00ac23f80850e963cac8318c550e061ac462948378786166441acfbf07921caa414c60d08751e3e4bf860b8182001403b838500e601b430582a1028a254a3a7cc1b0eb2307a305c077000a01cc41a82a300e2030441e860b00ee14bc5f790b312c1182e036807100e6012c1c2860b17422fbc5de8c1b106e1e3a305c3850016012c039807100da00b42cf860b09a500b65dc8beb1736305c016802b01460ba43a7460b803201ec33686210036191c302806d00e201cc025838510522ec45d68b890c5e00ac042874b20b6) (q (ReplayFast.packedGroup 6 0x144616b80de89cb1e7422e83850b3e050c1468311089301842684311838e073407084a701be0adc2cf81cb0b3216740e48449004e1834192831100ea18b46f2882110f20784812875f149e133a224c1c9044225fc81282e3064e183c19243278b3e16642ce831117ee087602f821c864b00ec3f0428d97f200ec224424592de0d0c6c2423b892200b6015824509162de45ba845d00f618641c2832516e600b4336863d051a197414b8b7100761d7c3c687db032208ec74d4325848a01ec30c894b051b122c0158b76848b01ec30c8a59174d078603a8129175d064601d86171fc1013e0e581cd114a229c013402d96f22dec5c18b7308be1d6a015c07b009e00ac22e861914b200b45d340b380da0c3a016c02b00f6013c1e481610cce3ebc395402b8b3e00b4267802d016601ec027802b051a06445fe8245064e0e14623813103c2012c4d3428d816600b4015807b009e0a344a28297186d0a3601680b3182a01441228c47026200ac193838517fa078601780850e9a3d940e381cd08fa1ecc74d402d80560c9c21680b503c21d0c2168327016a00b4028804d176100b62168327048a14a40e681cb03c2009c578802b043e10b419380b5048a0e1401880850e9a1d2c7b28f2b005a0a342538e9b08761fb483c428d870a0c9c21680b5009e01ec10f802d006202143a58f2b0c82091430c81c7039a039c15b865b08fa11343f6825904aa18e41b486f5181d00b60e381cd17ee00b43d9847c83c3013c03d81618c821864228865a805b2fdc017882b1d3500ae03d804f0b3e00147f1802b00da00b4803880e80570e1412280b3000a03047f1804b0032006c03d804f0c322e6401580850e963cac4bf806b182a0c0c628866d0c7a1394348402d870a0c9c12280b3000a03040168fe30096006c0278077079e0f2405a807100da0c240a28031010a1d340f08b97079a0f241ca81c902c22f945d884af014621b44a0905312e1078603d8297212a0c920b0cbb5095e234a016c04b0036311c05a807100da00b461d40b3806205840594191851a25120b0c1610882091403d804f0c320e1433685110d221a4c25382b705ae03540f086e1060e14b40988191182d14b6029847c860f07340e4830700d6046a294c1310d310786029807703c204c42964511864e058403d85290882167c2884529838e0734070868f01bd0b8600d900e82c301ec0278005003600640b0863d05c21396336883685c301ec02781610c3219b47f1869082c3014c1c280c1010a1d2c795874d000a0914027859f0b32167427282e100de3fc42ef85e50c662e945e08bf320f6028c39d814902c10b8622082e11186421a272c0c1000a01ac2728ff10c66307a288c13f09a111261c2807b038e073407080df094e0adc16b8bf90c2e1f82122cc29064e1444613869f009e0e1401882450c7e1f6446042458a52013c0188511184e1a7c2cf82450892133c00c801b00f618641c283c30b3219b43028fbf0d621a443498c33094e0adc16b861517f21f8621d8f5b1fc11126122852900620c9c2888c270d3e014c1c2859f15e21124042874b1e563f944238c1109a20e142888c270d3e11243f08c310c6620ca3f0c1cd03920c1c09f811a889330a461380530b3e072408e81271766409426782e3060e087460842458a22167c26783850a22309c029869f185200c43ec8245186a18dc2948ff1039204740938bb3060e4092122cc350c6e072c0e48c1110162f9c1228521089206943f7836921163dc23eccc350fb2049c5d9806b00d230444058be68fb342a461a452998521444613869f00a603042948b948d3f11ac6144511936214440368bb3085a0c9c05a8c11009e0e1403d869f185612144378c3100623a24614469f8a2201c43ec4511885a0c9c05a804f0396073401389b10d3e14423ecc1b517cd1ece253883c8a23309461588310a211a7e60883c9079a3ebc41d8485186a0e6c5f3836f11dd0c9e19389b1064e013c03d869f12aa309234fc3270d3e309c00580050052013c1c2807b182230a41c98c311d121d0c5d943938c82002c1c980048f2f1334184469f8016001403d804f0d3e02ca3c7c2e304390c9e193800b000a01ec0278ba70d3f18f41c9421d8c760872193c00b000a013c03d8641064e42f434f4743827e0c3a34fc0510c820114021802900f60e14333869f17922f54098808508fa1d343a582b71eca3cac74d8303094e42245ee469f8cce01440228029070a01ec34f874d0e963d9479583030e8604c43c790510876300463384a708fa0adc844478f808a01ec30b839318151d0e03a8f8f18ad1a7e04281b70262315a1c9c011002618641e185990cda20d434880db0d250c9e193804f00f60f241c9813118761a7c396439380f6013c19390bf072611140db8c3e8c17059c0b28934888b16742cc800b000a010c28b838500f60f3c0e383c905221a7c412830d088a25340b289308727013c0058005064e01ec02190bf070a0f3c1e4859917aa2f5c5e882910d3e209418685dd088a20b2193c04f0016001402190ba84830a4472f404f80ee013c297804f08e63162027c385048230b40278c1b0e8631341c983270c761e3a1c9c241009e306c028860b185a00c403b838500f60c9c1c98085180a1d34310894505ae092c7b282a306b20d6c5ec896f18d91d0e120804f1836) (ReplayFast.packedGroup 6 0x1bc40d48359e824042419cf27084920c600e81aa905b0184122482b80ca09a2414c2ab07e200ac79c82d890230b6c407c34d07a1202e20e872e900705dc0f247ed8d5618123f1c6e90c091f862b081ba8f6719ec3d947df8ba207ba194c0f1065119de35286768fb710541e847d9832617440f647cf8b3612ea3e3c5b522cd1ece05d82ca8f3b02ec8b5478f8812332a124c5c304911d7e238888888931734224475b863a40ba0f5c5d103d51d661ef91028ea30fc488c474f806a3a623a6c03b18050df60a9837c838b015c5ff414b838a052a2efc3e30bbd0dde1f383768e9700ec74d474380be421a39dc06320591a7e1f2913a8d3309f4865423b8c4208ea333c3ef22a518ce2e4915e8c5701cc42645e588223f24814872a8bbf16cc8bd45d78b663d1c8bd4249928a1884124817582ea07922cec5ad02ca0f9c0eb455784be40c2297c3d706461092296c5af22cd0c3e2d9830e8a53106408c81f68a4b192c2a1845a8a23101c0c481e90f121e1c3d587c11e6106860d0857889cb3f140f644c5878e0ef416d413983de32cc09c447b89a6165c2ee44678ba2062c0f644498aae3cea222c4131c590e4e20e872a86f30f2c1df823505b50dde2da81d8865306240f4432780d64072183c30709a50c963478fc28623174c10a430f81720762183d02500da133a146c36102da404212bc2350549092e5618b1d063a260a122c41d03ed09061ff84248477011416b824a83c304fc833416186f20edc1bb40f980a2131205ac03b0c2e10f2046c5bf09363e8a03dc1cb039a1d3a027c61f20e500b632587ce805701ec1e781cb07920734015802d011a2dd45be81e116d62dec11d824116f210b423780b516e60c2417480f9009e23440b08026809f00ac04681e104822de4216823b00f6072c0e680f9009e087c122404f805600b4046824116f208ec03d83c903c20f3c05a830916ea2dac5b982e901f2095c1c2845107920f3c184804f10620a7212bc42d16fa072c2cc859d039a2db428b850311ae0916228802681f3167c1c984d2816b00b4015808d16f608ec07c824116f210b45ba81e116d604a405a804316da11145bb424183c21d4211dc08d00562dec0f08b6b005a2df41c28b7f08f608ec7118b78847700b4015808d16fa2dec5bf847b16ea07845b58385085a08ec05a888916e508ee5be8b7b16fe11ec07c85990b3a010c24b8b6d0a2e140c59f421d88ea446a0f0c02b011a07840368b79005a2df40348b6f00d62dcc31d859d0a9a012c5ba838516f6119c3ad852510162e0c3f78b87211619147b883691f2e1c145c241e1805a00ac0468b7d01f20e140e481e1204a0b8c5bd823b16e60c3c5bc8467043908ee0f08307011a00ac0168b7d01f20e142cf81c716f6133c21680b50052010c0228b6d16e211bc2818617180610f415b87df01ca1f3425385d709c10786015808d027e03e2046c08d03c2018448b41e1811a1f1c033897e811b243c1c2807b0396071c0e6823b08ba0914002901501be144425382b7051a09041108027085a02342ef829303c2217a120c90f039a071c122800501be0adc03d9015094e144411d845d070a07241209025061e0b8c0d7832684830914002890f00f6144411d845d202a0a340e681c701be0adc2538385079e072c1e4830903c209043f6886310ca009a120c23b08ba243c1228241000907860d781e0848b08ec22e890f005a0e1403d859d00ce0194045806100c6153412280c10a220904001424587920f3c18481c9128e24f44a7818b17ce2f941748bac848307340e380df056e40542538385035d08ee4878329012d023680a807b039a071c06f82b7094e14440168385011a0a341888c05035f185c192402d835e00b4033848709c906be016842d00560e1403d81c701f208ec22e848516f62dfc30681af016a00a4021804516da2dc41228b850c3e090412b88230eb219545c1862b0cda40143588b8684af3d947cc8fdd0322129c15b80e4848301ec015838504761174016848516fe183421681af016a00a407c804316da01145b88245170a187c0398221039644bc0678241170618a43ac8ac1104613fc7cc8231067a1b7c2fd890c848300ac07c802d085a0e1411d81af016a01ec22e848516fe1834014804316da01145b88245170a187c33690050d622e1c31590c11582208c7cc8994835f12145bf860d16ea11745b9862f111243045b588211e5613340368b730c5e11745ba81cb03922e0c41f82eb00b6095c2268b6f06d206ba11dc23b005601ec01682410a5e2dfa120c61910ad08ee01580f9005a01ec11d8b7f0c321124036813f061e09045bb44498b3e21bc269423b805603e45ba802d085a0e143288449016a08ec5b9813f11122daa224c60d001614a441187590caa2e0c31590af0a7a2e1a11dc02b01f210b41c2807b016a1122016c23b005600b407c8a490c1a2de431683850b3e2dec6f288211fca133c2688e7f027e0c1c5b945299f323d9430680290086011421e8b6d132a2dc2224c51105422982016c02d00562dfc11dc23b0b3e1124272c5e3000908ee01683850b3e117411d890f09ca30b462685290a5a306c26885df8b3e245c18384ce8a5b14a40e681c900be0bb45de89170f1e046a294c06500c2306c1768bbc89cb139449b85288a23071c0e685108a5301ec0e381cd0f3a)))) (q (q (ReplayFast.packedGroup 6 0x290c54a86cd055e2d9a0f9c3f10b9218cc89c835d06a207cc0f24a9587e20c9489c871f06b64062486cd9f152a02521a6c3f1069a24325e3ccbd04f2331a5e2c1651e792f0e2138bbe94870fc4521871e978310342154bbf87e22ef6208842a9777004c012817c9773147c01f801702f92ede396872b0d461f8a5dac6a922d92ece1f886d30d161c7a5d8c0b903a92ebe18d8ad49757031c0574b9987ce0c3a5cbc28704f63ac246dc8db0f0d05ce0b98411083a2b025c7c3e71e652df622784d496f3190c15241739ee605ca5bbc4ef09c92db608e820e95e3413c43681f695a3118c6754729865e0e52326c2ab16d905ce0b9864d0e522b040b9864d15a20e7c40d4ad18e523fd45cb8387171e202a394c3a3073a3fd48938728952f02042b781ba91b71dc40dd464d94b22cc40b983a3073a193446d8a71162e2b54482c07f0636093c52a80611262369247ac11d0636093c52a8ead0e061c1475590451d51236e1ce83a3162e29c456a88b180fe2e6452a482d80c620b2326c173073a0e8c5b283f1023a241410781c711b61934458807f152e2acc50a831b01e22b4447a8c8e95a32b441074a9796ca05cc458839d120a047410783a311b601fc32682b7067a2a5a568c3f10a3e42441b382dd1006187c36c86b10e5523d67eb83d091630e8c1ce8905148a294c4d389f907461cac7e486e30d3a2e94288464d838e0fc408e823d06b60254458864d063601fc1e88fd7059e200c56586c11932048464448b186b20d6c11e81c707e2047445889a707a23f5c167901103ca200c2ca8a6902ae1cac360856921f6373246dc3f1056e0cf411283cb06620d3416c80c701ae009c46d88f5116201fc1194905873a0e8c0fd890514e22c5c15b833d00fe2a5e56a8233823a0c6c1278a551ca60274848809508ba3544014861704661e547ce874f1d4d295618d824f198d215642a8716920b07241f8811d047a0d6c1a68359012a241452a864d0636236c55989b900fe0f44808815709ea13e45658ad102ca063464d4a559162294c4d583d12022055c27a84f914d229b40b286c1031a3752482c21f039206140f8890511b629144dc807f14aa0f4415682d122e22b442b081bb0ede1de41bb812116f92956146890d85a20f42482c1c914e20c6c326c3d105a201fc146cce10e26337a131c03d012905ce52c83f1023a2bc4482890316f2193411a890d065e098c1b0821702e60a32486caf1023a085452c8af116f2193411a8a971755193608e8a55042a24341978905023a09b43268b770731295655c8a55063609a48a4806f1b5203c40fb8a1e96f329645788baf1606047410a832f072a241408e8b78975f2bc408e8baf046a0a7410a8a97952e29644818905023a085c5cc828d846a0fc41464baf94b22bc455c8a55049e0c6c7524bad924e07da578c3f108550a365788f4507960a325d5c2a50c8624347c44ba9991e344c0968dac921b01ac4864ba7991e31fc0918cd8974b0c6c5384ba380c606925d0ccc71b4a047c6a84b9d9fae409416f4b9b889a133a5ccc06315292a5e11a83f1007e00f454b4b9784d201bc8a4811d03ee08525cac24f162d2e4e2da859d02ca2e0a5c8c64d00d609b25c7c0fd04892e2e32e8fe9171318fc3944b87801a046a5c2c69d1f912e0e88f8f3c97031ef43bb4b7d99321c4c64b4b79833a2dde0cb821703920fc45bb901107a12dde1f8823d02e60d825b9c69d0e592bc606b8af096e3018c0d54b6f807a0b625b6c11906112dae0348fd696d3449c13587289693103c2154b138ffe1dba578c3f103ba031c45c836095cf0d846a58f4495af0054070418780ca061a563c1191eed22b620d88ac9583047410a4abda092367a17ac78901e21eac17a4a9d83120dd254bcf4507960d82401c5c310052a5603081f694cb449c5324a8f80de406a540d00d0a99297e03f808114bd2996304914909a9298608e821694b31ccc5b2481b883a206a527cad7146e0ca458c49a993522c62524c3cb06cd291e3d3878894870d6c16d4a3b876610924fac6790e3d27be3558fba915b1aac35288ac8f631ec48ad49db889a123a453c8a70b1a07ba4a3c3d1048a19d44a3490f9e823efa40dc81b121e202a4e8cacb049e2c3a4dfc41d224e206c40549b187b20c3a4d4ca73049e2b5a4d3ca4501e227e24d2c2251171267e1e28360932b0abc1e848a783863c943d488a700f124c64988ad4914b0374452497b933e03c44dc4971882e1cb24b7ca7b0f8e26e24a4c949150d249e08a892692c310240f746dd822e1b72089c1cb06623cd2086c1130219256e6d491491d491f7e07884090fbd25568ad894f8f4e1df24a6c0eb048925263e389c6928f043c15a49419d9e1c4c768493d8f521dda49bc16d02e6009a49ac5bf097524c60788a34924f043c013481b901a206c0358244922f0c7456a490fa0e2206c486c06f03ed23be0c681b891ab0f2c1e08362821b043401348d39626062c50a48d186661aea461c36306ca011c12348c1924e24a430245b18b6216d44ed48b98662009a456c3f11e6a3d2c1998604914f0bd41b581e8914b171c0f247e38dde1f8a444cf4b1a7a0f4242bc40110ad21be035853a90db01ac85248658756217e11a82a090af0ffc559484d86660f42423c9e1061e2d2241fc5ed0bd21bd23cfc42f0f3d20461f88810906f) (ReplayFast.packedGroup 6 0x1dec3d387b915aa0c5c154816305962c5c3898f3e92f705cc57e496f8c3e3de24a4c17313662a1c54183df068e058c1968a7a92830cb436188b182c60d22415c2851d9904665b289e9023205cc3788afd0b6a0b265208b6102c61d642b08bc28467187416e411994e22d241e083bd023a25241198119042508ce5a4817307d627d45a483eb02e608cc4e089b3064208a473290d5227a2502119cb1716920ef41e0894907d620ac1e98173023a0cb445883470ef61ee4164823319aa058c5d48dea868f16d43ac42c984520b24389834691632d241f588b0905705cc08e8a83064202dc6ad904110563994005803d1012335414282771d9a3a94321886c92b745dc212494994c22d240b983eb13ea2d241f58bcb129226e44e3824f12b63a944df897a92932d241de83eb17960f4c5b68aab12de2acc5438ba5129125be5e5896f049e26fc7524aab979605cc56d8aab049e2da47524aa787be16bc0b481d693eb2bfc4fa8aa717a208a46ad90411cc91f6620387d894f71dec3dc86c306910b2605b82c90f8d25be0b98aab14f626e44b7832d07c208a40b18bcd8ef61ee41a24ba98a3e00fc00b817a974f064c2e88375225207b25d2c22917992d2608e8b49042d2e8630d86da96af3d5c1a4485390a61d1c3ac4b3d801e005c04a48558b6a0f9c42a8376948b2e945d78a449667007c00880e0961f10647bf4b0b833a091254cc66f09a52a06005817c94e7005400580e28e9711743a54a5f8ade15a459e4a598cf62d42520c07f14e128de2268a80946306340c48a30945317ec2f986f4942b1dc43c349f5954e0c8453949d18c3e1a4a0b9cf7302e50ac61589144934f12847d147ed9d9e39941618d5a8d4f1a9c3f649058be61a4a294c19d032e009a08cc1190a522024037830891eb0fa45e048b194e20c84552480990120c32415d03701be0054158916f10130c2432490a48f67296459847a38b7e3e8a34fc69f136602e454c40ab81563fda119c07f148105ce08e823307ea05cc52f81c7042a10740f9cf4b03e510de20e872f048a152426a411f974e2ea408f81271abd0bd62b48b5683e717240e39139152a19b4074417384660fd45ec8173023a109c39c81f30b9244e4319835d06a210dc0f241f384662f647ea811d0e720fd42138f4b02e60e8c1ce820f03e6206c074839311621d8417a807f1356294c5ea880913e91d862e28fc30d062a5217acbcb023a039434f8c7f05ea2ee44d58a6902ca348a34fc0b720550bd663f882b17723544691824f13a205944e341f3937229ec5228acb00fe059429690d303e508ce52f823303f60bd452c8b3285eb1ccc52f823303f62cc2119ca5f17b205cc08e821507460e742138bcb16d22b5411982a90d3e28dc20482f48d3f0aa40b98bd9023a08541d18bcb084e0e741f983e50d3e285452980f100fe2dcc3b0876d0f4604cc3d980b11616200c2e38b0f03ca15a4602469f85522f6408e8215084e0e8c1ce8b6902e62f2c1f984050d3e269c4fc83290f121eac5c282f88d3f0aa408e824f120a01fc663851f11ea098c04a86bd03ca412434f85c71c5606245144233823a08541ce83a3067a2a1c520807f120a08ca52fcbd9023a083c10b842907460e7456a8b17072603a420e8b6902e62f644048a7100fe23d2404c6451796072420e8f4b023a0d741a886b11f2e0f442718675056a003400a802101560254302824517421b5c30d88090a82093c24989ab14d2297c0b28ca091630cf453d8a87148201fc458823391ea0d6c1194c0b8dca4372604c4f90b4130160ac81bc98071e1c600c77103712fee35e81591e792fde26984d50942443a5eccbd907e6071c5fb85c922722fec20e80e91e9619b454a4bf796ca1ccc5fb4bff86c2188c1b24bf797ee2cc25fec07103551f6e19787da97f72b045fbcbd907e62ef25bbc5d10ab62dda5f9cb17149f1bc45b049a98f160eea3d6c69d0f590bd651b8a4f13520bd221bc43707a12fc6338869497d710ac207820e97d30d8c1e2842a97ab0f8c05b831705522f544a7c94f05952d265a48b6c97cf18847a94be5883e085a5f1c06903492f8603f81bc97bb190c7c44bd997b229825edd025001640da34fc3e50d3e40f43d94bd996da2f5e2078f8696e710243d48b7305f12f561f1852d108d2f4e5da8fc890ab1e0442a4bd1954e02dc4f542c98efa1e9c1644bcd8efa02dc15487a705892f2e5e58317063629025e5ca45064229ea0f9cacb0ad206f20b9c173179617240e381f307e204745e68685042a10747a58a94979b05cc89c8bca971318f45c44bcb83e629825e4c6e5178f13bc272c5d109c92ed63518bb49787434c0de4ac78b5e2b1a5dfd0250016405a56bc263007a2b5a5b3cb671cda448466e4b67978e09fc1428e52906b06740cb883495e31dc40de4ae78b5e0f64563c16503ad2a561c980e90c8a243a521c3f106be0b5c0f241f387e207cc1d1811d085608d41d183f1078a0f1c2078ae6921b43c421541f382e62efc0f9890c8c9b0fc440882db0b320d6c39241f3881a047439c81f3023a083c206839d158e19343248af0921b29c45e18bbf073a05cc1f8811d1faa2ecc39c8f4b03e6083c40d839301d219145218685069a243c38c890d00261794199836717722a52486c11d041e0e7440d890d152b2b5403f8a55162d290e5d983f10e3e)) (q (ReplayFast.packedGroup 6 0x2b5451a8b610fbe158408cc18b11b5016e180805b061e04640e38f73122e3f241f6841108561a8c3548f4b0e560e8c371838f15aa28d458b8afd0a3e0b942028329065a44a41b9451f95aa28d45b28b1715fa10140e1870d07c226a41944301882e046402d8301067f0fb419f405b861e2b04208805b0e55112e51888d2804b00944d5405b82320fb40e384111e963f2432286a300b60e3e2e4890e80b70c3c7b98931061e04641f686bf082210ac1d18f731f921a8c322838f056e09cc0e3811d14be147c29086e7159627ac6da8c23064e13342d882e1128e3ab476d8e370c0e08e41e8805b0c7639cc7fe844b19c21f9c0178b5695973f2408c83ed082210ac0e385c309e23e8c2658db50e0636c414d811f03ba147228fc6e3061e147a52fc1c70d62297c34d8ba114c213c427f85c30b42131c2658db11b56364c3a6c4630e990e3e08c83ed0822071c7a5838f0b9218cc89c86b10c3e2bfa1c7c41102320fb421583a30d7e0e3a4b7c40715950e3e208811907da10ac18781c7023a3dcc1c78fc912de1a6c4f589311b6925be7b9830f0232071c498864512de36d438187051b6236bc87d8d8f163236cc5a9c6191ea52c663898a4b16320234518496f9f2e25bc0468a4b1b652bfe7a085e495eb10443954a618c461b6a52fc6b10db617a47cb49eb93d62d7457f49eb8d862bd24a3c3a107460cea170c92905c21812397c061170e025a38ac28d07a116c66118be28a3f2bf458b8a3517ca2d821c7c41118463f2439580ab20410e2656a8b9514e10c3e08c81f303f61eca180cf73122d07ce20e81c707f607ca164c38b074d0a361c789468233047410b811d041e0a3408c8c0f0b8210441f580e9072610ac187827302e604747b98baf16da2a1c378838b0af6091426682c9092a01fc52f8cda8593307c04e428d823a083c208811907d610ac187827302e604740e4839301d22a1c1bf838b06021bc41e88245175e045414682d112220c3c03f8cdf16ca1c54164428d81d20e4c208811907d60724187827302e62a1c21583010716091426684cb175e1bc41c4851f16ce2e2c84a8a6100fe186c146857b01ee32f46508ce106862bfa28fc393082204641f581c9061e09cc0b98a8708560dfc4ca80e906020e2c1228115175e1bc43748f4b023a147c04a909100260b74397868d0b6227ac57f8b5302c602e469145b18b620b22611c01d002e046a610cf411fd50b86170802102350b26187817304e627a41648afc983f13342464a61891e198a08cc11914c11d860e48f4b0ec1307684d8e6a96db10441f78b8b0c36186438f411982322db24a3c1531839046608c83ef02e60c3c1398a8701d20e4c0e4841108560c044a34c1d8d720cea5f2c32d174f101c5d34119823a2f94598811d041e03a4357811886030dfc1c583d10602091208cc173061e09cc08c8429023a083c07483930e721044543894786fe0e2c4a348a587ee22924d9c189136505d62e183f701ae05d260dc06f1f0930660f2904d05b127860b189e095eb1b0457a4c1785760d1260ac2e506e1304e26d813a9823059c79e4acb8f0e1f0454e4ab385520f7439e4a9d865a2a72541c3e10e2d26a619689a894b316347e742c78f4a1cf41a082c694972d9452c8aa493571ad4353494987f20f42035c06b204925061ef8a83154d24a600f80190235211e342868b0fc51a7e20e81c91e9624a4391432596c2058c4a4430f94c23dcc08e820f12821a7c0b98c0f0b4617041878a691356292c553816907be1dec3dc8801064a304452943258de229b43638f3c861f27a40b98afd07d61afc60785c1064a0f7c42381630ef61ee41878ab31596304619687c6861f0fac35f8b17080a0c3a607c3eb082207247a5914d12531a1454a430f865a0f7c1f5841103923d2c1c9832512522d440b1830f0eee1dec3de87b918160d245b086bd0dce1c7c34585e493eb1efc3bc8758928329c44fa894113d130162df851c96bb1b1c5ae4c01880a43624a0c17315fa25045b24bd98ca201dc15048ef8ac223ba5eacf570eb125064dc877b0f7225025e6c3df02c62f343ac494187be250458b472f8c0a1f8c354872e97a3010c0bd4bcb86720f42012c601004a0cea5d4c01d001e03825d2c01d01c10f361e6901293730f7c4dc8b64908f0f7c553884696af3e647f04b49889a12524f0c16713c12b6e1fc83249557087c110829e922f245c5984a87881e0ea42154a8382d22d5a53dc23701b60b724fac69f138f0fac35f49c1807a03824dcc1631e651a7e7b9869e82bf062c0dc414b82be052a362c3ef0e411afe205833e8d3f1a7c5b645e78d7e1b142f347c78d8e0d2234fca61154a2b543e383ef0392103c7a5876113d20aa418b817307de1a7c57e811d01ca26e24dfc3ef085526e60b183e303a6348c3be817f0f4e17048ac82ca867f0e84215425f867e0b120e8c25f03a126ce20387bd1e4a0dc40f4824d01d60c223e3c7c716d925ee600877a8f8f1f1c530494d87fe14ba055c30101551f1e3e38b64929315840dc47c794e225244f48aa5136626e43e3877b0f721dc43bb87a907ca2b5418b82a912f61b0c37880e916c21a740b18561069206e41db8185129a0be24dcc40f08560efc1e0855703e211124a4c17315fa3dcc4a442b985720eea4d9c97b1ee60e844a4c9e912920f9405b87c70efa) (q (ReplayFast.packedGroup 6 0xe543e14f359e6a244a79cc3a308553cd62fb85ef085a123c246865d012621e270fc87909ba246a484c7351211244e70f89129e5b16ac7964ea187b2337a445c5a31d42222a518c5cf081228c42ec4f33958e05945e14f3180563d02796c5d91ebe0ac23c1c7830bb13ca62048c6a9e4308a41968bcc9db7058c0dc488b8b56169c445499f933e10aa76ccaa7223e141a768cc550316300a755c3ef17793a8e0bd851a9d43071c7a046018b8e034c0f245fd8bfa17dc2f7860111813a761fd81e49d371bd439545e1873a1782746c3e91d1939862e0851c974f0cb43728ba6998b39cc730827b19893a660e385c91e813a4e1bc87509d1b0cbc1ce83649d130cbc1ce840b072939fe14790a49cef10b400d842f00423dcc7f64c7782ca31da72cc185036207dc07581349caf395c216801b085e008426885dd0b763dcc08d8203125e1ccc4844e579c3e10b421784d10282123c4894e2b885e10c47154e2d838e16f47a04e2b839216826aec28304ea3b126a6ced91cce0b0c6ae46138c26353270fce2b1c3e10b4230847508de3c04716829b1dd538de2dd85dc9c5738dc70f8e2d1c560a6c22f8ef09c6f10b47168e1f1dfe11c4785829b1dd938b670f845d0036004c04d4e2b88be118c7864c3788ee30da711c3a307d22ef270fce1f1c45211601d88449c4710b47118ced08be33d2711c473085a119477f4e1f88ee10b46f74ad188f22b426f7c46f08c233aa6f2c42d085e04242684ddd8a0a10fa6ebc1431aee01d415e8edc87030e048404dd58cda19c418645f38bd217cc34a4dcf809a049c23f80849b9b1c8c89c85bb042110f601d843c9b6b16ec3624db3839e08426d8c5770bb92206028827b110136ae243809a9b4b04f4131405980b2120225ecdcf1eaa12f26d1c0471d39367632082a29b1b018484e48b78282207a308c4ad0c2222dc27541c58c7609d40e28f2d0321353615f8fe09a97264c33d89869a7b18f432482a09a2716fc884851c85e3100c1ea832d084a0bc43e84cdf82ca25ec5634ccb8312300c7e74c9b875a0e6264cc49b1f41211630b8844992f18ec8054c95868637da647c03f1b212ce654f867b1695137e26f898309b2261a26fc4df09ba2ce25f4c3e917d12116422843e84db01941364a81802e2a02486c3eb121931e61e3842a98ef07547af85d898eb0fbc38f4c738b7a0792637c5b70ae23ca2636cb8f216e07b2635c759216e119a634c49b0392147c07483930d121a0c3548c2098cf1aa42674bb18d121b443924b9187be075a2bccb910af11d7e2d98bb08cef09f43af42b3856619da4a5c61b12950ac61ef91728223044415848ab879e00ac33c83c305bd048e09188aa81eb015407a45d787c6175a4d2c3f3126e26941b34c65a0d612442c04c63850609d475d4bcb83962f2a630c53f189d317e2388d0098bb00740be4c5b87c6076262cc0150016039a62bccd904ee3a9a62ac40308cd2586078896098a7047c09281210252320a628c131025e31e2627c07108b5313600a800b01bd312e6258edc948b291462581311929312e5228dc0986330dc6188d008af339642bc826a988f449c585826c988b383c1608d2a9887007400780e282a305440be4c4184ea0a046664c35843e30d25cbc5c90e49200e1f988028fb707243ed4aff972e2bfa61fc0b118770f640ec4c3788f211947854c3584460b6a618c46319d92c862d385a5164130be33c802a985b0afc15e8d7a86c7186c30e8362985704bc6424c27990233540978ce4984b0f8c18f85d6983f320c607c4b519f12e5e5cb8c0f04fa3322607cb9719d112ee2e284ba97cb20342a54b6d843e2db24cbc0b9132d2f8e3ec8900975f033c0134ba18c42423a4efc5a90b56169c4ef4b95801a002c08d450f8a1e438a5c3c4b51de92db6110829c96bb0c645b34b5787e244025a6c3c5077a0d9a4cec78303d9203e05d80b713390d4e1a9880e850b0cbc70f427f969a09fc13c8285199109fe65f827f1ca92d3673e8eb104ee33a258cc3cb07820d9a57fcea519aa09fc7664acb88b617d427e4a498c3a186c80c82dd05b6010c5244ac18a863db252fc3f3038e22e67a588b907a12916092812919e929062fa85e90db128c63c181ee937316a42d385a51699135e2cd84d690a338d466d81b11bdd20c600a883087cb19ec1f288508f8718042fb86f485e310240e182f08ec310743b0451f8b823f0438e87231f9a0ef41c4c6a90e590c961928afc86e310242334325922e0c9410289e8864b3dcc56a83711f92245c0ff8a35081229c4208872b0dc61a741928b1707120cb488687bf0f861ef43bc87ab13d62a941f5851f137127ae18989ea864b3dcc56a891703fe28d420486f116c2062c2338a1506491c560e4871503ed27d631990c5227127ae15482f6935717047e6872086e3245c1028afd122e07fc208872b0dc63dcc1b849a993ea2a72498c5610316300c233437193d228d456a840912622c5c1968a9d0f7e1de43db89b907de0dc2498c6f10d7e2d841f78467216e26e248bc05b1321234e36389408a3f1ddc3da837187be058c3ac83490b461af4390430f8eee0c067928fce85e33c943de807903d20bc41b8405b823a0c3c10a841100b63dcc180872b1f921b8c34e8a45061e2b544988a350a222c5a180c05b1ee60c3c3788300871f071c1c743019482) (ReplayFast.packedGroup 6 0x3b3c7c2817b06423e1c649887d1152058c2148d249f0f3e14110821f193b10a414e4321804600440bd8221043e0c8443f807f193a09d464f4f85823a004400c80951f0a10a45554f859d9e0fb41f4821f1f0a04bc03a82bd0be20044011860302f621fc36d8d171c113e1614d8011003e047406f85ff0be21a4c6b74ecf9d9e17fc2f886929d9f10a47674f7f8022006400f81c701be0012617c223044a0fac61a8c2f07a13de647286c312553dbe34783f91869334e140827519a522360b1888c9ed70c8c4644f638022008c104817a9ec321dc07888dc9ebf079c1064f5b8d7a0d227abc07f1955220e0b2816711053d567aa846508e637fa7aacca508be329a7a9c011003e037c56d8b3297c72f8c4764f51838e0fec7a54d1791761b0c465487f9176058c43f4c93914602dc43e4c538fc63eca628c6ed0e4d047e08f8c5318a2324c0958d169e9301a403888489a97352c4ae4f4183960734013892122e93a6671d8df7036233926f7c30d02b60c22404c015101130de0b98980986330dc6f78c309cef0a7c2f088a2802b005400580e0979311343704ab592f62e3a0c9c1930dca101c7974a478ab22f2248dc0f1055207a452382ca8b4b16945828e7707130e2448d8e371635246e2d288f78e662c121c4c5a5160a23dc3998b1b07f6081c4ba81f3142e16f455a8b110712246c5864ab58b4a2c143998b1b03e6285c319913907f6081c4ba85bd038e15c42bb8fd50a26143c58a81a9160e0e9c0f284b903162c3426d8e3a871323dc5bb838908362ad22f2c61b1ed516962d28209162d1696102897503f6285c2e7856d0bca3a6479288130b4a176279fce1f0e5517962088f3f22720fb447b84dd161a1a0c7e486a9071e1caa2d2c5a50bca2c4279fcb1b04121cc458b4f3b8d8e141a79ac6ed0dce18125b8cb71001e3f7a798c5cf12c1253e05b894f059917962d38b0d0b522c6c2d185ab13920fec5d888f70c6644e436585e49e4711342a648e985560c247a488e905b13b662b48cde9d332584601cf73156907b660181ec871323dc3fd8b0508060e242338b1508662c1c1d9c5751c6d0e2618e80f108061e2479287ab0fa2109429783b315120be434e83888d770fd439043898d760e242088b0507fa0fe447b87270dc61cd458b85bb0e461a144df86ed1d311aee1fc87210b762c5c35d8fc911a31cd458246bb87f21c842dd8b170b822c442b1863313921c7c345859511ee096c4688add0d8e05a42778b150dce1aec1e2872a91a33dcc55a840911ee0fe438f868b04b61c842e08b110b2a234437186e71d331cdc58a438987122c4474c8b051f9223dc1fc8b77162e173c56d8b0d1ee62ed435186a9156a2b7439584090d62387c37a838f0b2e272455387771e4a07bc0758433160e3ac622684d0871323dc1fc85c10e461a141c48a309d330fe447b8b771cef1cd458b4b778b761cac70f872c82d316bc0b48ed88e6f062c5bb425b8d521a8c302402f805e09dc028873704b50b5616882d507a1398600880190129395e80690429c5b09ec1814e2b907e430a240c46909c23fcc2404e1f8c8a1c8c33689be9bcb19b43238604826704cc79181d8933b173c4ce85d88943128435184d298d30a1437a4013802631a24d2c013134922e600988b894bf004c52f49ab802626aa49bc013126d147e009851e908f004c4234529802614a2353c0130d4d2ed60098bb497ef004c5fb4bad80262eb25e9c01317a52ede0098bb68dbb004c36e49278026249a086c013021922b600988ac9113004c44447e380261f8a0adc01302b5179600985e499a3004c8b84c77802645b20b7c01302dd315e009912e9883004c8924bbb8026445a5d7c013202128c60098fcc8ff7004c3fd49bf80263efa302c0130c09009e0098026933f0fa44cf405988d2421402c4399824e3fc20c1c183073209a24d4cab30fa50bf601e806705f924be01f8fde9237004c7b9849b038e18cc89c850f1fb21a247be86df176a0c1a484c4f10ae214520eac16503a9076e1f380bd03b5031600980c5175d23e618f8a9a91d3004c310815a80f7004c03d800491bf003c823489f913e12d42568d76913f3c3c2578d809127106486b488b881a3d4243cc0d105b11f260b18d248f870f8c56345e1a22a178414182751d611e7e16182bd1dc1004e009879e8bfb01d46208c568bef0a0413a828319a117be72a8e6504f632fa2f0cea504f23b32218c4ef09521f22217c83318a910b61f485e08043159463b401b81e20c5c6c74013885e004c00d85c5097619e4798401b9cae246a009ce570bfa004c3e186af004217f443c85fd0036387c217842d09a204fc00284310282222c6f285f70bde242446f8411113e10244df872b0af6319437186f10cba23e41d189a911d121e643c8892924304fc002491b804217f2009c0131c5a17f443cce9900431cc449740139cae28c444985fd10f21cc449787c30026008473b81c91c5610c42e280e1123602e44908893177605946944a319cae17f43e185550d5e237c44985ab085a10bc2688de501d628c444f4e578f86395c2ed8e2a9caf10bc21684d1003639dc09f85db000a3d02489c0d51f2110c6217843101ee143c73047c39e6a0474489842d091a123c72b85fd0bee17bc484865d05260a6c216842f086239dc208839309a210ac0f883bf0a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219c0b1817b10f61004587886290f707044308033043e0fb42128d231bb22f3c6f987d10576436a114c11b0022008c10f82010452231c472888f02f623640b181c108020c541548dd9179e37cc21283411fcd1f2600d887f119621d4261843d073e21ec1008229118e223c46c83d7062a1f243e9877915ce24747ea88a290f7239c3998fd510f5239e0088023044a087c0be83670e660fd443d487583f207f443a48cb8e6a130a44bc40307fe225a464c3150bad21fe43f889c917715c42ee48958ae243b243fc89510fd22a6399887a912b130c00d8895098618cc4514895840e1ccc319887a90ff130c21e887f073e2254450c7331faa24b244ac0110046089410f817d06ce0f4c1fa88950e6623ec491889b83123b6243fc87f087a130c441888500660e9c3788924910b1584768487f8986008c008817b0066084444885b711ce058c1b68c6f1da22492179c8ed12022f8c50a88ee85df0bcc1778ea68453088411184190451046e1ea83d71175006e08e843d006621fc454801b02360d74442820d11361ccc31988ca913700cc08e8885041a05dc1ae81591efe088c46483ff129a1f443ea8f250ee243bc20d86331142226c19488d691431ccc2b481b903122282464c7330c6623ea442c355023a3dfc15c436b816e074a08dc11d1efe23ac45483f51e960ff4112821f06ce1b5400d887f0066004400c801f06d622f4478852f0fa21f4c792877915ce22142e481e501c60ae410a889718aa23cc24d841b1c6e046c8b0436b823a3dfc47588a907ea3d2c00d803306d617240f280b107da0ff439a913902e619e446481fd07ae106c44e88dd0312246a1b5c11d1efe00cc1b548eb90fa006a44ac7331129238e2b488c4916b123c14d848c915f17e42f882210022006410f80970cb60a823eec3f318e50db62aa85dc86d7083415cc41d1e95006e21e88a910fe04740198011003e22fc45a8903003615542b4856111fe240427882b918de3dd435e86d501c623f44858803017619ec42a8886857313c42db87dc803700cc08e8f7f11da088c00d82b9115e226215cc1590446101c0c481b90eda3c940f480f1119e106c877401b8066047447688b5120622fc1108011043e007c00d88ff11c607f406f888703820f8c05b816519be14b468f8d21171a348c1b6836b0e8e0ae2471c03311da04742f880190046180c112821f041a069444c83f303120d9c36c8f510066226408e8019003e106c467811b07da441a00dc03311da22fc08e801104460064011801f11c608340d288990312297c20d88cf0236006a471c033023a3dfc45a89030bf2088c3018225083a0f441ab8c6f1d3522d600882230032007c2e98217042a107452f48af883a43ba454c87f087a00cc1d348a38e6a1ccc495487f898610f41cf887f11462322446cdd91a460b0c6f848839106223447148a39146215e08e85ff0bf217c400880230c06007c39a88e7118207f406f817b112202dc42b48a3823a00cc1f6487f8066047410684171ea221f6399892c90af058c69144c38066241a21ec4c316da2aac2fc85f1087a1fb6049865a887b2db455580330442004400c821f012e122c24483ed1d8e39947528ecb0c2e18ec02f85690ac2442c21e44c3955617e42f884c28f93109439a88568a07172474e43ed920e3dac43b4033882200441118019044a007c01983ef1ea20f4401580050cf23f0c07340338066140c1118019044a10a43e440338a061fb401983e9119617c430186db1a2e0fb242ec221043e39da1f6c3e907da1cc44638f6310fe37f2019c50300661fb61118019044a1f261e881c70f920012019c3ed0a0600cc3e4821f10ba1fb415f8d408fdb19e410f87ec90bb087c16182c11cc91f26008801f0286037a281c033115e10a45b687c907d210a45b688a30be2180c36d83ed0442004410f801f10fa140c42e80df041624547bc873111d5228e2f886030db6088410f88a31a2e140a43ec221043e0b0c2f7485d8442087c42e82bf0bdd2176110821f1aa231fc13b8d3e8f930fb41f48011003e22d476780df10ba324c43e88a90022008c0bd87c8915f00cc2f882210446180c112821f07a210ac0e481c71efe254410588af07420e8c36d8bdf0e263de447588fb1142173c3828ccb02c622525efc023038e00440bd821f18662f7c60682bf10fd22be45788b486430c8447586c712450c8636186c111c500ce0158f4b064200ca429c27d1985140e6628cd31d5a09dc6704229820e0c220e2ce5b04fa3a5a091c4711b4100ce1f683e90442004400c821f10a609cc21485e11f1a327c6fd81410286026c22e848b0912008c008817b044200cc114887f1b1237ac6f381c51be900ce110821f00ea36547328ddb1caa350473d82e900ae00cc28181229bf709cc7304c9f87d2214c7c6891588520fb41f48221043e24542f78c9d99aa09dc75249158442087c2f78023002205ec110822904ea0a0443f8c9e90a732747c283ed07d210a448a47178b6a214c38b491580ee3e1c7c68dfb1f1e21ec49580930b5624540b187590ad62f0a7c7cf8d1bf61cc47c74dfb8bfe17c47b181630d2637ea7c7c5b51ef2214c5414f8d90ce23ac105873111c93e1e42c889504161cc44474c9d8442087c64e8f8590ba22d4767c20b115f1cc4457432180563d2c1f683e90022008c00f811d01be) (ReplayFast.packedGroup 6 0x91a011c0b50c2e361200fd0b90e410066084821680230064019801104e6424400288eb003e17e42f882210446087c32e80230bc100ce0708221043e00444a888eb04e6088c1f680330f1e0eb2070c01104e617e42f88221043e19742f040338442087c00889510066007c13982230bde008e1d683ab07ea0a1200fc8eb11ad006e0d981b7195d004615c88c10022006c00f820710ed007e00885bb0bba22cc08d80111ede087c11183f905b22ccc10084c3003e30d433c802b044a252401185f90be208840a182a10cb616ec39081af073e3f541fe80b10aea0bcc48c88910b660f6407041af8be2180c45486de804708241058f52802322cc110821f00220a740d788d68023008c0a1801110fa0c840d7c42703b1004645985f90be2088410f829f0cb6122c24480110047239c46b40118bf217c44598221043e0a7c32d845d0986046c2ff822305c2004459986911a8d00462f886030db622cc08d82b70022008c25380dd1d4606ba170c5f90be222cc10f84c3023617fc11186030efe1a4443e8321040623d417086e0803f007c15cc8b302360fac42b8c34803f22cc08d88d700360fe44608c350cf200ac7a5841b003e081c420886a803f22cc08d88d707f20ae410f822305b202c461a867915b62464110801f02860a842fc85f10cb600ac7a583fd1182236471b85770aea0bcc44885b318761ddc792835685e7221c44c88ff02ca0bca441c0f70af90c86435801b11ad06be2f886030db60044011817b043e220c19081af1bc523b637883aa91d7088c10f803307d60b6c42bc6790056215a473c223043e41bc01948e587ea1b7a460c9070e6a2302471c3d91e8e2b9a460c5f10bfe17e430188c091c302f44aa85de806b028c01a43ed84e617e42f88221043e19741f648dd8ae23a1a46cc4171e95235e43e89068f1f0fc414245ef8442087c2f7878f19390e461c8838d07a1002602a80a30011233e19a91508cc3187432084890cc108be30982bf045d0e66235839881eb03d43c648cd89e63262465c75d0725231e1fd8b96918b186c30c871c8357003c00581aa917f01046c8479f8f3e357a439c2b910e5210e203884283ab16bc0ea41db8b66076a45ec5990bb900e601c8ddc915f11c4568464981fa1922454c5b71b61228e0288e2c914300fc6cf489d8ae239a244bc3eb1781223e2db8908911b0a3c647487f8b8a2ec243dc61b20690d562d289c883bf0d540ef817e858f0f741634835879e20d243cc3b104810096112802490eb0fdc60c487383922a52324c649188d0cfe205833e90e3101c54e469f87f21a7a434c417176d219e046897f0396115c0628fe290c73cd4395486187de104442d485d89e215cc791485b9e7e3f2242cc6c31e35215e111822508220f42420c863063a21da3f6c3f710f100d601a8fdb1fc11e3e110821f0bde09d41408cc8898717e42f88aab0fda2db20eccc2f006503867a381d8803703841fc82b9023a006c26184110429130e07083f90572006c08e8f51041d10f62e7878e81c300cc00d811d042e085420e8f508037006c7a8841b01c10e262268e5681c3006c0fe801b1ea2105c07080230032069408e89290712227446e81891ec20c746c743ed875609fa1b6c35d074d038600d8209120d006e00d8907023a3d4c1b6401b823a3d4c21e841f0bf217c48d182b907f20fd400d865d075a215c42e401f8022007c21e83ed1ede038221ec223043e0db41f683f905b10db6111821f07de0b640194357913a119c4924229a296177208dc36d023610f401985f10c06130c019890704520db4103835711451b662e78fce86af08a421e811b06ae0db41ae86010bfe17c434a913888270c54212436d823600cc1b689070be2180c36c88a10db50ae60e482b886db216444e836d0826210442c811b0d7a008c00c81a7082e0884112821f07361b8c4928c55031615843c387710e8a06ec5ec870a88270db442c811b087a00cc1d383570daa104a421c189148d104e019841290830db442c811b087a00cc1088861073e0d5c36a8413912e373444e867900563d2c44883d91086104c20d8840908722f446288e310cd104e18a84129083233444d88d688270f6421287d30ef22b9c48f436d90b208a408d843d006622fc10885bb06da084444383e3113217e42f882210022088c00c80230c06089410f886911c21b7c1d3817b02c62104467844508263d040a0813f11120a8438d888d188a15dc53c4841910e23840b185bb07c61af420488411086218442d4869873e1b5447688ff10cf062466f48618be2180c44a86de90b71b8c0d682f29087088410f870b0ca20a8403b8f33037a23fc3b688bb1e4a119c480484188120f8c00c884110863c943bc8467158e177c0e9890111fe23f405880050119216611481c9023610f401982b9083a0d5c39583a707161f2608481f68453006c019886b115200cc00d886b087a08a41cf886907fe046c1ab886107ae3dfc36a88710ad20fb421287d11e4a0ae443480190046085442d81a503121f6471a88730aea22ba114c033023610f42f886030452130e36d83a7082e3d42114c01b023610f442c8011003e037c433886100663dfc2f882230046180c112821f041a05ec0b186db074e10541e8871b07da223208dc01b0022088c011801f098621fc46588750f92046c11480df10b2)) (q (ReplayFast.packedGroup 6 0x17d41ab4bf785b20b7c6d1418198462e540c042df85be188416c4337866e1a1a5efc99501692f6626e8ac8939f0f841ef89ce95cb1cc457248b1865a22c22b1c5630e6a25e22b1c56315b62f3e39a8bde8ac7174c2b1873517be170434f821496430fe42e089270e421a140d78adf8d5231422b1c73517022c8456f8bdf1ee62ecc5e9856314422f645e74be395c62ca44e6891b16092f7e3988b3495bf2b7c1884bd98b9e1e0a56fc7351702388437881f3074e1a6c56f8ef697a703a41c986e704b52f3e55d8f311441158e2b18b288f9f16543e74bb7807a40625dac6db0e4d2ec60b88f7494c3298416e4a9d87f2165427b8721153a1c8a5d6c61d0cb52eae0229016972f131c7da496b89ee2ba249cc1cb1811182e305893902c625aa5c4c2af05bd0ce619c9150918f1a147e588c696570c74503439b81fa0e6a56fcb2b15ca1b0456f4b8189ba2c921cdc32f07351a1e346868701692dde24d8fb484471b04283419f915e4592057c19f04462ebc0574b73853e13e47b6854c821b10640864b6d89ee153a559c0d7046e0b72116c0c704592a7634586de952b1cc44c94a478e6228e2518c2d905ba186486447cb80221f2c6f049ab87462faa3e5c741081e07240ed83ef072603a432287cb0556291c44b47cb83b61a7c2e085d315b615ec17a89ab0e82263c3e581db07de1afc54a8edc9357174c0ed869f0b820bd42bd898f0e8200444f3839301d2191420781c915b60fbc37a86b10d7231d41e882d317d62c545a78b59123602e457d8d6107462a52469c01700160602008c74108221d040ed85c900211f5e6bb8edd024237023e5c9ab16c100461f7801085eb15b417a47418e821f2c54e81db146208321dbc52d11a61de41db87d68e832a743e581db03fa126c2dd81c90b42004c1c980e91c6e1a7c35b86a91d1613f437a87411efa003c81b4a318936071c2dd86331c6e44e47ec850f0d121a0c05a857d11d7113c63347cb9ee62cbc54e81db131e28c45a78ad308021f2c47589e68f970fec0f9889914662c54078837588020dd212fc7a507aa1004154825f156508b606b8026845708ac11687ca96671de461f4aeb82ce06e2574c68b0d0a02d2568c1f304292a7610a8a9d042d2aae39a8b2e953b07cc0ed4a9595a60c6c5374a3195a60c7459747cb8e7e1f2a1bac18905f30dd40f486e30f123c9439387ab0fa21a7417c4375880606240f487871e4a1f043e8837491d70f647a389b083b7076c5b14855848e0e4a0edc7331462076c5974329a0ea069a0edcf7312aa076c4f385b9065222a47be80b11c5219e442a86c116b10ca64aa8fc903b6263c4f382030b7228cc19482e11efa38a434688ea86533f2435186a915ea126c2dc883f0bfe030405883770eee3c945698329162923ae5ed8c4d11d50ca6203832883b73dcc4c789e707ce25545a784111732080c3bb877b1e4a1ee45198ad3081203c40f48189162a10b457d81630d86076c1a48aa307720fac5b9831b0d7e29ba541c5ad0d922a0a165c2a9062e0b2a523d0331ef528ee0408c12946325541048b2e826b32cc09a49d38d7a451a4e4c61911f520d620a81f70a5220d42518baa937f037407942f994760be212bc3a304ad26f64268c68935713745a749a595f60ac44f3496fa16e0ac24aac95100b6263a4a8c73116c524de0c4899c827303c4204807f063604e2496c2351e8a07744cf473d8f0a1e1c39e87c1182924ae1fc8604861f0c3c2ef492992de3f3a00cc0190341249e27885c10e3a1c8c3688925877a0f0c3fd86730e59248e35187fa923f17040d7871c923b1704390871d077e1a2434182470f1e404c26142258e5a46041de82250b4219bc391491b865a234a481c80b09e2240c1224919889a3a4248ac22303ed036631f890f0cb9032606480d9004d243e30d8619118d242e22b854c921304fc1ab49078ae6410a481c4cd0aa521e62e4884086eb21e41ba4901849e058247fc68d207d23f62ca85dc91f72e2432d48f3811a1f8c478c105124123ae85786e08fe31dd43f848e787b23d1c3ac48d987920f0c30248d788361812460c6c702d122fe88f8ac691670fec3024899882e1812394c39d0e510dbe1f49008805f0dbc01741c59aba07123a0c1a10e810b3e1678352821b04340fb48918c82135228ec5c302de1472443c75917023cba43ec24510f71aa462748778d0602d2435c06d10951e7e616879e90d3186c358838b10f61b7c1d388678b822102431c043174a05f2011c03b0045149e20883ef0b8a0042291c5270a4638e2430cc3715d5216e42d816302ce274a42dc9bd02ca2ba212ac2e900ae0952145c28b117d215e30f866f0169211e14182308023004442d4841802221823fdc01110c51f8e00888668f1f004462946dd8022379212dc01104b51b6e0088f348d4f004470f460580222dda062c0110189004e00880128c0700444d245ff802230822fcc011135517c60088936871f00441c7451f8022147a2f7c011108d14a600885288987004435343ed80222ed21abc01117ed0c860088bac85e700445e942e1802221a215cc0110db90a7e0088926821b0044086424780221f8a112c011121d088e0088cd08443004463b416f802205ba10fc01118ad07660088c40835f0044518411b80221fea070c011137d02d60088604804f0044013403385aa) (q (ReplayFast.packedGroup 6 0x7ec0fb80dd030a219c17d426380522a52128c563005221e454a40dd8b0205fc06e4195816a2ba45c4415d921e196a017c639005d03763058e028197229406e8bf6808f196424840299ee617f40238029019616c42b1891900c2098c1bf84be808f00a456d80cb18a60e2418d85b108ba17f42b185210ba6246422680fd091e15cc03f8c8f14aa331c66b8251192e1f9c3f58f650ed6011c10788a50b4a10b40c0404799b211740f3840f03e232bc0ca814702ba0c8465080db008e31fc3a78cbc8bfb00a45e485b1819602742d845cb9b5e049c66d45b1819600a456d8c5307120c6c24d85d30cca2dd43d185810ada336a1bfc68d06e50c9e3988b1a8197032c2b183eb0d7e00a42e9832706fe16c442e820f07d6229406e8181074631e47a2437f92320fac35f8adb03f626ac40f885d0d360dcc34682390cb21892193c0cb0052158c1f586bf0ba60dfc2d8872f064e0e8c39c820f114a02340c0437f8052032c2b185d31f92126c39c87a30b020fac35f881f099a15341b985950d1a2dca065c5d30ac600a4208872d06e61a3411c8a7b05ba032c06e8915041d0bb61d18c79125900a62b180291f91061e37586f306fd04d666c8e33036237b2014c1870ac60fac014813500c2369404a8911172a00fc16e82d907960bb213ccc6304f10bb63788373150e078e30f8366826b00a462281870996158c09a869d07d6174c20886f10e560dcc4ed842b07521b8c5d9857305d904d60c3802901fa158c1f584110de20dcc21583a909be2ecc11f85fd18a500a662281870ac6174c014813500c20fac35f84cb099a10443958373085622dc42e8631116a14e42d081e30d16172a0f1c3eb03f6078c7eb82de8c6301841f58b9d03f62eda09ac5d3030e158c1f580290e5e07ec0308097046e00f416e89ab007e137c1b9868b0e622d544f68b010172058c69440298ac60fac5de81870ac6133401484910cb20dca014c649052e18f42b1818707d61afc8388273099a0adc29084df0cb601d430382330c32186c05881e105b61c7c40f83cb22a200a45238665026a0e22014ccad053e00a47f0878d1fca18c4332c73101022d1a318cceb0c623332324c1870ac60fac35f9071054208e41b942ed8a7216842e581fb05d90a561f588110855066e20887fa830f158c1f585d3030e2fac14a8c130752066c84a8a4906e50dbe39585410925066e14a85d30ac60fac0c38beb03360274107836f084e07dc2a0839284f33a9c13c8ede83370a542e98187041e19242e9856307d62fac08f8c45002a066c1078a87084e0b3c332844d092119962e984df0bfa314c2b68fd50b02312a1b9c41112450a561b98563030e174c1f589ab0d7e2fac107842703ee0a54332861917a519960c2872b0dc621a438f8c56852b199400a83eb0d7e0a5416b8c3a8ccb00544e0803d09463ac404b429587d61afc5f58295041e0ee65e9881b18690a5601e8c36815f0fac14a809105b20f1c057820e86e7158c0c385d307d626ac35f8beb023e083c213829503ee0b6416e8185055e0bec34587fa85f7277c39586e3188d061e34e856303f61bc4208872b0dc60fac35486a3071e061c176cc5318ee291c18d8bd918d1061e2b183eb0d52104439586a3071e1fec371842b0de207ec1d182391926061c32c8665046618640ee8075148e0e240788dc91b8a362c38983431601061e2b181fb0de2104439586e307d61aa4351838f08560e8c64987fb04721a74523818701620e242048f3101e204d43c4878700ee1eac3e085a50542093417d83b906e504d679880f10269061e37882ed030e047a1c4c73115b10bb62b184110d461fec11c83eb05be0ab439586e708560e8c354838f071207ec37886e3192609cc15b82a100ee291c2e7807505da26e464e844d119e12340f2855502b21764578881685db13fc278851d08ae327c1768dbd0e9a370a176c1211aaa35c46bc846305d9327e76f874d1da532762e9856d0b021f5a649c4dd1456169457985cf1251308e26f8c22991f1cc45af4c7798a6291c6348bd90b4a03c42884c698b9e1cc409c8ad884d31bc41344c6792522c02611c6631845315e4ef8c478e6227b456c8b1b188e2c02629c73114e9311e202888697570aac1f58baa988b00ac0608bdf8cf21302517c6c7145d0dfe1bf8bde984345a432e4a618b5600820ccc9ad03aa29aa057c1f70332245425180ae846718641194389a15a29821b7ca3718420e22034c1f1172a0fac40f8b6b00d20dbc5ce90252239310653a89ad1732299a61fcdb71d9204946724bad9dbe33dc0928dc296df08dc5b74327987e0c9c2a84b7394f62dca193c327054618fc5d6451789e2145c03180968a2f00fc28b406380c6019c88841a38346066a61fc609187d233e226884883370684107822d03ba066c4674c3f9b3a2eb61518bad053930ee1508d3d1f112ede14a8bb705b930de14a9018974b412400a8ba4986b08e41504bab9eb22eac16d4c338aca278a0e2c1c51cd63aa413c8ee6985f33d46bb812b1db92e965d281a4985b1a1c49a4c2380ea3bcc13c8eae984315242464c1987c2270a60ac2ab07d644747ac49698bd225a2609c1a1041d2a3e86682dc90a70054699426b80fe214a134c6092292449c134826b151d1e0e2e787831e61214e5b385f710a632ea606ce0319ea06c47234c098c7a) (ReplayFast.packedGroup 6 0x68409b88410b921bc42e9813b008e15b405d81ff140d02ee2d385cf01761762023c1370046068426c8047158504ee1348594826f008c1c440bb9026205479287791f9e165a011c1a10046168c2d385a910822d52011c1a103de00a43788023130e192442085c915360aa418b8b0d13ba459c1bf877b0cf21ee41b98c7504c61af42a58af2804706840f780290de23f2415784b710ce21042e480e50b62008c18b80bb05521824208856d06e626844f18355080a04dc63a82630d7a270c0bf8590826f137433c90890492068c4ea813702761134075807706de0912011c31701760aa42ef83e306fe1df433c87a718ea0b1435e85df0ef61ee43be8765017613742b6879d14760c3c588854b004516461ee832d02ce2e342c845b19082172443380290b1715b454f89b509bf137405c830f82ca29840ea858b0b121df43bd87f510020c3a25bc1a103de0abc37880290c4a10f4523881b096e07ec01486970176137407290e71af512de18b80bb055213742ef83e306fe1df433d87650f4e1e7409d82c506e629d403b8665044e196415042af9f921bc40148a951082219c2e4856d055e24ec2ef84b712ea262c3bd84df123605943b88373089a06f44b6826300ee422424844b7817a177c4c5877d0ef600840b287f51002162c2c4830f896e17f428342af805225720f7c1a10c2a07bc42086f10b922c344ee8405055e17c40d042af8b9e219c2b68295831219845a541ef8342185442085c903de0a540ff89a0852b07bc0d08615052a13640ff804714490a5614a82691082172443381ff06e628b450083531fa2098c010877d0cf216c214ac6f110ce07fc5168a0d1236285a0f7c1a10c2a21042e486f110ce10240f7829509b2011c4ea4295986624dc1aa41ef834210242e786f10c2a174c14a84d903de09a4157830f008e2a42157c047160d07be42086f110ce165415785df0eee3c940f780eb1f9e233c58342af950a2a7c48d8a88852b3f24208872b0c461024378871a84d3104439586ed0dce21042cc826915d20abc14a471b8b9e15b42ec899d102a06243bc85730d4609a2311c6f108121c6a2cac4110e561bb437388410b2a3f24378886707de2ba42158c7507521b7c311861b05ba050c61d8c651e92242a38dc5cf0ada2674796818915b91bae0b18cca8bfb19e42fe466182ca07b2324c73116a918560d086150c6307fc52346258e622aa230ac1a108221cac37186f10c1f183c1f485cf0e622c6c7e781890f0e10ac3e083a302c2093c53a460f8b9e1cc46338b1a8c170f8c799460989ba15b43c145fd8d7a31d22f8c1ff145516c63fa90ea85df02ec4cb42eb87ce3062024c04905de36b41758da68b2f26dc2ef8a768ae70d542ef8a8886f724ec2ef895c86a728042ef89a081ff03fc05c80bb135d03fe1bd893280933b8c75f82e91b8d011e42088cf089a0dcc07f81051f921bc4208872b0c8a1b9c8388573015621042cc83ef1d56050409f8049008e0ea2024c353117243bc024457395d22ecc7558c750752050430d86230541032e1fb80ca8ad7126c616456389e22a72019c6210065061e18e818681bb047406e437386e63f222a5c3df1161151e30788468a832f3c3d9438d871a306a268c3d5139d12f601487ca891f01846d240398c2a00e21dcc11d18890e3e14c866082471834091437f87c6253a1adc45f0979004e2e08012869b0fec1c741a18e6a0682190c4010806281a0d0c1a1179d0bee1fa82210e41068617d81a10de22e045108b2512f22c142e7856d09b23f3c0c48b1d0f0e11343b881b902b20c8459484f10b82249c2b985190a961c6c37686a704490c860ac816502ce273457186330a061b3436983ed12110bee0d0841d17020e4c592897909b22c74084844d03ee2f4c4678541118a12320d0c73505f6068455b8a030b4e1bc4557840706990bee39a8b2506420bea1a6c56d126d0c862b685a70de210244ce818916090bee0d08a2084d32ecc36d41a1979e1cd40d040218b4e00820d0c269021207e45e9839301d209142a085470a920bec0d085c122f2147a0d0c1a117c50bee1fa88490d4d09e62cb854909a109a60f98e20804302f4010426387ea1b4c38f42498ad628ec0d1c5a70ec61d943f98819096e162c2ec419b8ba62f3c5688216830f0c5c54640dd8eb60c8c53e40d98be2140a014cf73005102be0158bdf115501a630480dd0a9900a605782690ba61ce4057856307d600a41318adb033613c42e08fd50e461c844d381af08aa01a45f582490bc2308c06c890680d30fac2e087230d161c847ea84f10e72109c1d481870a96154c28980690346140c609419b84c62b6c01480af0ac60fac2e9819b08562fac1e391390b9218cc43a868b05ae031c79b85e1133e30820cdc263015e158c213819a84a30d341ad871e83371bc40cd872c841f09e403a419b87522ecc1b94029815e00a44a940af8ba6158c1f5825117d602bc014820f152a104439686a30e561b6c37386ed07d61afc56d8ae90c621c7c30d83b881bb18245f240af84a2158c2e983eb01ba0bb45f58bc907d61afc208872b0e5a1a8c0cd820f0cb21c541dc82ad138202ba06ec02901ba2b6c54a42ed87d60bb44d540dd8ac60fac5de85d30ac6109c06e820f0ac600a41f5872b09421bb41c78a9481bb174c26f8563074600a42b683eb0d7e)))) (q (q (ReplayFast.packedGroup 6 0x30521e5c7210e46187c34a866d15310e6e2ba89da872b0fe4345861b0e490d8e786847719ed0d4e2638f9e83c72a3c1e581e285e7008413183e4852b0c644ad890084c700844ee83530aba008c01082d1052a0bcc13188410b460e4c7e4864510ce07241f784110ba62c342bd883f14521bd40c686b10d720ad463a83d115e61a544d582ab05aa2da45c581c514cd0d4e0118021169d098e42085a310ce098c5a78af30eb21dec40084b716950bce6f0829580460b440ff802113ba2d3c1a98f730aba28ac0c585ab056a2bcc7ea85cd14560bcc203829486a7008c0108b4f03fe28ac2ae89dd0b560c4c2168af28627062c15a42f394262ac42d48b0885a3008432442b58b861d6213fc5850e91098e1fa87db1f920e741c986750dde091c11082630c4223520ccc1990eed09de1ea8424847b3c9c0d1c3d70802104a010c73502be00840f9823c8043068c11e802102be169c01189cd165e2a342e6855d017a177c1f187770efa1de440387a7102a176426e8979021203a41c98f7309420914371880d1576061489b8b290a3e19e4844869522ba20fc310903914ad068e11e802102be008c4e68b2f0b9a157434f85c1165209dc4bc84dd034509de597869f0b822ca427780e90726191420e89cd07f207244608ae3176626f41f683cb02120b8438f824505aa06ac127cfd306cd08f65e7802182be07ec0104199900e44da010c02302be08f40ff819901ca219c2e9856d0af6008449d84dd1f2a35da010c5d30af615b413b85cd0042137412783e3062500862e685a7131625741bd80bd00421ddc5cf843084ef169c4c784df16b106660ff84bd0aba17341c986e310ce03a41f7840f0b4e174c0cc893b13c613742ec8813102a201c3ff8449096e06140c689c3048a0d544d580fd0e5106660ff84bd0aba173443383ef081e169c2e9827709ba176405c84df1e5a205440c881715ee1de43b28771135606643af8e5907b909de43385d30af607fc25e80e9072619141f7840f0392262c27788c112da2ecc4d588ad137a2e2c4a982f30af231d416881c4847b057c0fd815f004608f413b85cd0aba169c31286150bbe1de440a85d909ba07fc54a427783fe076a11ec15f03fe09dc2e9802302be07fc4aa855d0b9a169c2ec88170ee220543bc85d30046057c0ff89550aba0fac07483930c8a103c0e4839b152a26ac4de8c4107960aac25583270af20b84294823d073a0e541b188a104fd057e0af82b510f228840af82b510f244e4319861f0b92071c01183530d2a19bc3368b2f0aba062c39687270b420ff437184ed09c90d4e0af82b510f2174c10a815f056a21e40118b2f0316157489c86330c3e174c06885031f620b840d4836d1c790ad60af8bcf148e0ad426e820515290ad601185fd0b2909de26e8a9482bf174c30482110046057c13b83ef082226845008a3306a63f4415a83e30eee1df440387a71ee6219c3958a07145a1b8c224818d095a285c8ae86bf13f509de011815f04ee062c2ae85cf0c9a19847ea842d0c1e1e143bc85730bbe210c54f43138b4e176440a87790c462b1c2ef8fd5153d09de011815f0b9e0fbc4f38aa30ada177c05e83e30eee1df479287a90f4e3f3c58a8f731f921afc4338ad30d3a29bc5ac8409055227ac1898f3304ee0b120afc15f146615742e98eab07de10444d08f731082219c2cc857b145a13bc4608a0d17660e741d18251171629940e289fa856b26842ae85cd0b4e17647968813102a28343bc8fd50569057e2e98eab0b16062c2ae85cf07de104432686611faa2ecc1ce83a30af62e2c0d4860f17da393c3c382510ee2389471a815f05060594535464d88223dcc433872b137619344f146618cc21ddc3bd8f250ee2119c0af840902c619967b98aac8cc3062c2ae84110b4e1d647b988670e562ab457b864d8dc610245e345ef92de1b622c5ceab0ada279c2e784110ba63dcc433872b15a615ec5ac840902ca07b40c48b15073a17bc4d2817f0ef220542c546098c12425a311c5a70bb220543bc8f2d0bbe2a1230ac73113d917f60c5855d0b4e17f44ce460f9f9e119c2048c028c13008c4a88411148e18243c2839b085a0c9c372860f0be1182623385fd881217c67b983888b87058c4bd45b181ee05f22d4c4090cc1165e0c6818b1421165610280108863070421840d989fa007400b8c4301b116463648c108b17169c70784ad0bb10ed618e8992856b26841da8a2c815726f405582b51062091206bc00d0016035c06c452987d608f41ce827089b30fac11e839d1f350e6e3bc873116020ac44f6423d846a0fc43ed82ad082e0cbc0e48995047e08f4123852910160e6c12243b5838213bc56383b503a912de3638c10853f19144de4175865e0e7c11a836117f61d420b7c1750b8620d40f88115021e0a7c0b79122895706341ee43b5876a12aa133cf7711162eac1338ae882bf15740af43e58e6a2c921eec07f03750dbe39a89cc861f1cd454642af8b8245e4493424f8b4e162a124c3dd065a059c3e341ef87462f020d1c0b914c10686500867b147104ee2e491390be60bea09bc7351441008e7b9802281ff044c32686790d1600ac414884d043e040c6f740bb8d860f92023c405049e27aa011c0231592068401185a7026e210443385c9008e00a42b680ff017626ec1878acc817713744b240478046) (ReplayFast.packedGroup 6 0x174c074839313561aa462986f5119a323c277816517c22c6c3b6880701550b261d1836484f307ec17985270c2909a62868c98815706343728532811b066c0fd83e9039203a41c986a304d20e741d180ab004602342938a950c4a323c629856500fe182c30a426997ae066a055c645083a072405541ab862e06aa080c1011615098620f854084a30c544da424f87ea1d82110c1f305e5075e01e903683570aa41bf410d8386062439e81e905d20b9c7a6410b8b6a239a083c5c7064103fe201842e81af035c237847506c5035e62f8cf481a306c47034025811e02240134019804a156401283f9003203440e480d70556224c0838419109a23a41848113019a087c037810c81af03440ff80d68037214400d8dd1036a328206bc0d704c203fc1d580191faa00945d980d117a615ec2098eca81ff00640128bb301a207241fc832f082a265442a40d7803200940688fd5176608d40fc83f90442107434f80e90f920b845e9871904b606ac199824e81a3006401283f901a2035c15588f5081a03fa06bc01903ae034401280d71faa2ecc1fc8eab082209a40858b69171609442bd8279082607144fc8a69108629b213cc57b14a6104c0e240d787f208d41d1842b17d224341e386cd1e8a2ba40a18b7922590346012801901ae0aac10880d10b9218cc7a2887481af084406b81d70756098401281d70c66006489c85c914861a147ea8bb304f21fb471883c70ff606a2132c3d91e6508865d9823507f21c8c38f8379098a166436689950e5a1cac0b6c6450169035e012801903ae084411a80d10a06035c89c863302da1fb4342836d04422ebc0438265225909e60c2802503ae0b2422541d7803210b40eb426196622b5418c8a7083af0e5c108410b8b3209848c04109801605ea00cc325003244cc01240198032042455c8b230216009458189cb0b662b844e5816307be0cb420283f903ae246c3bb877b164e1ef43dc85c11816152c59686bd09e21c94342868b0db6084448181850a2a155415a410b804a07e450f80d10a060564581840507f224c4596913915be1a142fc88d31f060b22084cafd00320e9c012810b05ea28d434f85c1004a05fc4f08211083a1a7c1c984bb021209e43e444bb8af6104c6fc42f58afe042e0fc8a35004a03442818159021644e43198685035e2b7c4428b60821744e4012801903f2034428188d31f06231c2e483a707f21a2c31991690dbe038431985c9004a07e40e382c9089615ec0858fd90e4e390471e84c70a450b2634586db059216042a8854f08aa25aa164c44d0aa6166c27b825b1735042e225857b05ea38f200cc2c915722b8459184170976287c0fc80190f92272c59681850b66042a25dcae108120e5c4e5816312621bc45964397804a0fe41cb42c98ae600941fc8a4f082e1bc41ba8afd146a158439585c10b9227843e482c902fe12ea2b9c02507f2293c1ba8afd110a17042e489e08ab3035434785c520c9147e0b285af170512ee2bd8df88943031425f427f82c606e413f82b4804b2a940128b31040a27a41f184a11faa2d6c0ff8a351db206240c58bf2894300941928b308893126c25d427f84fe1db215dcfcf1252332c3c286fb057510c637f8e748827158417a43978b920dd215dc7b70a95065e0c5810b8ac20ad2012c197004a042c5a842b383820ffc1eb832d02c60e4c3718f2f110e1efc3e085870ef21edc3b38c1703a50676159891d0d061a2436584c30f1d065e0cb8b17154a2b542b9840107ae00945a882bb146a07e44f481a30fa61de40ce87c308250aee154840107ae068c3e88f2508921f6407584a116c1065e15d8a35004a2d442e2819685772a9456a84010a3e068a0cec1c10575065e20a810903ee06740cb84308577058c19682ba82b70fd4353872302b60e5a159c2b3123a247c36886ab0f1d097e3bc8c5b03a6161c12f42c78b8a126c25089390587041421842bb8f6e1de40eb81d3068a0d242c382c305760b1a250c5c509361b8449c8457086303147be43cd90fe17147c084a10d521a9c12d81af079a2332085c10b1f15091e3418689048d0dd639087230c3e0b82190c0d31ef90c062ad8cde84ef1f442c68300847b3d0c13b4025847a2c5c1ff8aa507ae009451a81f913d2177c2eb87770ae61ef456a8393020e1b8c12281851e5e2bf47ea8ed916b508f601286f1154a28d45b083d703f215844f485b30bbe1de43e981a315aa041c1228185056a337c2094025847a009457e83f5094e2c5c0c48aa507ae3dcc7ea8ad516b615cc1ba856919be03ac4f485c9079508f60f3841706420b8439585e90bd60d344f44025883e079c6d98559067a129c11e841b13d2071c1fd91390c6610c42f9861f0d964554012888884c31a9c395423d867a2a9456a823d03860d5452c82608ab3100c2ac85b318d6293a2b9c315154915662ac913913d1156617089e90c3e18ca28fc7d11e4a119c52744df907e17fa25bc105004d098656a8aa515fa098458b44aba20a2402224cf25114d10c689c90690c650abe27882ae855b0ab489a441396b63f5457e43219ee62a9419088c915a9103e27785591181088e277822286a30fd4302433b90d6134a133c24703590986200832d1352068a00fcdb50cce187c1f785bb041610341558897015e252400f820906a22ba4261888b04ce098419d800f1752)) (q (ReplayFast.packedGroup 6 0x845ad42f780422c5a179c02113010b361f1836a858b008457e820915c60b141fd88d711322ab456e82cd05a30624201831d01e20be2166c20712d90b160108afd04122b8c3998b00856319bc439421794ba085a156ce0508c637fa154c73313d909e6052813d138109a637689ee81570ebc05542638ba2062c2ad81ec84a716cc05c8132849f18643cc422d80ce116a115c4c91f6908861108a0b0d82283a110c6c3145d035e06b847908e60d8a10ac021122d07ee66a8ec9025a356a0d7c1271b5106ae3d881a282e730fc09481311921057e1fb8baf045a0b620adc3b512cd052e53a873314ad04e60108172826f00844c84107863a100441987de80b7008402d41018d6613f2077c6bd06d9023615680ef011a0c3c7c040ef855a02341e6402985560fac7ac88ab066d0086010802902b60dd2010c15b0202008401480ef141900867b98107020200a40108269026e2b6c25e8af309ba169c2ae8782826f041c01482691e621e143bc8101026e0b3443c89c2826f00a45424107805200844b641018052093a076cc4d1a6500a601485d30a8203b40f98021042d03b62e9802900420852014c02901da03be293822081db3dcc01481fb0c2a008454a80e90d3a0e24080832701da18940d784bc81db101419683df03820b3405b82a9062e1ddc3be8c010f521e9c2c7870f0e220b9c17b82c501d603b4077821b04a6091411581850295040601481fb0c2a008454a839301d2191437886e903b60b440808e630ad619e40d586248203040430a4029805221e40108de08197103c4c54029882200845238029097a0b4406585d51ee61cac1c486e308123ca439b8615137e323a065c021152a12f42ae82d10b9e3cb430a88a502b2332c193833f18a604e41c480cb112d00a652386250be2008454a8f3101e210243c487ab170a0b9a011c3d504810086014815b0042008c12740218052041c13c80290042041c0ff83ef0d7e081409b815f0bde0e5a083c0290822081420c8615064e0ac439587770dc61ef44388630804300840148023840a0bca010c0210052314c083841908220c9c395832d0dda1b9c01182050c2a16ac5e68f21044e1894343890c80430cf401083a904c61bc45374263883200a4378820502be098c158816315b617143bd836f0d8a1ee44e944198de2041a1cbc02116290dbe0108aa282bf00844f34137804228ca083c73100422d8a014c735020e00840148374820f008459786f1020e057c09b85cf0ada0dbc37588d082bf174c2a0815f00422cbc1c984490d121a0c36d4107820e057a014cf73005100867b9802086eb1cd45714101881e323a010c37502020bcc080802106ea18541c4824f0b563ca431842f38a4e0bca0d7c3270c2a16ac0d741018e6a04020d7c55d072d04060108bcf06ea2b8c4e68abb0aba0bcc2d58f29072e288458281c90b8a0dd44e6839301d204043778247081e1c7459481af094213d4339441391ee2c6a1f2cbc1078211121dbce1d1c3609f47134397831a0ad21bac2051ee600841cb863307f6172429085d303e60dd409b815f03520e9c2ae818b0c023ec471e4397840a2f3a1bfd1550d4a1fea1bcc0c3096d066e139819a844716b4111436d8b5e2f12177c5ad0b210ab62df82ee820b04148a74021867a0082014c33d0051030e06182ac86cb0f641db4225844a1c9a199c79f00e90c8633d8b3486233c5425a8d78861f0f0c466825b0d12112217acef5057e3b22128c25113750bbe0e584f521bd0bb61978556858f0bbc40789fe858713d45d8410382062482142ccb1050e38fa109ca450b96312a065c2ab019507be32b86590169056e19e8f730041034e1f481ee811b16fc161402181a610b40148269011a034c0ad841105a21484010840908ce1e1c7ae818b0aba173410985bf050a126c7e486a90d461cac371883f0a6a17fc22088f112fd0a1620882d10ba61ce424d8fc90d521a8c26f872a842710442048c8f22ae1cda0adc0d30a4e21e41794021948e149c0108a2a81a72f3c0698adb02bd034e04680d3212e0b442e981070429034e04685d304220fd4014808d038e172409b863322721b4c36680d3082e0a144b186710a061e3c1ae815a81a714847ea863306220fd40d480d302bf00841f240d38c02034c1af85210ba615ec2b6818b02be34dc71282bd061d057e2e9856d0af638d2014c08d042600a4253841f02bd00a6109802912a2149c5a7402984260b1c01482690812008c10285270de223cc64785650e62185458d81650b9e06240f64029842600a413442e7862e40ea014c0230a4e00a420485cf152a18947e4896101e20aa418b87ac858f084c0468a4704f3149c011421384d2023455582130046174c16385408427174c10981370e6a174c2a091390b9200a41878979087a0f943418adf05f509a60468279083e09a40af8ac88307060c74442798e6a2aea134c5270711090e5ee829c811b090c046873505e62b8c293824f8e622c02121c735011a07ec0f98ae4833717841218afe83332ffc170408d811a07e40ff85d305e6093c2a040ab83322b1a046c19b03f602341798527152902360cd81fb011a0724179873104f202ac29484d902b209a435e85ab0a4e12f41738f3d191d0b9e25e855d0ba620143ba8be105da314a055c27903f60bcc29384bd0aba173401483e90392) (q (ReplayFast.packedGroup 6 0x15c42788927055e16841068925056107de5a78295145610740e483170ac2073c0cc80cb0e6603a41c98b550dc616ec34f83511536039401080b70646058c207827f169606140fb84cb1ac203dc6914295839e13a40ccc31706f615541e28199169615c45a7829514560acc76843c593ba081c18b437b862e06648768b4a83330a545158199062e1bc41038b0d13ba0c7e1ec889a83332d3c08e819902660a54515888505671ccc2248b54852b080418b4261883a0d420fccf73159106e63998b5482c304740cc413383f204740cc82490806079c29083d9110a05942b0818b18aa03fc0b187330f0e00845af87710f821d141a884e10376105c20d86bd00ee2c4456686e5052a0c540b0870b14d604cc12681b8849307e41248201145a26842b0827715ce0594202840f0ef6105c010880106a2088c51c4249823a073c0ccc0cb033207e600c82608333066406581f906aa092410389a084932e9c4218021040e0aa47ea89e283f306640658207134222142b0841705520d440fc82178042059c4f141f98b6e105c0c5840311b21814495872b12e20f4c1e089b50dc603fc2728251063e13b44d685a1099611120ccc0cb0402064e0fc830e82eb0fc40ba413780320ed2065c1991326064c4a1813703e624ec20e83510042085c05e80ca842f02f44c581370332264c2dd81931286263c10181fd12f224ec573877b0f72107434f83510de22574010824912e906e6328885e817b04dc0cc89931c6e04dc0cc89930b76064c4a181c90ae2263c10181b9030a06344ba841503fa07dc49d81c11faa0084396869f02c613344ae8013130e039426585b306f602f410b80f70f022e3469384ed1a5214ac2548592837304dc0c989430332264c2b8898f0aaa06e44ba841503fa24ec39583510dc6008413fc27f0b060ad20dcc1370326250c0dc81370326250c0cc8993040625e42dd869f1faa25741598020837307f449d419989b2064c26b89428327064c4c984d90372263c0c585d1033204dc1048af512761b8c0f2c56104fd06e609b81b912f2137c37889750312101c0dc89790326264c0cc85b5110e1b8c57a41b9897a064e0f281e7041a0fec0cc81e512f2100c1ea81370326262c0b3856911ae2264261896512ea07b4011832d0b1a04320c9c3fb0326263c09b81e512f2066446b86331132249c4b286cb12ea008c0dc875a832707944bc8199026e31543c387c1032622644ba41e5823604da0dccadf15d106660cc8021026e12dc49d85bd04120fcc4bc84c30e66264c1a888d722721b543668899078a25944c589750ad2210c25d898f0f0e3c943b887d1037206ec0d1815900ee25740f282d715d20d846288d3d0755130e09b818912ea226425e44b7833204dc01084dd12ea13ac4bc811b1f922bd425b89930d6225941f384c311361b5c4c544eb839e13a60f390fc89bb13740104199804213a40cc897889d304dc01084bd09c316ec35d44df841224ea26ec137082e0d444c9819909b31ccc4bc419989ae250c09b82091276046c4c983e91ee6259420484b712ea1bc4197839d131e17440c58c6d02b2066225bc4d712862bd4371841107d2062425b87870f82240479c895289af080c09b44bb896e25e43ec898f080e04dc0c481e901d612ec25ec733132512ee2de863315be0fb411287270a86135a25bc7d9131e04dc08d8209132624ec1f381891db2262c1b988a90b6e13c42b886d7130614642b7815915690bc610f823284ef0f6476c40238312008c13b82f085db0e7c17644a196722a82240c5e91209112e2dc8e288893058c7ea802083430684515443d936a439c4ee41039a96199c09b407b8396040c03d82b8880b062c0c68a1680f7002c03d436b97ea1c0c5f7407b800a01ec0c7c3cf078600ac33c818e85d700642a042e7803207fc2a042c59e2e12bc6c142538cba3fa45be419d88e61012099ca01153e210c551402186d60084506813301df0084506836b04a62c041628af303fa270c0778ae700262bda077c021141a0e4c1298b01058a2bcc56d8a8506d607f44e1820112da16ec3bd877910021f4c4a681a315ba2ab43788247033a2bec38e80ef15ed0b160108a0d06d607f44e1820112da094c58089b10ef21f4c20e892b150a068c332425386d6008450687330267080c5714021826600841628f5e82670b144e1802115c6100c0f3836b026615541298afb0ba2062c23387850f0e1de43b88f5d15ce2bdc2bb8aed0e6606ec58082e715ba06a41d386e51c7611ac29a42e786d6076454285df011a2bca129c36b058a270c0108ae307b222541298af68267008457182c5138604cc57b8ae70eee3c9462a8afb07b2094e378889b15b904ce1b585b70bba0daa010c36b0042082c4b64021858a270c1b5811b1f922c0434e82eb0b6a3dcc55680f105ce2a140108a4d063601fc129813315e602c47c842e781e210248b3893d05cd00861b58f73155a03c420482c502362c0417589c307d61afc56e81891db207a457b878711521dc454b8aec8033008400c442f8042218220cc021090101660108058880b0084308432580420c921e6c02114950ed60108b64875300842754397804213a21c4c02116c10dd60108a3486df0084598436b80422bf21b1c02115490cfe0108a70866f0084270432780422b5218bc02116a10c3e01089e885f3) (ReplayFast.packedGroup 6 0x2b1410580bf1309065e011820b032e25f41468a230eee3c9405f8f73157d065e12589d5054e16d41f3802304160a340cb877b10021ddc79281650ad21b04111850703b616243788b071f9e3ccc504893f00fe388c4f942a78046082c14681970ef61dc43bb8f25049627545778a27168226140b2856917c2298c06980bf15890a361018022851308d45f44197832e008c3bd87710512046c1024289832e008c12589d50b6a2d0c2b0831304062892102c023049627545a285611db6062c10242698416008a0cbc6f1032d08161018a26832f09a4583832d049627541ef833d0ef61ee4011891b051208140cb8b40851309a458380230ef61ee43b8824b13aa16dc0b1854b11de1af46da88bb168909a612589d507622c1a12fcba917a1045e24d86af0d023a4426981170a49092e077805b163903be104802281c744e4319861f1166105c2dd86950be627d411287270a7228a202dcf7315861ccc011828900b6260c5a388b3082e107458382d11449016e15389d500b60a247b9841f15b60a34200824b13062a4407187d30a5d038e02d8adb15221de412f852d01de3f5459f405b80b6038c4ea82690045016e157805b020d0abe14480ca81c70a24065810707b226c43bc87d3051a100407142ad9c6e008a146cf73158507fe1ec81fe85130a341568289004638dc103857d0de2107c1ed428d80460a3414488950402081c4ea83d9084a1f447928b4308ce2892156c28900460ab4100820713ae22543998a2701fe2d12156c2ad0e662d02156c023040e2754471828d88020a32144c289054f1ccc5a3428d9ee6008c201820114090a267b9802315860c5471b8a910402081c2aa81d915b628944ea8b07020e06242d98277056a2cfc7ea8aec84d307f45124215842a1bdc3818e14842b384c37e8e1883d32c7c1058984817f03c420487df03d2076c0c480be84232364287863304190816104885a83ff063418041979eb636d20c9c2af08f211cc7024183889234aa089c18b03122942037c2ad08e2117c700405b8e66016c5a3811313aa22cc20d841700de2b0a089cf7313621de43e983d90806107c08e824b0849038e18e8424817f1bc4583406f85a22c1a034c183070e01bc03482691cfe02fa034c06f103601a40aa81a4817f060c6cc8b491b32060c0ff8387017e01bc13490a501c6070c08981f10512064c19e8185085e065c17f80e8832f07f43bf85dd112a16e40cb80e5023d07fe61885490d01070e10082e6832f0bcc4be89771c6e07f413b82a88227060c07181f1039202fc1c3806f04d24294144841b022643bc17f84368227106c6ea81130c3e2c6458741138db60e4a071c0bf070e01bc0c1841b032641247c181a502aa038c838872c81c7106c08981cb003a038c1088a5f05fe1cb2071c0e3028a081c1a780e681c708343ee834f01c5064e1c38411074620dc134904e817f060c0c98387082220dc037842922aa1cac83882ff0d4a0a3438a86db07a2412405f4193870e0e9a0c1c38703523dcc40d4139865e102c0c14137896e0082086ce6f0e2639ca023cbd50a95008e0118047067a0c92085c407038601e415389b28047130c1b7802302160dd2011c04707aa065c17b83ff065a008c18e810d01961c3409b410b86de042c18e82ea82170dbc10a819705ee0ffc02381370216064a023c02109ae388c7b9833f0272032c0ff8375076a065c17b8327008e0e241b887870f821b944804047864e065c17b8139019607fc1ba8407026e081418783e7076a006476c84111f92011c17c872b06c61b8c37389010f7e1f143bc878b171e0ddc0f48159016203ac12d87e3047e078a023c4111f921cac34e86e30956011a1dac19705ee06241da44d7804204e4175c2eb0195130e7b9832684bf07041ea825e832f016c0658019032d0ed60ff837484bf02dc12f41978a8210b401083b5032e130c1874197867a16d402d86f1019607fc0cb44c3840a085225ec29b0cc512ee1529131053912de36186c716bd065e1ba8021032e0e22254c5bb003111460b3855b17c1112622481b7036631f2224cd1d036a31ea20ac6351a890fc66b08d23036634d210bc02102c6085a1b0c3a306c10f6e58389d5163a2cfc1ff88e287a73bac2328ce4878b15c444e828d22210ec63bd87b90d86152a1cac11d103e047a16ec68910ed078e1f882dd03c60b621bdc9ed0e6627321b3c18b11b6119a18dc367065e0eaa18bc5bb07290ace46f9058833f22bc0cf42b188ae11442be42af994e11c465442959dea12bc6b742619f6a2b2a0fcc13316b1067e0cf847308be33ba0fbc733147106e64e6816113cd06664f186c113d9041e0838b25062e080c18b8107164a08244ee8af50dc6046c5aa8a2b033200841a387770f7a21c458686f1169e17440c581e483330c5c0838b250332082c065419983f228ac0dc80f1020e2c9457a86e31f921a740cc8511161906e60838b2507d2104418d842b0746299a0ccc107085a2c92083c3170332032c0fb89dd04c22d3c0dc8ac9080207f45158c55020e1e1c1d883d707b61f046058a9b16aa076458641b983ee277418b841b116606e2130c2610de22c32130c1f713ba066406583170e662d541fd88d703e62b241688a2a83ef1ccc5aa81f707b2073c0cc841f062e1bc4586827f1696226c48d8a2b04c2008213fc8d90b76))))) (q (q (q (ReplayFast.packedGroup 6 0xa2195c47300510c9e2388028864b10d4014407d80fa00a2189c55f00510c3e236802885ff11ac01442fb88d200a217cc46500510bde231802885e7118401442eb88be00a2173c47f00510b663298028840b11a41024139873a04e2081c6790205004e08d801285130e8c14442d787d20d820cec0310339075e09e81d685ab015c20a42d184460bea15dc3ed055f1384011429d86a2008a11ec3d504790a16191836484e3381c25a8d2884a70a6c72f4109802e0422125c7410236076a04cc639013108de2378028844b159c01441fb82c6101c0c481fb0b060aea0fdc047056a1bec44341f98e46239438e41d38e8245340ed41af85560fac20683d081030204014419f90ca0e9a0b9c173187e06bc66a4129825232320cac1fb03a6309a0c0cc2b185d05762ed822a8203190406cc22b08b501be6508ca70252322a035c1010c6644e410385bb118a05742ba848b00de195c035869520d217ec33780d90b4101ae1fd88d7040e032c2dd91390d0a0bec0fe8209040e01ac2dd863322722ba47ec8685069a0bec0fe83fb0412081c0c081dd032a07641d381a91d3205cc0d7419589961c9a035c63322720fec03582d7030331cc0c0811e80d706544a58cd519ca04bc0b9806b1901065614e8899074d0576080857d02ba18f462841018c6644e428786cb10ae18fc31e872681af003c00b809a819b06e408380210b662f0c5c8404b981a012c0d981b71969030e3278643017d012e7018dd3036a329a012c0d7092e00a200cc01907f20094066804b046e0b42025c3f9004a0064066804b00820b42025c3f909521c8400c85dd004a03340058005001e051402581010186067c01441019eda08ac28481008187012c01284a907f21c8c34580190bba155439082010416081c454857511be01bc0dc82d51c6207e41428a5680df3fa474f87268097006410581d90755009600c84a90bba012c0ca814500de030c01280190402081c25483f90aea121c2bb87230e424034342822515d20bec35a817f055d01be0258195028a12a41fc806f04661c841388a792002094a037c0190952177425483f90e461a1403785f9044b1aa40258195028a13543d087268327041c0dc80210b660ad2037c4a907f2006402581950e461a2c01481451156030c103857d22c208940bf819302fe01ba112c4a90afa0fe412587228327019c2638193004d01be10b806e832b05041bc804b115612a41fc8195017e3db427c84fb09ea08942278ae90e450896014857d01ad06560ca863f05b21c9a0cac04b04660b641bc84a907f2065427d822485b305041bc804b115612a41fc84cd099602fc2d082330c7a13ec0ca42d580320b540c4818b03b22c5216ac0191466076420242d185b20f1c49542cd9442062c59742c18c7e1c9a0fcc42319be07e2153c1f91651089e5108b2f075e24c210fc2990cc507be2588b86809712a41fc804b0e45055e31e889080970a9c0ab821f02860064061868b06f212a42ee83f90e4207bc02586d50d9a0ac412d84d483df089c22b8271017d012e00c802107f212a439086bd0bba15540258559020e1a2c342820b040e047415b81b90b66058c1ef87590ef61dc43dc81ef056245a405f8f550cba09cc0de847d069507be45485f9005211647aa4157854e055a0c9c35709aa3ee419c41578cf200ac16982d70d161a1400c820709520fe43908201028604fc0f7802902ae225413880bf0326115417d821684e3302453c4157802e055c4258a7904a718f426a41578052005c00c820b040e02fc0c990af0c56296c1508157066a0cc41d2825282af0a8400c820707f2055c4a481a9070609c4129caff0042058c4d641ef803212a42ee855504020fe43908559020e1a141058207073606e42d981ef017e113c57482fb0d661ad40108157030a0ad20f7c68b0d0a00642428253201a07bc35a82af82ae07640d442a78d0a006410384a907f20a9c0a1813f055e22a40bf82fb089e2df431e80be855f177439085130af90a9e00c8207112a05fc254824b8d161a141fc872107da2ed2113c0250735088e2dd8022842311342464205866e10643fc800113b1080e27a851c83d335340f48d43057e35d20f4c2bd05823a120efc75902c62f0a0e9c131025635a20cfd16307a5065e0ef8bba8107020c01440bd892a02f2085c295095a35a205fc491033e00a205ecc310051016e219802980b600a458e401389363a1c0468013042100a601182030046046c05f8a25017a008c12589d5032e0f7c1a38759154e058c2c385b31682074c59d80b103d20b3454983eb04462b1420682ab1eb2030416c822705aa0cac1a287b50f76042c3b98b07040a00a47c983c4844702f412589d5032e0d1c3ac85b316762a9c5a08163144a008c204893111ba2d120f4c0bd049627540cb83470046016c0f4419795da02fe13480230236065c512824b13aa02f405f83770162008c2ce897d17323e4459b40bf817a008c12589d5130a2d0456381650f8607541d7875f152602c459d8af51f921b8c3228737168a1b9c05f4197885a092c4ea80bd032e05645c78b0700463f541058223130a1e1c3af8771167623744778b44832f008c0cb8c6f0dae0dca0cbcaf50b6e41fc36790c6817f1a1c81f40bd8046046c1468a250eee3c940cb80231ee62b0c10580bf0179088e0118a271ee6) (ReplayFast.packedGroup 6 0x2d5c3bf886302f22eba105c20b19d633346a78cfa84170be41ad88a31d65080666c82f91da507061c8834305f2329a0bdcf0305f233e2066c2f91ee2333202fcdbd1da60954759401799060be46b8400b8046196430d829b00b6002c30c898908020c7c44782690402047419284a705221874139807500ba43b42aa820706f607042d98017073e00840c984d102c60d043ac82cd019a1d1c17c8ed31d663c0c624822f08420b941dd40178bd217b437a86f700bd002e011865900b6129c30c861b13120ffc30e831f00ea008c30c861b13120a4414d865904e6223c435884b040e051400b800b041631641bd82b7098a0644395878d107e3cac1b4839f004205ec0b18de91bda09546c5440180460ffe5af820b07fd0fb61ff8b5e86ef07d467a8eb9057e08bc44082e91e2213346e0431f8046186430d89890cb2112c1f68377020e0cd40658207038627b42d98269166a3dcc56c88e1063e2aa43c28b3304650dde32c86190046112c08383350196082c32c86190046186c2258107066a032c0e18207066a032c0118237065612bc02d83ff111e06e41bb877b0ee21ccc16681ba87ff1ccc59443ed8046112c2568106863f28e41b88b63111e1bc418f43dd85d60cac678431f966a28e45af8b1b063e27b21bac2eb06e90f6e26680be87af1ccc5b1431b86360eb21cccca905f632921c8cdff06863c1a1c5c38b06560c9c674438b99ca0cfc7794361865639221adc2f906563c121a8c08303750d1e35e82ae80bb017478382f919f90cde193833f19f90c8678a82ef8656341214ac327067e33e20fcc5f50bd217cc0fc41ef807601d202ec32b00b904ce0998a6e82170a540f7810a85ab2a341908106853f0a7c39542d387b20f5c4da42c182ca059c4cc425393ca058c123caf902ca2712115cf0f1e0631847254205804a365c0e241f580b23b741958cda83c30c4c04081ba836f3bcc17b8eea821f16e40d682471c51003e2dc81c90936168407483930a72133432286b7040216e40fe810f022a3df40db8577228238a4007868701bd06de20e85e30f9e272405f41b58a7220fa0cec4cd0eba09120a9d0af017d04a62ba8e868247114458982ee821b08ac43540fb825232d207cc0e505562022042c3391b85018e6bc83391aed017e78482f919fd017667982eb19f9016611b834519b1000e10c863505aa19a43cd908b0bce2632000c0011cd60cbc0008e6b0862016400180010926000c65e80011cd639940da8e1d036e376402e8e7306ba21a202ec0010e0a39aa02cc0011cd6000c65e81b51c3a06dc6ec814d1cca016473a854907162ff202cc0010dfe39aa001c05d0002000c2448c1c8007399c00186370c7639d4729908d1cc9000e733800300ea34fc257803700ba000473580590fce3d942b483608007000402e803d0286000c70e805f1b3d000e0008e6b010a06cc6ec909101f2123c031800281f3050c0ee8bb8810b000402e805f916a399202cc059068e017603a8001046e39aa02cc0010ac239aa029c82106dd014631f86b112e21bd2026c8fd0a9900c60ee825e8003000465e8e65021a01d407d8e6d00a2364c093804d00b2399c306803100a601cc1b187fd0ea6373c139853b0dfa39d2029ccbd021a03ec7368e5316ce18bc04286a106dd01460008cbd00ea03ec73680511cce017407c8d3e80a303ec736800100a22d9c13980fd1cca21bc7748cbd021a01d4029835107b61fa202ec00101f601445b38cbd1cca0434011857500ea39b43d78e1d006207842538fdd21d20cda028c001197a399408680230aea01d407d8e6d00a2394c0a98d3f00ba399c3d7805f1c3a00c40f084a70245054e0008cbd00ea03ec73680f9825a053a028c07501f639b4317805114fe34fa028c001197a014407d8e6d0c5e0434011857500ea1834018836f0246208441384a71e56416c0f080f9010a3874171811d1039017600080fb088202fa000c10d004615d403a80fb1cda121c0018e6700c21834316805d14fe0dbc69f8823104200f424780a51eca3f94000405d81f639b408684871cce008c2ba800300ea09cc247805d1a7d017e31484cd1ce1017625782048003009c1a887e51a7e09cc5fc800100ba017c1ad8fdd1c3a394c73784a702a609e481183f705a60e441e881f50351043607d8e6d064e01d207dc0fb197a122c1298e6705d601d207dc07504a6399c08680fb0c76394c1488e6481f7094c73382ff004615d408682730062014c1cc8d9306a21fa43f787cd21161d4c042811d025a34fc19b84a703c2387440e82e301f61d0c729410d8046176c16086190c362314737810d033a01fc53a42c19fd20b0432e43db8f9a01fc1b1425d9e5609721e9c1dd150107860f083da84a701d424283d307ba186c1298e6487bb39cc3d086f71ce90f6e0d88dd887a70cac65e43c78cc60b640418ce8878b12bc60743b58d822e4a194c8df189a0ca21d8c4e7128a3da21d4cbdb1f210e962b083dc872f15d422689728713027419a8c8282db1ac40b6438785b229ba14fc29f0e590de616c89fa86eb3b5c75b82751d0507160e28237041d021622e808486df117432a436588ba0ea21b1c45d072d0d8622e843886af117421d435188ba111a1a3c45d08850cde22e83368053120c014434588ee00a219fc47900510ce623a8028866b136c014432f8ade)) (q (ReplayFast.packedGroup 6 0xbcc775439b846e0bcc769439780be3b9a1c8ceed05d63bc21bfced505d63b721bbc3771dfe0bdc786437785d60c9c785410180ea0bac74040238202008a1adcf670045017602e8022809b013401143538762008a1a7c3b300450d16603802286870e5c01143418752008a094c1290045043e0878022801f003c01140138026008a0aec15d00450cd6225802280d701ac011432589ce008a071c0e300450c7e8958022863b25cc011424b8496008a18bc8fd00450c4e1a7802284ff09fc011430b91fe008a181c91300450be6459802285eb0e6c01142e59256008a00fc01f00450b6e46c8022857f226401142b791ae008a14ec89500450a6e4548022852322f4011425fa1da008a12acdb5004508f623d8022845f3a1c01141d983b2008a08dc11b004508ae7b48022845315c4011420b8aee008a104c5750045081e2db802283fb07f401142038bb6008a100c5bd004507d62dc802283df17cc00c896883bb25c4336826683a7050c01241d18c82057a0e0c4fb04b504f601185b91efa04f437041a7834e33fc1938d08834f0cfc1958f168323008c6c6803d1f21061e103802282f717740114179831a062c2cb8733143105be72182f71c9105ae3cb830a82c33e44011415f8cc6000c32d415b8316158471a412588360dfa086c6d702d9040e0818125024e37b2081cd8b0262361a080c3f922561c8c57486b116d903460ad831d15b1033600580ca818f07340e580268177198c0018f4e816723ec001866280fb107414e4079836234da02fc23706723b7a02ec5750bb901662fb83b6809301b405f4039865a08f2018c3dd02f500be51e805b147d00a600a8ba9034d002e19a81068007000c18f861d0c32186c32c860704e601d401480231312112c77a8ef7187230f417a800b0e261e440838aa9105e042c02d84b3121a3a4c33e8b5f166a008433588950846108464a834100f22d8c01887770eb20582014c31f00063b22005c2f50321001e46f8fde800701241398659063e0a6c001861d00ea00a4005802f0c3601740f7861902f6184c3ca8f9d05f237fc0038038805f00a4220800b0aaa0c7c30c86590bd2012401780d1045500be18f8291005220ec024800b0c3a07bc03a80030c36196430382730c260afc3ca8f9d000e10fc27f857d0a7a00bc2828102805f37a46e9802f1c150126014800b0c3a0c7c14d80750006186430d8cf919fa329c15f83430a0a001c42240298c3a0c7c14d81ef00ea000c14886190c3619643038273019a00a467c8cf50c2614043ca8f9d087e001e00380228053005c1a28eb91e1e184c3c68f2b11463c44266821306ed005e00b834505f23bfa00bcceb05e633d2005c023001600a402484ff0c3a0c7c03a827300060a6c0f786590c3205ec30987951f3a181c00b843e809319642c08017020d00a630c8e630c32196422585808017196485886191c52002c30e86190c360f0c1e7802b0e4a0b6c1e68007020d002e30e831f053607bc03a80030522186432c8273021a002c2698049094600a475e8da7199a04941174029888215540ac865100b200a43f881bc80b302041178dc51e32228c31a879b1b363e646bd81910086077441e400385360c7c32c805918523b7466c8201107638cc0d88ded2162002c18f829b0cb2016476e8c29040209cc30e80010c363b9466c883b1c6606c46f686070c320a4475390b1021a36b477081ef00063b8a005c4c7172e220a003c00b0cb2016c19284a705360c7c30e86190c36181c1398075002e01f402f80070f363e640c88231056e0ccc19e80b10982039453985bd10960e9c063888f02020a4441d8faf172e3ed40e88049093202ec567407d8c32186c4c44007802e002c32c829105360c7c30e86190c3609cc02f8007016601f47d588cb048901f62db859905220a6c266806d10d6057402d827303ea057c09b816b068a01f478883031d7105ae03a84a719f20f1464182bf02f212820afcec119fa228c78e40b38cb2002c00b829102be02cc063415f84e6196418f829b0522002c00b8007094e177414d831f0c3a186430d865902be047c065415f90760a6c0728015109605e4447813710c6382467e810383623932080c137019b33f41a28f12800f187403a805b064a186430d85e9039e071c2de80cb0102336467c83c519fa333464186130f261da400381dd194d001e1a1816b000e05241818cb519f60d4c62740c780da21ac7b68ac102021514114405f85360c7c30d86590746017c1198209094e0054425888f0196020409b8cfc80bf129c30e86190c3608240728333183e0204081895f10b2255a00bc61d063e01d40058659064a129c148829b0c3209cc0bd84b5002e080402f861301ca1e344878f2b1a9602046758ccd0e8608240c3405f8cb20c7c14d861902f612d400b861b00ba187400584a7062e017c2de85b7002a05e409b405f84e6196418f829b0522187403a82b703221e34795831700161864253817b096a005c260861b018e00541fb82db0412017c5ab817707a5017e100820b00ba04dc1d3888f02de0da40e98313019a33ac77f805f09962dac07b8e43036237fa063c659063e0a6c30e83170c3205ec25a80170c3601740e08ab302be031c3018203026d070632c831f0536187403a86190016129c0bd84b5002e186c02e817904be070401041799752) (q (ReplayFast.packedGroup 6 0x82c04e80cf01860a341038029014600c2079c3dd067e0d82051c0bf0146313c0798968814704040ed80bf0c560f7405180ca81e718ac627887b09363df4240888b060d028e040818b01ea028c4a2826b13f500a6079820b005e027406780bf018603bc1468229040e19e407f859b1eda0cd404e80cd0196020408f8bad19b200a407a80fa81ff033c33c80f3041600bc04e8935019a143c07f81018102032a07fc3370e0633da079c02f0b3e00ac33c89350772032a06ac8670185033e10586628187082c331820b005e02741c583ab041600bc04e81cd017e08a47b9841712e206b417086a3021a067410681c7100605dc1f9831b053e08fc27140a399ee33740978c8681433e541c4409f99ca338c17d8ce88107027c0db40718756030c0db402f814203cc05082071c52028c10582290142198c073807104d2050c0e68fd50c56035406781c30cf2450c25c802b0a1e03dc58c8b4d02d6052c0fb808307ba062c01740a3814204fc370403f814600fa07ac38703160de2061c3ab013d028e17583271dad02860e182690452082c2aa80a30142198c1668a5701060b6467b83c51c9102861348663030e070c0618ef3075a0eac7ea81f7035a43cc0508e4881870e1c1bc818b18aa064c3c38fd50ee20d440a540a38452030c05180f504d2061c0e181b9020e0f640fb8403184a1ccc5548b63226603fc18c8ad881eb09a40a540a3818609a40a5820b010609a406181c3045215545978a21059a06ec16c876d01463c9489983711575030e105866304d23f5403683ad0185028e105866304d208a42aa814b0106028c67480c3813e019c07340a3830e070c13483ad1faa1a5c0a580a305aa10f40d0840306ce2a8c61281068147198c0e1826900620f140fb8e51059a02860c583d6813f0bac1938eee813709743fb409980ce2e5c8574085849228ca031c69b026e32aa018c063006101d60d490fb0359018e0e88295064101561cc8ca6807f0f4c76f4035861e0bec653402f854229bc5978b5d15a5005e00b8035005e01540a081d107ed005e01a81d1046e00bc00b814105e636f201ac035046e00d4012802f0282021201ac025005e00d40a08dc0806b00940178141064e372a017c11d005e093401f805500c601d41778143079a026410a81c500690266031803f00ea01541bb80671b2e0eea03ac15f01d6055a031c0eb00c6055c0af8063805e00fc76e8055049a03ac786827d0286027a02fcb531f0100fe01f8055804a074400b403f846e00fc02a809905e6017c0318074813307441cd4063853201041c790591bfe06cc721405f846e015401782e905e6015c13a814300be189c3208259037e35c202fc15f00ab00fc11b8377018606cc19c80550eba392202ac23706ee019c1db8d9700ea00bc126820500be0ba402b83391e2e18e40a18259037e018a01fc237005e047401f805506ee017c033809b04e6028c3ae814d004e028419c80991e2d028e01f823700aa0ddc033809b04e600bc02f82e9023a0ce472483b70286365c0318075014600dc07a90a080ab074402a40659fa60a7439d4055897a0e42017c02f00aa08dc19c82f31d7607447594055846e015411280650202030c44683b682030ddc0d983b71bbe0ce472440c386723812032c28b00ca190c14983970cbe1be406b803d007e186c17883330a362a7a02ac0c3004900be01781011d72193c02a815f00490156327815f051601d401d82190c9e01cc315811d00aa22341478ddf1c06026c1368e47007a0b8c0a4800900c5015602a8e470a923ea202ac0751dba3c3414186170076086408e80550286375c0318fe101461e343ca873f214e3fba080c02f023a0c9c195810103d23b141458e9700763bec1458e970432193c033888d051e377c706809b04da393c01e82e3029200246bf41e983a200ba01ac617057a00d2080c025199e030e061815e805f040400b837f06ee0bac75a8e790c860a4c1cb865f0df209a401e803f0c3608cc25f889f03d200ba080c01706fe0ddc75c8e790c860a4c1cb81010cbe1be4134803d007e1e7c30d8233097e227c017c51b005e23e454543f79b7e0bac6e0439780ca43da177c327072d08561938e9681c3088c07041f98c7a057a0fbc1f7144107be5b18a391da22cd2073c29d01cd01b6103817b053a057405f820700da1324490845b0a1e07bc38e40a98032088c05f80a9028a01b40fc892101b102a611180a9030e006409f821507ea0f2a10ac0bf0afa14f41779069042e0852177c107042e0bbc702833f194d0bbe256832705dd07361d6838a82bb00640c3814518b208a405f80e788b642bc32587268153061c00c815d028a010c073801d039a02a42d8415d817e01b4490815d04460fda1fcc4f50af90fde2be850b1ed90f7665a8327196d0cde19b8d0687a70bdc76940d980da036201ac4af0069027e0318f0d1dba370404f8eb8879f3c3476e8dc10d323ae21e6c3271afd0ec6103851686ef0ec41bb437f87360dfa1e2c09d03860aca1d9c1410639005e00b8237002e0ecc1758cec87670cac00b43b1876208dc1d940b7951a02dc4e643bb864e3bea1dbcef306723bc21d9c2f31e010ec619c837687530d94874874a868b07d40e6849e826313c41a2412b875204c46be812b19f904c6098812f19110ea66b28ee5025a33821c8c391046e) (ReplayFast.packedGroup 6 0xdc0438033001201dc0c38057044600fc0a18005020a020a02bc55506f60fb40298f32807f00dc0438009006615f41118143000a0064134805716522a7c3788105074e00fc1fa8315056e2b3202bc037010e088c0a18005030e09a400c80330012155403b805705a63ccc3788105074e00fc1fa82b704a1015e4e6860b1519014e1ec8058807700cc14e80e7000d00de0048029030e155403b8a6b04d226b40a58a5700320b4c7994033838609a40c38009041608242aa8077054e06e403982650599002608e80170126023c0a181410766122402980091ada3bcc6dd8ecd095e00dc1d483651cfa1fe47b2875506ae3ffc33f4009802e024c044808f0286050414883b30222014c2448187023a08bc14d810700ca00cc01d84af1e1a370c75d8e49006e086c17481b3001238140a3817c8077005c0c3811d1af235646bf8d3903660d8c69687f9034e05fc7cc8d49067a00ec30b8275046100ce0a1801707661224029822f020e019410880930112023c0a082910222070c08e815503520df41628369070600cc6bc8d591a3618e402b82e901360d8a019c4af00ca370c75d83110c72366c019820e80cb3b7c2578d6280a7005c1d98089052205040a181c3011e024c08e805300d204440328197029e0fc46b081550e02359a0cbc01701260224047814302820a441d9806902220194029822f002e061c14d817f020e0d742578d610e0e3592088c3171bbe0442032c069002e05040a181870386023c0498269032e18340d78d191a2218bc13e821d06de342c411882100ca069c7cc8f2b1a1a343c41c803b1d1e151a0d7c053032e19dc0a187091aad065e3ab805280d3014c0a0814300d206bc3ab8196835f04740a78d5a832f345433b8d5280d3005c1d9814301262094117817b0446041c08591330d2d014e02987091de1014e1d9801701120a440a08143011e024c18b806900a60446412829b047a04440cb826e80a7014c3848eb8834f0d640c9c29b02fd014e0348017076612240a0809304d218bc02987090e0643d4789405380a638cc76e81b31bd901a600b83b3091205040e1806902aa064c31780530e123b720c9ceb90e023b0a0aac54921f1014e00b8709079e3ae43068f2b04fa014a06fc20b062e3dd2030c04318ba037a024c0610091046608c81ea827b33dc05f86fd0a7a069a082c7a101321c9a062c161062604140e580c482072cd44e68b93165103d645f836c819b28543f040758d6241fa003c0bf00ea033400380cf01ea040c09e8741031607dc4b8841705ca27d4106413d82060ddc01883a10105040e03a80cd017e2dc406a80ce819b01d41bb857d040e02fc0e480cd16e20e4c0748245107e28a432284cb0bfd033603a80f5051a02fc0fe8853019a0254057c10701963e5405c81d906f5025604a80ae81eb01d407a80be80eb02fc09e8269030e06e405f83770062020c03a80cf0386155403b80d5073e03f60838193004101d61bb8083038601d207ac16101ea34ca05ec3a7010502be6b883271ae5025617b8d7880f338bc0d88de880e70a9c0dc8ea119be0594113405987ce2cd2000c001070a19e419a403d803e0832000c33500023a4413990950dc207d47be848f017d0006039803d045e09cc01482b10002126c0fa8f7d036e42441898261090a0162039c03d045e00041398b3d062605dc24281b700b309ac065403d845e09cc01482b10aaa000424d81f5038609a40c3807302c2424409f83531f024584189864702aa13ec01e8b67066a016416e81b9054e0b340b2873303dd01ce1398029056203140b0400184e602bc000882500e614ec340403d845e397c30c8334800309cc00080af0c9e07d419a86191cba05ea000c273036e02bc03981f500023df401e809503ea02bc0398f7d007a36ac0e9400180f232fc00082871cf902be37080fd1d2101e603c8ce90506335203cc2811055015605e820900a9007e13480ef051a01e40728ba904f22efc00f8bab12d242ac057888b112e01ec15583eb035e0e044a3886c815f093c1ed4079851a03bc13483351f9201e403081d7204a1ab405740799f92133405f863d00f2057a057c40d051a09a41f580db1fae1a1c5e582b880f301e40fa822f09361214192904b099e19e430c863d005617fc57a4079851a03bc13480e5002a2ea45df83eb015e007c7eb8bab112e186412790ab0d2206bc4458f1f128e0e04841404b87d628c200dc01b009604bc03c406f820601ba0ddc207005205ea0dbc335128a05820cec61f0d620b8437a40bb817607e439341938b66077a008c1870021064614681a8830713dc279857c82ef13e41fc416f84520ec20b5cfab00b9055e0b289a2829b12b469740798892060c03c8c84826304c400b9111125e02f207dc22d01f617ca0a4ccc10e4d043611680fb12d104061f38f3281ff126c19d8e9080bf0cd40b08303027e017a06bc13d01ad03ee03390af03223e0207ac0610dc1035e699816081ab101458a81891465033e0b7832705d63912051c247067a059c129409f9eb219e4206882911e9015604f80551dd60b9c7774055861e0bfc779403580aa00d470082ff1c0900d602a803505ce37fa017c02f0146070c06740c38186083a067c0d705661bc45d140c3864e0dd2051cfbd005d00c6014857c805f00a405f853f0af900a6114802f01aa)))) (q (q (ReplayFast.packedGroup 6 0x7ec0ef85b5163502b611a82d680932ba412d8b7d009202b2064c22309363f6447582dc801f0e4c0e4822f001e0c4c12286b71d1502ae0c585d101561cda015c02b007707440fc8e90805719e40158161093607d410491611f6a00ec02480bf01b6025a01dc49b03ea08240b080c901da02fc7da8081007503260b0849b03ea24e40e380c90092458205ec2090402067c07781c70de2038c56f868505a20d3405e85630291067e0af806b12d1045e0e881f909a903fe146801f022e12fc6418c0f020d0296226804d068607c401b404582c23a447c080ff05fa18ac0528049004e01141504175938e06ea08ac1a9082e02cc0d6875d000d035e12d87268127024c370811501ad02be0ba812c813312942d0403f813200fa023c047007d006600c803e800b0014057416b800a05aa030c00500c100f6002803c8037006c01f416f800a05ba05bc0b7007d028601f8005014104ae095803e83370014429400b801600fa0cbc1e1007d06561d2803e81f3001407c418f800a0d020c4c005065103b600280ec80df01bc01f4081810200fa0c3c0050495060e1ca803e83033e5401f417d859600fa0b9c005031d058e0b9803e82bb065401f40d1800a03420aac213007d053e163803e81bb037401f414b800a2eaa0a3c005157905163eb803e828709ac01f4141877200fa09fc00515ad04ce0028ba482630a1401f412f965600fa096c0050e81049e00281da824700144314015800a0052090cbe1007d047e4d8803e823b00146264117800a1cba088c0051381043e4a6803e821b047c01f4105973200fa07ec52f007d0306060803e81ef001483e40f5800a3ff2056c005015903c6002881e812f001404b409d800a0272073c323007d0396078803e81b3048401f40b9817200fa065c00501c901fe03f803e818b049c01f40c3825a00fa054c00504fd0226044800681471a1c19a4059800a15f424d81f506263ed48b081170e5e016204dc417041602cc24d810f01ee143c6898325000e18ac08682a105460e7c11d407b800a03bc24d81f512720ae403d8fb51efa036c07680588133060466d409385fa0582047c273078d02362438104805b072c0164089845204c2043c003186901ae0e3806a810b0824108407984160b0a039c2091e4501c6111869e80c708a48884047808e27b4031833d008e028c34d817f0d8e00141ef807280c72d7c023c33d0d3605fc03180710b6a058c03c8b390d86041c05c8d31010a011c4e38b10810b00145358ad71ead01e61f086c30e2d01c64f1806380f201c43648167067a1a6c0bf80631c2e2a0c34b884f138e1dc44d6856917c1018e00286c902ce0cf434d817f00f201c421e89c7135a15a403f81231c22018c0ed8209013901e600280710d920f8407a86f103b501c600286c902ce0f8419e869b02fe0a34038835500e703d408381db0ad23844104805a80e31b240b383e1065a25041a487bb13421dcc0c4856915d501b674a800680d33cec28383470041017e1f482c880b3082474880bf0c7a057c05f40579df21bf4779403f800a032a01bc005216900be1048a368033374c6e8812f1a39005e002820c801302440458026800b00141348187001227340dc8209055a0aa2002c005002e006402b826903862ca40b282cd165e1744180855b075e07b2002c00505ea002200cc05708060f6401f81c3020e16cc02c802f0042058c4738c6b0eb21dec3dc801716b200dc13b85690d8e2304111801905b6035407e834b09da2a8c4b882bf0502168418a84cb078204cc2228ad280b30f6402b826900120a7402e82230de20fb444d8269082500be13481870386005c01b82ad07ea155415f802e80af015c13481c303ed015e02b81c3002e00241a7808480af070c1348a20807f09a40e1803f00d2015c00b8a1a80af00fc02f8269038601a450e805900ae0ed459a406980be00fc1348b2f00d2017c02c826900ca0a9a034c009041608ba032c18b0ac2059413183af19bd017e0948008807f00fc02cc18704d2002409481b8807f00fc02bc335011a1a24134818703860024156855504120774017403f83ea002402e822f041600de1ec8269038602141538ac70eee3c9462a83d6805f0354039402d83ea070486f4017853600260028187007e074400b8203007e002429b853d0e560f240a44009802e0e2c004820304d200fc01b862b005a133485786a3028a316461a8267033d00b600b803f0c560e2c39389712302192c0cf80d9005900260048017040600fc01b80570c56017c1508303066a3df45f3802e80af005c01f85370189002600b803f03a2002403680a88013015c33c802b002e080c01f868906263df40c1813f0dba002202bc017007e07441018269038637341e180570afa2ddc0544057807e0744731806c807f02ec00280be806f198c01b403b96f60c9c5bf4037802e00c4134800511da0e2a019c079199900be09f802d802e1c9c0028145030e3e0426a8c59005900267c084d503a2005c0ae80a8800b09a401b8273030e0024014807700ae00cc004803704e6198c01782230032050c0a0803b00ce1e84002800101320f2c1df83bd07820fd418683ad0336326c532403b806e09cc01980190cc601c404183ad06b60abc1fa89591742187c061800117e20e0201bc033006e07e40e88304806f00dc043803b04d2) (q (ReplayFast.packedGroup 6 0x674028813b0c96012400340178082005600a80170042004c0178015145a059c363803980260fec00282f9057e0adc1aa83fd025e00e2017c013144200560fe800f000a05fc03880cb13c6085c01081070d8e06046989069029a09c2006c00d02a20d12007c00f038e44e431981fd01920162007c013002a0014007899a802b00540098adb07f60be489c81f3057e0adc1fe86791402281c50b80fd03561f5405887710a06056401f88ef005d008e28f81d4802b003c00b4005802a0014011804d008a0fb413b8ae7008e06143bc87d30e662aa4098810f0346008458d82ed02d901360118005002a073c5948b3502ca1b04081803f025a082405240458046001400a81cf008a008434d817f026e085c399803f16be15a42078e11041204b2022c023000a005402283ed008f15a40b281210e6629d2022c013000a014c00a83ed0b5e09dc57385691e6606143bd877900ee20043e98733147209140748045163641c40ff8241025a03440438124808b1bc40574023800a014c00a876f0ef22b1c1f640058026008c00280711441008e0028223002a011c010804d0b5e09dc5738569081e1b1c0ef81850ef604b40408771100208240228022809b004c0388a2c808f004c002801515b60abc1ad81070d7a1b342d9811f15d21dec3b88801008a01f4516404584ee15a40b2850706da061401f84ed025a0824229854c800b088c00a81cf000a2ca405b8a8d0b5e15a40b281d507c63ccc3bd8081100201a4277805d0259001600a81cf1ee60374022817f042e37ac00b83a7001e00140658d22808b073c020c07d002d00fe1978040802b0a6c00a403d8e06340200ac015016202e40b08106802b081c0bd81cf045200540148016802b08a40e78017001602040e7803d1906005407480bb02a500f61c98037817601b2014c0290392326401d817701120114266887c805f04a40084013805e079c0098037007e0dec0278047000226b4051829b02c200f403086e1090e058c03783a3042d011e009802f008e015c4d64047802600bc01f837b009e0a6c02680470042049c0c581950eda3c943ec842d06a9015e009802f007e0dec027829b008e388c010404f807e00dc02681270316004c017837b0aaa00c4040819702321db407580e51e4a1f641aa83a107ca26ea026c037041201340158334809b00dc1148209002600bc01f837b008e008402682090102002c02783a3013a04f2027c2090016015c29e8082809b011c01080810016198c0af811701a625a407f403f8236004c0764037802600bc01b829b007e15a44f1403f802603b401b829b02f6088c117804700420c5c01781e7009a00fc02783a3073a04fc0a38073024e062c08c815b01b234da027c3e9045e05ec11181070b320a6c0cc8efd009e227c0258411053e029c088404d80fe26b41d18ef1018a030c6dc803d1ad500fe01f803d02a900de12f8081065e08bc005801301da05ec7788cf50446027402383a30041004e0f38067006e0134114801300ee00442aa81c7040204640758117011a0222009c229002200a402681c703ce01ac01d80ef0026045404d817901e501ae114801103ce002c040818b022a32d2033c0ef009a019c0e381e700b20fb402d8106806f03bc01b4067809a071c0f3887900b200dc89c80bd0af9016602c822e809b080402e801103161744077817b0aaa0a6c0e3806707f644e418f80c900d601ec0268c5500ee1e1c05f8f5d0882113c298819d09da052203dc3fb1652210c15f85a480cf080402e8011031603bc0bd855505363dcc1f684ef108616940d686e31f8e139407284031575012e7b9804a809b062c0668c54808302040de402f805e073c0f38041009a005a032c6e11f0242bc08e8160809b01340e781e715ea08bc03280670a7a1b82032c0bb03ce061c19a80650316033c07d80f280cf01ec0c7406583120582026c11301020cbc00581cf0196041c2d980b903be00846b483a30141010601781e7039e05cc089804103ea073c7b98af51f92012c14d86e30d46049c19a869313a217440c58f7d107e07940308e8d004101060e781e70d2e032c08380b91ee62bd4025829b0dc6049c055818b0ac2019459c8d3b1b0243ec6b7402f8182010408981070322013401780650096049a032c06505362d7a017c5b30322073c0f3840d005e049c0c58561056a008404f88f5073a0e8c00f80f8805f050420682ab07d61134033802f06120e341e8406785560fac0a5801f20960b7c348404d832204143bb8f731e4a012c093806506e20a6c566404b8412113418e86f101e20132020c0c102260204197800b0322073c0208b7b020e33942d980b900b6109c0ef8c830042007c1d1839d059e045c07c81bb14ca050c5354041865e0fac00581cf03ce02740cd804b012a019c04b8b6f138e010407a81448097087c02540958016025405c81068083073c0cd806701ee025c02081e301c506460e781e702e7046c00b416d8e662b6206dc0db02c1044e0e780ed83ce005a060c1cf0147079c117801715ea3f2432280c101da1ba405140ed8d462bd4322800101da05b47f4811282db1a3419a41138d462bd41b9816d0322044c1b540c19f921a8c57a864508220fac11789c7085643ec07680c102e60a5c11c837302da03541b540ed893607d418981b50bfd038e2aa80210102) (ReplayFast.packedGroup 5 0x77c010400f8026001407789a0801b004c5168007000600240028ca31bee030c0628d25003e3622003c013000a03bc1604003800600340848005001e3f2400880bb215e001a008c003001a064a007c003001a0a740bf400d81de0012001c00501de0044007829b0022000c1ac8005073a0e8c540828d15ea38ac29d80130012050c4fd40038022003c14d801d0006010c0a88c710625000e008800f003a0014001829b001a10b41f48af520fe20fc03a86b911850036540800506163f24006802d01b6009a00ec005051a0044007800305362a04816812311ea04e408d8af51f9220fc3cc810b020d000e008800f053600941af8005051a2a0401480610006046c00e4003804a0d7c540802900c2001408d800280530014069800904ae271c12140038012000c1524025800a0a34008800f04aa0a2414d8061003a01840b04003800608ac25f849d0d2500760098036801f003c05d800500620e8c00e401180260014004804b00220d74047828d13f600441ae804b06be003c1148009004a1b4c25d40259482057c00e40118096004405d801d80120e2a00ac01313f5004600282550096003c1148a81010200241d183590cc600540088d06802b020419782d9135a29d40808a6a8023004c33182290102002400287030dee342429d828d145a1b040a189fc801f02041978009000a339c1d1835d0cc600f468140098026003c0148009145a15a4002825501de0042004c025002a00240178e9f010900260098039002a009401786b1001e00141d1803f00821b5c0778009003a05c41988079022202b401bc697006d00262788207011602440638009008a026405a404588a61bcc0d28062808300bc01f8015004a1794042403f802a0d3c0124039804a00bc0028017040e017400a4025802a0a6c0124037829e06846b74025800a00bc03a840b004a005e8b48016805f2bd4002402985360052012c3e9073a10aa00bc69b1f960fbc0704015800a00540b7803715e9005600280ef000a046c009832f001e28b4008c013001e01dc4d081011471003e1468005802207f4007829b000a27340078011002a0094040800506f601c400b89b501ce3362012c41d016620b404490af1d2a202a00bc41d0166002c049802900490056007800501520dea008c0131442004c0078005134207dc7ea91390c660fec17c82bf056e008433c86bd07fa0d540978a0707aa00e4212832d02b21f443e985030f7a1e940588c0b02fa00445908a00801f004c00781f7001e00140fe837a801f004c0078107002e005403e8a2d005e00440b5805a805f14841fa82b7057e01f431986cd2272187c15d80d71452))) (q (ReplayFast.packedGroup 4 0x61c08d8af5142e01d40c6812b00321b040ab4007802600141468a2d00120004008810d002e00340018135000e08240c38af51f92285c03a9071031a04ac0198cb504f6007a003c005051a000c0048081001e001c65340118022005e000800d00123dcc0c140118002000c004801a8003004c002828d002228b4103817b002600141468011145a03bc000800d0266002410582290102002c06a8cb48003007400b81f5016205ec000820900260034002828d15ea01d40c381a9145a03bc0048a17031a005403f801f0046268200fc013000a00341468af520fe1ae403a811b145a000c11086c100be27f200accb70e0632e2000c01303ea05ec002828d003a28b400b857d03ea05ec002828d0006002457a853d0002015401a8015000f0e8c003401d800a0034001829d15ea01d483f86b71809005e00b800301be00ea00bc013000a0a3451680118022004c002828d000603bc004806f02ca2682008c01f00090036008800d02ea0012008c00d040e0014077828d02f60a74105801102c2007c03240118026020400280ef0012032c005814f1905003e0098005051a0024040866306f233da006c005051a00142168013145a15a40018005000e00341d0800f0b5e0044040807f13e21b1c2078169056a27dc27681850412153c00b8e108023) (q (ReplayFast.packedGroup 1 0x82c0c3808115ea02ec50b8075031a0052001c01300020044002828d145a001c0018209001600ac25f4003802600240008017000a0a34006800301de) (ReplayFast.packedGroup 0 0x9000600040ae40038026005c0088005051a00340048003053a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35673 : (runProg 6 (evenMask 217) (s35673,get4 s35673 0) p35673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h12 h28 h34 h56 h60 h64 h76 h80 h88 h98 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z812 80),(R (R Z5218 u56 56) u120 120),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1555 29),Z6374,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z7259,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u12 Z159 12),Z4134,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1001,Z5436,Z1001,Z1001⟩,⟨Z1838,(R Z6720 u28 28),Z1838,Z1838⟩,⟨(R Z2760 u56 56),Z7532,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z331,Z4530,Z331,Z331⟩,⟨Z1190,(R (R Z5648 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u34 Z2150 34),Z6863,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u60 Z3060 60),(R Z7770 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4863,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1391,Z6010,Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u124 124),Z7017,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5264 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1615 64),Z6438,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2555 113),Z7311,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z4246,Z194,Z194⟩,⟨(R Z1038 u88 88),Z5492,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6752 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z7555,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z356,(R (R Z4660 u56 56) u120 120),Z356,Z356⟩,⟨Z1213,Z5718,Z1213,Z1213⟩,⟨Z2189,Z6904,Z2189,Z2189⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z557,(R (R Z5069 u56 56) u120 120),Z557,Z557⟩,⟨Z1444,Z6078,Z1444,Z1444⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7092,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z929,Z5322,Z929,Z929⟩,⟨Z1765,(R Z6510 u28 28),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z7351 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z4334,Z270,Z270⟩,⟨Z1111,Z5545,Z1111,Z1111⟩,⟨(R Z1974 u104 104),(R Z6798 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2958 60),(R Z7609 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z384 80),Z4775,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1316,Z5772,Z1316,Z1316⟩,⟨Z2225,(R Z6948 u28 28),Z2225,Z2225⟩,Z3327⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5122,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z6154,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z7145 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,(R (R Z5378 u56 56) u120 120),Z969,Z969⟩,⟨(R u34 Z1820 34),(R Z6622 u104 104),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R Z2678 u124 124),Z7498,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z295,Z4426,Z295,Z295⟩,⟨(R Z1147 u88 88),Z5603,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6826 u88 88),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z2998 u124 124),(R (R Z7662 u88 88) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z466,Z4817,Z466,Z466⟩,⟨Z1354,(R (R Z5853 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6975 u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3392⟩,⟨⟨(R u80 Z711 80),Z5173,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),Z6226,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z7209,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3719,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u80 Z819 80),Z5237,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1567 29),Z6382,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R Z7269 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z174,Z4149,Z174,Z174⟩,⟨Z1017,(R (R Z5450 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1854,Z6728,Z1854,Z1854⟩,⟨Z2777,Z7537,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4540 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1195 u88 88),Z5673,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,Z6872,Z2165,Z2165⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7774 u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4883,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1395,Z6030,Z1395,Z1395⟩,⟨(R u45 Z2302 45),(R Z7042 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3464⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z894,Z5280,Z894,Z894⟩,⟨(R u80 Z1644 80),(R (R Z6462 u88 88) u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2576 49),Z7316,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4262,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 Z1925 34),Z6758,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7571 u88 88),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z363,(R (R Z4696 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1227 u56 56),(R (R Z5734 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2206,(R Z6909 u104 104),Z2206,Z2206⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z561 u76 76),Z5079,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6094,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z7107 u28 28) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3536⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3866,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z933,Z5345,Z933,Z933⟩,⟨(R Z1789 u33 33),(R Z6571 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2614 113),(R Z7371 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,(R (R Z4354 u56 56) u120 120),Z282,Z282⟩,⟨Z1118,(R (R Z5555 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u103 Z2016 103),(R Z6807 u28 28),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2965,(R (R (R Z7635 u28 28) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z4789,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1330 u28 28),Z5797,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2235,Z6953,Z2235,Z2235⟩,Z3341⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5134 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z6178,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z7149 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z983,Z5398,Z983,Z983⟩,⟨Z1824,Z6654,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R Z7504 u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z299,(R (R Z4456 u56 56) u120 120),Z299,Z299⟩,⟨Z1154,Z5610,Z1154,Z1154⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6833 u28 28),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u127 Z3038 127),(R Z7683 u88 88),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z478,Z4828,Z478,Z478⟩,⟨Z1360,Z5954,Z1360,Z1360⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6984 u28 28) u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3417⟩,⟨⟨(R Z745 u16 16),(R (R Z5183 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z6258,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z7219 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 (R Z826 u76 76) 80),Z5247,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6402 u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z7275,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z183,(R (R Z4174 u56 56) u120 120),Z183,Z183⟩,⟨Z1024,(R (R Z5469 u56 56) u120 120),Z1024,Z1024⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6737 u28 28),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2781 u120 120),(R Z7542 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4565,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1200,(R (R Z5689 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2175,Z6888,Z2175,Z2175⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7799 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z528,(R (R Z4894 u56 56) u120 120),Z528,Z528⟩,⟨Z1403,Z6046,Z1403,Z1403⟩,⟨(R u45 Z2308 45),Z7082,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3816,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z907,Z5298,Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6478 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7332 u28 28) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z4296,Z247,Z247⟩,⟨(R u93 Z1082 93),Z5523,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z6768 u28 28),Z1940,Z1940⟩,⟨(R u113 Z2921 113),(R Z7582 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z372,Z4752,Z372,Z372⟩,⟨(R u93 Z1286 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z6914,Z2211,Z2211⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u12 Z567 12),Z5093,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),Z6118,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R Z7112 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z942,Z5357,Z942,Z942⟩,⟨(R u103 Z1798 103),Z6586,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,Z7383,Z2628,Z2628⟩⟩,⟨⟨Z287,Z4382,Z287,Z287⟩,⟨Z1128,Z5572,Z1128,Z1128⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6812,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2989,(R (R Z7640 u28 28) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),Z4794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R (R Z5807 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2240 u111 111),(R Z6959 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3357⟩,⟨⟨Z688,Z5148,Z688,Z688⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6190 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2395 45),(R Z7176 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,(R (R Z5408 u56 56) u120 120),Z988,Z988⟩,⟨(R u34 Z1830 34),Z6674,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2714 113),(R Z7508 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z4486,Z308,Z308⟩,⟨Z1160,Z5618,Z1160,Z1160⟩,⟨(R u109 Z2110 109),Z6851,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3044 127),(R (R Z7705 u28 28) u104 104),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z495,Z4840,Z495,Z495⟩,⟨(R Z1381 u28 28),Z5974,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2269,(R Z7001 u104 104),Z2269,Z2269⟩,Z3434⟩,⟨⟨(R u80 Z755 80),Z5195,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),Z6274,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R Z7233 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5256,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z6422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z7290,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z190,Z4210,Z190,Z190⟩,⟨Z1031,Z5476,Z1031,Z1031⟩,⟨Z1871,Z6745,Z1871,Z1871⟩,⟨Z2785,Z7548,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4606 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1206,Z5700,Z1206,Z1206⟩,⟨Z2185,Z6894,Z2185,Z2185⟩,⟨Z3201,(R Z7808 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z551,Z5060,Z551,Z551⟩,⟨Z1409,Z6066,Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R Z7087 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3823,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z922,(R (R Z5308 u56 56) u120 120),Z922,Z922⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z6501 u28 28) u104 104),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2590 49),(R Z7344 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z262,Z4316,Z262,Z262⟩,⟨Z1096,Z5537,Z1096,Z1096⟩,⟨Z1960,Z6776,Z1960,Z1960⟩,⟨(R u113 Z2934 113),(R Z7605 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4761,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1299 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2218,Z6926,Z2218,Z2218⟩,Z3319⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5110,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1477 29),(R Z6138 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z7121 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z959,Z5373,Z959,Z959⟩,⟨(R u103 Z1810 103),(R Z6606 u104 104),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2670,(R Z7493 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z291,Z4402,Z291,Z291⟩,⟨(R Z1142 u88 88),(R (R Z5582 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,(R (R Z6821 u88 88) u104 104),Z2041,Z2041⟩,⟨(R Z2993 u124 124),(R Z7655 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z459,Z4803,Z459,Z459⟩,⟨Z1347,(R (R Z5839 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u60 Z2245 60),Z6965,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3382⟩,⟨⟨(R Z695 u16 16),Z5158,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z6210,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),(R Z7203 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4036 u56 56) u120 120),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z993,Z5422,Z993,Z993⟩,⟨(R u34 Z1834 34),Z6713,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2734,(R (R Z7514 u28 28) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4500 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1172,Z5636,Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R Z6858 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),(R (R Z7710 u28 28) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z505,(R (R Z4855 u56 56) u120 120),Z505,Z505⟩,⟨(R Z1385 u28 28),Z5994,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2290 u76 76),(R Z7010 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3452⟩,⟨⟨(R u80 Z805 80),Z5203,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1535 93),(R Z6354 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z7241 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z813 80),Z5224,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),Z6377,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R Z7265 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u12 Z161 12),Z4138,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1002,Z5438,Z1002,Z1002⟩,⟨Z1843,(R Z6723 u104 104),Z1843,Z1843⟩,⟨Z2768,Z7533,Z2768,Z2768⟩⟩,⟨⟨Z332,Z4534,Z332,Z332⟩,⟨Z1191,Z5658,Z1191,Z1191⟩,⟨(R u34 Z2151 34),Z6866,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7771 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4864 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1392,Z6014,Z1392,Z1392⟩,⟨(R u45 Z2297 45),Z7025,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1621 64),Z6442,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2557 113),(R Z7312 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4254,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u88 88),(R (R Z5495 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6753 u28 28),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7562,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z357,Z4666,Z357,Z357⟩,⟨Z1215,Z5720,Z1215,Z1215⟩,⟨Z2197,(R Z6905 u88 88),Z2197,Z2197⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z558,Z5071,Z558,Z558⟩,⟨Z1450,Z6082,Z1450,Z1450⟩,⟨Z2329,Z7093,Z2329,Z2329⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z930,Z5330,Z930,Z930⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6514 u28 28),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),(R Z7362 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z4336,Z276,Z276⟩,⟨Z1114,(R (R Z5547 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z1975 u98 98),Z6800,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u60 Z2959 60),(R Z7610 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4780 u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1327,(R (R Z5775 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2229,Z6950,Z2229,Z2229⟩,Z3328⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5123 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z6158,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z7146 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,Z5380,Z970,Z970⟩,⟨(R u34 Z1821 34),Z6630,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7499,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z296,Z4442,Z296,Z296⟩,⟨Z1148,(R (R Z5604 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z2052 u39 39),(R Z6830 u28 28),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2999,(R (R Z7663 u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z471 12),Z4820,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1355,(R (R Z5858 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u60 Z2254 60),(R Z6976 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3393⟩,⟨⟨(R u80 Z712 80),(R (R Z5174 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z6238,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),Z7212,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z823 80),Z5240,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1580 93),Z6386,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R Z7270 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z177,Z4156,Z177,Z177⟩,⟨Z1018,Z5455,Z1018,Z1018⟩,⟨Z1864,Z6731,Z1864,Z1864⟩,⟨Z2778,(R Z7539 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z336 103),Z4546,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1196 u88 88),Z5675,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2166,Z6884,Z2166,Z2166⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7776,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4885 u56 56) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1396,Z6034,Z1396,Z1396⟩,⟨(R u45 Z2303 45),(R Z7045 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z900,(R (R Z5281 u56 56) u120 120),Z900,Z900⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6466 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2577 49),(R Z7320 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4273,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z5516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 Z1931 34),Z6761,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z2831 127),(R Z7572 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z365,Z4702,Z365,Z365⟩,⟨Z1254,Z5736,Z1254,Z1254⟩,⟨Z2207,Z6910,Z2207,Z2207⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z562 u76 76),Z5083,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6102,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),(R Z7109 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z934,Z5347,Z934,Z934⟩,⟨(R (R Z1791 u33 33) u39 39),Z6574,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2615 113),(R Z7372 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,Z4362,Z283,Z283⟩,⟨Z1119,Z5567,Z1119,Z1119⟩,⟨(R u103 Z2019 103),Z6809,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2978,(R (R Z7636 u28 28) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z429,Z4790,Z429,Z429⟩,⟨(R Z1333 u28 28),(R (R Z5798 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2236 u111 111),Z6955,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5143,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z6182,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,Z7152,Z2381,Z2381⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R (R Z5399 u56 56) u120 120),Z984,Z984⟩,⟨Z1825,Z6658,Z1825,Z1825⟩,⟨(R u49 Z2688 49),(R Z7505 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨Z1155,Z5612,Z1155,Z1155⟩,⟨(R Z2056 u56 56),(R Z6848 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3041,(R (R Z7697 u28 28) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z484,Z4831,Z484,Z484⟩,⟨Z1374,Z5958,Z1374,Z1374⟩,⟨(R u12 Z2260 12),(R Z6985 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3427⟩,⟨⟨(R Z746 u16 16),Z5185,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6262 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R (R Z7227 u28 28) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z827 80),Z5249,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1590 93),(R Z6406 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z7280,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,(R (R Z4176 u56 56) u120 120),Z186,Z186⟩,⟨Z1025,Z5471,Z1025,Z1025⟩,⟨(R Z1868 u98 98),(R Z6740 u104 104),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2782 u120 120),(R Z7543 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z343,(R (R Z4576 u56 56) u120 120),Z343,Z343⟩,⟨Z1202,Z5693,Z1202,Z1202⟩,⟨Z2178,(R Z6889 u88 88),Z2178,Z2178⟩,⟨(R u64 Z3169 64),(R Z7800 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z531,(R (R Z4899 u56 56) u120 120),Z531,Z531⟩,⟨Z1406,Z6050,Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R Z7083 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R (R Z5299 u56 56) u120 120),Z908,Z908⟩,⟨(R u34 Z1723 34),(R Z6482 u88 88),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2587 49),(R (R Z7335 u88 88) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,(R (R Z4298 u56 56) u120 120),Z255,Z255⟩,⟨(R u93 Z1083 93),Z5527,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u34 Z1941 34),Z6770,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2927 113),(R Z7597 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4754,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1287 93),Z5745,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z6918,Z2212,Z2212⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u12 Z569 12),Z5097,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1470 29),(R Z6122 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),(R Z7113 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z954,Z5358,Z954,Z954⟩,⟨Z1799,Z6590,Z1799,Z1799⟩,⟨(R u60 Z2648 60),(R Z7489 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z288,Z4386,Z288,Z288⟩,⟨Z1131,(R (R Z5573 u56 56) u120 120),Z1131,Z1131⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6815,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2990,(R (R Z7652 u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4795 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,Z5809,Z1344,Z1344⟩,⟨(R Z2241 u111 111),(R Z6960 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3359⟩,⟨⟨(R Z692 u16 16),Z5150,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,Z6198,Z1500,Z1500⟩,⟨Z2435,(R Z7180 u104 104),Z2435,Z2435⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z5410,Z989,Z989⟩,⟨(R u34 Z1831 34),Z6678,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2719 113),(R Z7509 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,Z4490,Z314,Z314⟩,⟨Z1167,(R (R Z5621 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z6853,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,(R (R Z7706 u28 28) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z502,Z4843,Z502,Z502⟩,⟨(R Z1382 u28 28),Z5978,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2270,Z7003,Z2270,Z2270⟩,Z3437⟩,⟨⟨(R u80 Z756 80),Z5198,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),Z6278,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R Z7235 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5261,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6426,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2550 113),Z7307,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4226,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1035,(R (R Z5477 u56 56) u120 120),Z1035,Z1035⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6748,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2786 u120 120),Z7550,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z347,(R (R Z4608 u56 56) u120 120),Z347,Z347⟩,⟨Z1207,(R (R Z5703 u56 56) u120 120),Z1207,Z1207⟩,⟨(R Z2186 u98 98),Z6895,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3202,(R Z7809 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z554,Z5062,Z554,Z554⟩,⟨Z1412,(R Z6070 u104 104),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z7088,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3825,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z923,Z5313,Z923,Z923⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z6502 u28 28) u104 104),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2591 49),(R (R Z7345 u28 28) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z4318,Z263,Z263⟩,⟨Z1101,(R (R Z5538 u56 56) u120 120),Z1101,Z1101⟩,⟨(R (R Z1971 u98 98) u104 104),Z6793,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2942 u125 125),(R Z7606 u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4764 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1304,Z5759,Z1304,Z1304⟩,⟨Z2219,Z6927,Z2219,Z2219⟩,Z3320⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5111 u56 56) u120 120),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1483 29),Z6142,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R Z7122 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,Z5375,Z960,Z960⟩,⟨Z1815,(R Z6610 u104 104),Z1815,Z1815⟩,⟨(R (R Z2675 u120 120) u124 124),Z7494,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z292,Z4404,Z292,Z292⟩,⟨(R Z1143 u88 88),Z5593,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,(R Z6822 u88 88),Z2043,Z2043⟩,⟨(R Z2994 u124 124),(R Z7657 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4804,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1348,(R (R Z5843 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u12 Z2246 12),(R (R Z6971 u28 28) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3384⟩,⟨⟨Z696,Z5160,Z696,Z696⟩,⟨(R u29 Z1504 29),Z6214,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2474 80),(R Z7204 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3632⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4042,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z995,Z5426,Z995,Z995⟩,⟨Z1835,Z6714,Z1835,Z1835⟩,⟨Z2754,(R Z7515 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R Z324 u39 39),Z4506,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1174,(R (R Z5639 u56 56) u120 120),Z1174,Z1174⟩,⟨(R u109 Z2128 109),(R Z6859 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3055 60),(R Z7712 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4859,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,(R Z5998 u104 104),Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7011 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3454⟩,⟨⟨(R u80 Z806 80),(R (R Z5204 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1536 93),(R Z6358 u28 28),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R Z7243 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z817 80),Z5225,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1564 29),Z6378,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z7266 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z164,Z4142,Z164,Z164⟩,⟨Z1005,(R (R Z5439 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1852,Z6724,Z1852,Z1852⟩,⟨Z2769,Z7534,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z333 103),Z4536,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1192,(R (R Z5659 u56 56) u120 120),Z1192,Z1192⟩,⟨(R u34 Z2156 34),Z6869,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7772 u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z512,Z4866,Z512,Z512⟩,⟨Z1393,Z6018,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z7039,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5273 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z6450 u28 28) u88 88),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2574 u98 98),Z7313,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u65 Z221 65),Z4258,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),(R (R Z5499 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1917 109),Z6755,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 Z2828 127),(R (R Z7567 u28 28) u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z359,(R (R Z4678 u56 56) u120 120),Z359,Z359⟩,⟨(R Z1224 u56 56),(R (R Z5721 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2198,(R Z6906 u28 28),Z2198,Z2198⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z559 u76 76),Z5073,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1460 u76 76),Z6086,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2330 45),(R Z7095 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z931,Z5335,Z931,Z931⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6518 u28 28),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),Z7364,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z4342,Z277,Z277⟩,⟨Z1116,Z5549,Z1116,Z1116⟩,⟨(R (R Z1976 u98 98) u104 104),Z6803,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u60 Z2961 60),Z7612,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4784,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1328 u28 28),Z5777,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2230,(R Z6951 u104 104),Z2230,Z2230⟩,Z3333⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5125,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),Z6162,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z7147 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z972,Z5383,Z972,Z972⟩,⟨(R u34 Z1822 34),Z6634,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7501 u28 28) u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z297,Z4450,Z297,Z297⟩,⟨Z1149,Z5606,Z1149,Z1149⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6831 u28 28) u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z3009 60),(R (R Z7664 u88 88) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4822 u56 56) u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1356,(R (R Z5864 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u12 Z2255 12),(R Z6979 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3395⟩,⟨⟨Z722,Z5176,Z722,Z722⟩,⟨(R u29 Z1509 29),Z6242,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),Z7213,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 (R Z824 u76 76) 80),(R (R Z5243 u56 56) u120 120),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1581 93),Z6390,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z7272,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z179,Z4162,Z179,Z179⟩,⟨Z1019,(R (R Z5460 u56 56) u120 120),Z1019,Z1019⟩,⟨(R (R Z1865 u98 98) u104 104),Z6732,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2779,(R Z7540 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z340,Z4553,Z340,Z340⟩,⟨(R Z1198 u88 88),(R (R Z5676 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2172,Z6885,Z2172,Z2172⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7797 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z522 12),Z4889,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1400,Z6035,Z1400,Z1400⟩,⟨(R u45 Z2304 45),Z7054,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,(R (R Z5294 u56 56) u120 120),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6470 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z7323,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4280,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1936 34),Z6766,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u103 Z2832 103),(R Z7575 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z366,(R (R Z4714 u56 56) u120 120),Z366,Z366⟩,⟨(R u29 Z1255 29),Z5738,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z6911,Z2209,Z2209⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z563 u76 76),(R (R Z5084 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6106,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z7110 u88 88) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z5348 u56 56) u120 120),Z936,Z936⟩,⟨(R u103 Z1796 103),Z6578,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),(R Z7374 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z4374,Z285,Z285⟩,⟨Z1121,(R (R Z5568 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u103 Z2022 103),(R Z6810 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2979,(R (R Z7637 u28 28) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),Z4792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z5800,Z1335,Z1335⟩,⟨(R Z2237 u111 111),Z6956,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5144 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z6186 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z7155,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,Z5403,Z985,Z985⟩,⟨Z1828,Z6662,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z7506 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z303,Z4470,Z303,Z303⟩,⟨Z1156,(R (R Z5613 u56 56) u120 120),Z1156,Z1156⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,⟨(R u127 Z3042 127),(R Z7698 u28 28),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z491,(R (R Z4834 u56 56) u120 120),Z491,Z491⟩,⟨Z1377,Z5962,Z1377,Z1377⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6986 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3432⟩,⟨⟨(R Z747 u16 16),(R (R Z5188 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),Z6266,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 (R Z828 u76 76) 80),Z5253,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1591 93),Z6414,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z7281,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R Z188 u76 76),Z4182,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1029,Z5474,Z1029,Z1029⟩,⟨(R Z1869 u104 104),Z6741,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2783 u120 120),(R Z7544 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4582,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1203,(R (R Z5694 u56 56) u120 120),Z1203,Z1203⟩,⟨(R Z2183 u98 98),(R Z6890 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z3172 64),(R Z7803 u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z538,Z5057,Z538,Z538⟩,⟨Z1407,(R Z6054 u88 88),Z1407,Z1407⟩,⟨(R u109 Z2314 109),(R Z7084 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,(R (R Z5303 u56 56) u120 120),Z920,Z920⟩,⟨(R u34 Z1725 34),(R Z6486 u88 88),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u49 Z2588 49),(R Z7336 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,Z4306,Z256,Z256⟩,⟨Z1091,(R (R Z5528 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u34 Z1943 34),(R Z6771 u104 104),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2928 113),Z7598,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4755,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1292 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,(R Z6920 u88 88),Z2214,Z2214⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u12 Z574 12),(R (R Z5098 u56 56) u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1472 29),(R Z6126 u28 28),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),(R Z7115 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z957,Z5368,Z957,Z957⟩,⟨(R u103 Z1808 103),Z6594,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u56 56),(R Z7490 u28 28),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z289,Z4388,Z289,Z289⟩,⟨Z1139,(R (R Z5577 u56 56) u120 120),Z1139,Z1139⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z6818 u28 28) u88 88),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2991,(R Z7653 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R (R Z5812 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2242,(R Z6963 u104 104),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R Z693 u16 16),(R (R Z5153 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R Z6202 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 Z2449 64),Z7185,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3616⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,⟨Z990,(R (R Z5413 u56 56) u120 120),Z990,Z990⟩,⟨(R u34 Z1832 34),Z6690,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2720 113),(R Z7510 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z321,Z4496,Z321,Z321⟩,⟨Z1169,Z5633,Z1169,Z1169⟩,⟨(R u109 Z2116 109),(R Z6856 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3049 u124 124),(R (R Z7707 u28 28) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z503,(R (R Z4845 u56 56) u120 120),Z503,Z503⟩,⟨(R Z1383 u28 28),(R Z5982 u88 88),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2273,Z7004,Z2273,Z2273⟩,Z3439⟩,⟨⟨(R u80 Z758 80),Z5199,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z6282,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z7239 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6430,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2552 113),(R Z7308 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4238 u56 56) u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1036 u88 88),Z5479,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1905 109),Z6750,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7553,Z2787,Z2787⟩⟩,⟨⟨Z353,Z4654,Z353,Z353⟩,⟨Z1209,(R (R Z5713 u56 56) u120 120),Z1209,Z1209⟩,⟨(R Z2187 u98 98),Z6901,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7812 u104 104),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z555,Z5064,Z555,Z555⟩,⟨Z1440,Z6074,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z7089,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z5318,Z926,Z926⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z6503 u28 28) u104 104),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2602 113),(R Z7346 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z4322,Z267,Z267⟩,⟨Z1107,Z5542,Z1107,Z1107⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6794 u88 88),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2946,(R Z7607 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4768,Z380,Z380⟩,⟨Z1307,Z5769,Z1307,Z1307⟩,⟨Z2223,Z6946,Z2223,Z2223⟩,Z3321⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5117,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1484 93),Z6146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z7137 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3986,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z962,Z5376,Z962,Z962⟩,⟨Z1818,(R Z6614 u104 104),Z1818,Z1818⟩,⟨(R (R Z2676 u120 120) u124 124),Z7495,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z293,(R (R Z4406 u56 56) u120 120),Z293,Z293⟩,⟨(R Z1144 u88 88),(R (R Z5594 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2045,(R Z6823 u88 88),Z2045,Z2045⟩,⟨(R Z2995 u124 124),(R (R Z7660 u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4809 u56 56) u120 120),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1349,Z5845,Z1349,Z1349⟩,⟨(R u12 Z2249 12),(R Z6973 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3385⟩,⟨⟨(R u80 Z708 80),(R (R Z5161 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z6218,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),Z7206,(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4126,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z996,(R (R Z5427 u56 56) u120 120),Z996,Z996⟩,⟨Z1836,Z6715,Z1836,Z1836⟩,⟨(R Z2756 u56 56),(R Z7516 u28 28),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z325 u39 39),Z4518,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1186,(R (R Z5643 u56 56) u120 120),Z1186,Z1186⟩,⟨Z2133,(R Z6860 u104 104),Z2133,Z2133⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7715 u28 28),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z507 u76 76),Z4861,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,Z6002,Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7013 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3455⟩,⟨⟨(R u80 Z807 80),Z5206,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1553,Z6366,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z7245 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z818 80),(R (R Z5231 u56 56) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1565 29),Z6379,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,(R Z7267 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z173,Z4146,Z173,Z173⟩,⟨Z1008,Z5449,Z1008,Z1008⟩,⟨Z1853,Z6725,Z1853,Z1853⟩,⟨Z2770,Z7536,Z2770,Z2770⟩⟩,⟨⟨Z334,(R (R Z4538 u56 56) u120 120),Z334,Z334⟩,⟨Z1193,(R (R Z5668 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2159,Z6871,Z2159,Z2159⟩,⟨(R u60 Z3066 60),(R Z7773 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4872 u56 56) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1394,Z6022,Z1394,Z1394⟩,⟨(R u45 Z2300 45),(R Z7041 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z5275,Z883,Z883⟩,⟨(R u80 Z1638 80),(R Z6458 u88 88),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2575,Z7314,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z4260,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z5501,Z1042,Z1042⟩,⟨Z1924,(R Z6756 u104 104),Z1924,Z1924⟩,⟨(R u103 Z2829 103),(R (R Z7570 u88 88) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z360,(R (R Z4694 u56 56) u120 120),Z360,Z360⟩,⟨(R Z1226 u56 56),Z5733,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2199,Z6908,Z2199,Z2199⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z560 u76 76),Z5078,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6090,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7099 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5343,Z932,Z932⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6570 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),(R Z7370 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z4350,Z281,Z281⟩,⟨Z1117,Z5552,Z1117,Z1117⟩,⟨(R u103 Z2015 103),(R Z6806 u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z2962 60),(R (R Z7634 u28 28) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z406,Z4785,Z406,Z406⟩,⟨(R Z1329 u28 28),(R (R Z5784 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2231,Z6952,Z2231,Z2231⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5133,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z6170,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z7148 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,(R (R Z5386 u56 56) u120 120),Z980,Z980⟩,⟨Z1823,Z6638,Z1823,Z1823⟩,⟨Z2681,(R Z7503 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z298,(R (R Z4454 u56 56) u120 120),Z298,Z298⟩,⟨Z1151,Z5608,Z1151,Z1151⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z6832 u28 28),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u127 Z3037 127),(R Z7667 u88 88),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u12 Z475 12),Z4824,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1358,Z5879,Z1358,Z1358⟩,⟨(R u12 Z2257 12),(R Z6980 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3401⟩,⟨⟨Z724,(R (R Z5179 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1510 29),(R Z6246 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z7216 u28 28),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 (R Z825 u76 76) 80),Z5245,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1582 93),Z6394,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z7273,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z4170,Z180,Z180⟩,⟨Z1023,Z5464,Z1023,Z1023⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6736 u88 88),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2780,(R Z7541 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),Z4556,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1199 u88 88),Z5688,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2174,Z6887,Z2174,Z2174⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7798 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z524,(R (R Z4890 u56 56) u120 120),Z524,Z524⟩,⟨Z1402,Z6038,Z1402,Z1402⟩,⟨(R u45 Z2307 45),(R Z7056 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,Z5296,Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6474 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7324 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z4294,Z244,Z244⟩,⟨(R u93 Z1077 93),Z5521,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u34 Z1937 34),(R Z6767 u88 88),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7580 u28 28) u104 104),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z369,(R (R Z4716 u56 56) u120 120),Z369,Z369⟩,⟨(R u93 Z1281 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z6912,Z2210,Z2210⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z564,Z5088,Z564,Z564⟩,⟨(R u29 Z1468 29),Z6114,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R Z7111 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,Z5353,Z941,Z941⟩,⟨(R u103 Z1797 103),Z6582,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),Z7377,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z4378,Z286,Z286⟩,⟨Z1127,Z5570,Z1127,Z1127⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6811,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2982,(R (R Z7638 u28 28) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R (R Z5803 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2238 u111 111),Z6957,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3353⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨(R u93 Z1496 93),(R Z6187 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z7174,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R (R Z5404 u56 56) u120 120),Z986,Z986⟩,⟨(R u34 Z1829 34),Z6666,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2713 113),(R Z7507 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z306,Z4474,Z306,Z306⟩,⟨Z1158,Z5615,Z1158,Z1158⟩,⟨(R u45 Z2084 45),Z6850,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3043 127),(R Z7699 u28 28),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z492,Z4839,Z492,Z492⟩,⟨Z1380,Z5966,Z1380,Z1380⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6987 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3433⟩,⟨⟨(R Z748 u16 16),Z5193,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),Z6270,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),(R Z7231 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 (R Z829 u76 76) 80),(R (R Z5254 u56 56) u120 120),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6418 u104 104),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z7284,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R Z189 u76 76),Z4206,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1030,Z5475,Z1030,Z1030⟩,⟨(R (R Z1870 u98 98) u104 104),Z6743,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2784 u120 120),Z7546,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4604,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1204,(R (R Z5698 u56 56) u120 120),Z1204,Z1204⟩,⟨(R Z2184 u98 98),(R Z6893 u104 104),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3183,(R Z7806 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z550,Z5058,Z550,Z550⟩,⟨Z1408,(R Z6058 u28 28),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z7086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3821,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z921,Z5305,Z921,Z921⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z6498 u28 28),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2589 49),(R Z7340 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z261,Z4314,Z261,Z261⟩,⟨Z1095,Z5533,Z1095,Z1095⟩,⟨Z1948,Z6773,Z1948,Z1948⟩,⟨(R u113 Z2933 113),Z7599,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4758,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1293 93),Z5754,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,Z6925,Z2217,Z2217⟩,Z3317⟩,⟨⟨(R u12 Z580 12),Z5103,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1473 29),Z6134,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R (R Z7120 u28 28) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z958,(R (R Z5369 u56 56) u120 120),Z958,Z958⟩,⟨(R u103 Z1809 103),(R Z6602 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2664,Z7492,Z2664,Z2664⟩⟩,⟨⟨Z290,Z4394,Z290,Z290⟩,⟨Z1140,Z5579,Z1140,Z1140⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6820 u88 88),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2992,(R Z7654 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z455,Z4800,Z455,Z455⟩,⟨Z1346,Z5838,Z1346,Z1346⟩,⟨Z2243,Z6964,Z2243,Z2243⟩,Z3375⟩,⟨⟨(R Z694 u16 16),Z5155,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z6206,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 Z2452 64),Z7202,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3617⟩⟩,⟨⟨⟨Z141,(R (R Z4034 u56 56) u120 120),Z141,Z141⟩,⟨Z992,Z5419,Z992,Z992⟩,⟨(R u34 Z1833 34),Z6694,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2731 u125 125),(R Z7513 u28 28),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4498 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1170,(R (R Z5634 u56 56) u120 120),Z1170,Z1170⟩,⟨(R u109 Z2121 109),(R Z6857 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z7709 u28 28) u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z504,Z4849,Z504,Z504⟩,⟨(R Z1384 u28 28),(R Z5986 u28 28),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2279,(R Z7009 u104 104),Z2279,Z2279⟩,Z3451⟩,⟨⟨(R Z776 u111 111),Z5202,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1534 93),Z6350,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R (R Z7240 u28 28) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R Z7309 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4240 u56 56) u120 120),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1037 u88 88),(R (R Z5490 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),Z6751,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7554,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z354,(R (R Z4658 u56 56) u120 120),Z354,Z354⟩,⟨Z1212,Z5715,Z1212,Z1212⟩,⟨(R Z2188 u98 98),Z6903,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z556,Z5068,Z556,Z556⟩,⟨Z1441,Z6075,Z1441,Z1441⟩,⟨(R u109 Z2326 109),Z7091,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z5320,Z927,Z927⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6506 u28 28),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2603 113),(R Z7347 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z269,Z4326,Z269,Z269⟩,⟨Z1108,Z5544,Z1108,Z1108⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6795 u28 28),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u60 Z2950 60),(R Z7608 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 Z381 80),Z4774,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1315,(R (R Z5770 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2224,(R Z6947 u88 88),Z2224,Z2224⟩,Z3325⟩,⟨⟨Z618,Z5120,Z618,Z618⟩,⟨(R u93 Z1485 93),Z6150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z7138,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,Z5377,Z967,Z967⟩,⟨(R u34 Z1819 34),(R Z6618 u104 104),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2677 u120 120),Z7497,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z294,(R (R Z4408 u56 56) u120 120),Z294,Z294⟩,⟨(R Z1145 u88 88),Z5601,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,(R Z6824 u88 88),Z2048,Z2048⟩,⟨(R Z2996 u124 124),(R (R Z7661 u88 88) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z465,Z4811,Z465,Z465⟩,⟨Z1353,(R (R Z5848 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u60 Z2250 60),(R (R Z6974 u88 88) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3390⟩,⟨⟨(R u80 Z709 80),Z5163,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1506 29),Z6222,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z7207 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4130,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z999,Z5434,Z999,Z999⟩,⟨Z1837,(R Z6719 u88 88),Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R Z7531 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z330 103),Z4526,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1187,Z5645,Z1187,Z1187⟩,⟨Z2136,(R Z6861 u104 104),Z2136,Z2136⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7769 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z508 u76 76),Z4862,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1390,Z6006,Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u124 124),Z7016,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3456⟩,⟨⟨(R u80 Z811 80),Z5213,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1554 29),(R Z6370 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R Z7257 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35673 ok35673)
