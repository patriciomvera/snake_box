import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s16400 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117002666804510792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 57729259970569) (lf 2023543) (lf 100062001127478)) (node (node (lf 149534722342924) (lf 13959757832) (lf 149534722342924) (lf 149534722342924)) (lf 65426781003847) (lf 115457101795695841518534718) (lf 139646433460291)) (node (node (lf 97318121824393) (lf 891820490707484740) (lf 97318121824393) (lf 97318121824393)) (lf 1925349) (lf 3293509) (lf 136347495333932)) (node (lf 135801968320663) (lf 68726792478765) (lf 3359103) (lf 109959484866612))) (node (node (node (lf 2483200005) (lf 117656066457686) (lf 2483200005) (lf 2483200005)) (lf 8560226109437932765320) (lf 140204444672231) (lf 13087014976)) (node (node (lf 14429642887) (lf 12349194254) (lf 14429642887) (lf 14429642887)) (lf 53332287348809) (lf 3547567) (lf 100063880069136)) (node (node (lf 3020251147) (lf 1044949476047650886) (lf 3020251147) (lf 3020251147)) (lf 7315693605) (lf 3424599) (lf 131948912312364)) (node (lf 4362592311) (lf 7584210991) (lf 6442999824) (lf 963870381587300406))) (node (node (node (lf 11208417415) (lf 1071946878649925659) (lf 11208417415) (lf 11208417415)) (lf 130306155323595) (lf 9372063017957162926262) (lf 112156629106723)) (node (node (lf 1368227) (lf 13959872534) (lf 1368227) (lf 1368227)) (lf 761939) (lf 3309863) (lf 136347495694352)) (node (lf 97318524477583) (lf 7449927719) (lf 3195235) (lf 963865983540789294)) (node (lf 1614019) (lf 1144045712696983726) (lf 4496818220) (lf 1116992771468492854))) (node (node (node (lf 13624270987) (lf 101166882029576) (lf 13624270987) (lf 13624270987)) (lf 1728595) (lf 1121531563521933528) (lf 136350381572192)) (node (node (lf 88859811120685952352403462) (lf 13960151216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8523620447) (lf 3424567) (lf 92367298756648)) (node (lf 64324987412517) (lf 108807751488355205353373736) (lf 3309941) (lf 1144009971320225838)) (node (lf 5839069255) (lf 1085497268139327664) (lf 1144009973803499566) (lf 1117010363385823296)))) (node (node (node (node (lf 1335429) (lf 963882476886474828) (lf 1335429) (lf 1335429)) (lf 114912455614661) (lf 69827109511223) (lf 1144014371850010678)) (node (node (lf 14161207443) (lf 135249057988616) (lf 14161207443) (lf 14161207443)) (lf 103366625961301253300994070) (lf 17114710238) (lf 4295327760)) (node (node (lf 101716168319113) (lf 127557308973160) (lf 101716168319113) (lf 101716168319113)) (lf 1925351) (lf 3457353) (lf 109955995140140)) (node (lf 1107986675685179542) (lf 68726792429645) (lf 3473791) (lf 117654187327540))) (node (node (node (lf 13221568645) (lf 1144031961553010774) (lf 13221568645) (lf 13221568645)) (lf 1663051) (lf 136905775440055) (lf 8322023459)) (node (node (lf 5972877333) (lf 972859988789870612) (lf 5972877333) (lf 5972877333)) (lf 8120901719) (lf 3457297) (lf 6442975248)) (node (node (lf 24741897609229) (lf 15839395948) (lf 24741897609229) (lf 24741897609229)) (lf 15638241477) (lf 3277145) (lf 95661807009838)) (node (lf 8523341879) (lf 8523735087) (lf 10939760656) (lf 1144014369366474806))) (node (node (node (lf 1140924421) (lf 1507355) (lf 1140924421) (lf 1140924421)) (lf 129756332400842) (lf 66528440295513) (lf 117654187327523)) (node (node (lf 88255274378863047984037892) (lf 1062946280089419812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 680011) (lf 3457325) (lf 1144050653250650128)) (node (lf 130853696299174) (lf 16577847527) (lf 3178857) (lf 95665833639982)) (node (lf 1613893) (lf 202317723713644) (lf 6442999852) (lf 1080973869248479296))) (node (node (node (lf 24740152582149) (lf 882806691161735176) (lf 24740152582149) (lf 24740152582149)) (lf 1728659) (lf 1121530463204868280) (lf 10939760736)) (node (node (lf 127005875364007) (lf 13154779204) (lf 127005875364007) (lf 127005875364007)) (lf 17114587351) (lf 3391803) (lf 963862685677174824)) (node (lf 1387172460461703204) (lf 136905372803241) (lf 3424633) (lf 100062001020980)) (node (lf 127008023060679) (lf 16443662547) (lf 117658683621428) (lf 136347495694400)))) (node (node (node (node (lf 1597575) (lf 1117004865827766348) (lf 1597575) (lf 1597575)) (lf 128106595147913) (lf 69826975260727) (lf 112155286831139)) (node (node (lf 1237015) (lf 1441804) (lf 1237015) (lf 1237015)) (lf 119311441649815) (lf 3219847) (lf 95663954444304)) (node (node (lf 128105521160329) (lf 15839199340) (lf 128105521160329) (lf 128105521160329)) (lf 1990851) (lf 3457357) (lf 131948912050220)) (node (lf 16644513974) (lf 132507057873101) (lf 10939170832) (lf 8322285620))) (node (node (node (lf 2617434119) (lf 136347764326496) (lf 2617434119) (lf 2617434119)) (lf 15772262603) (lf 140204310323415) (lf 139648916504640)) (node (node (lf 221203) (lf 13960151060) (lf 221203) (lf 221203)) (lf 8120901705) (lf 3522835) (lf 139646432968720)) (node (node (lf 1351139264859291684) (lf 127557845188696) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 15906676901) (lf 3375457) (lf 1144009971319865390)) (node (lf 21475369022) (lf 132507192058031) (lf 92369916002344) (lf 918834387863830582))) (node (node (node (lf 110512261111943) (lf 792711608869699592) (lf 110512261111943) (lf 110512261111943)) (lf 1504253957554880526) (lf 1693419988130267224) (lf 1080981569252753494)) (node (node (lf 1026913085091496068) (lf 13959987236) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1728715) (lf 3408175) (lf 783718700582027304)) (node (lf 132503030849705) (lf 15503777959) (lf 3178861) (lf 918829987938271278)) (node (lf 13758963909) (lf 132507191877809) (lf 95668450787374) (lf 963882476215304256))) (node (node (node (lf 1140973579) (lf 12349145096) (lf 1140973579) (lf 1140973579)) (lf 14497235140) (lf 1711436586065756268) (lf 139646433230915)) (node (node (lf 1384489) (lf 14496956504) (lf 1384489) (lf 1384489)) (lf 1585320401457348696) (lf 3408193) (lf 1144006672785342504)) (node (lf 11437260579116744491030) (lf 1925227) (lf 3219847) (lf 117653516058676)) (node (lf 1035945575395639430) (lf 68727329415221) (lf 10939760692) (lf 131949717749824)))) (node (node (node (node (lf 7158066364012550996100) (lf 9372062994310682837068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 128106595131529) (lf 113038991888536552793096246) (lf 117653516083264)) (node (node (lf 5838921751) (lf 972874286065451022) (lf 5838921751) (lf 5838921751)) (lf 8191327264458147414166) (lf 3416479) (lf 136347495333904)) (node (node (lf 8560118005452542083208) (lf 936857587298123844) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7852597349) (lf 3457359) (lf 109957605818412)) (node (lf 516123) (lf 130307833233612) (lf 112161125400592) (lf 1144050653250650164))) (node (node (node (lf 10134560903) (lf 1144050653250683000) (lf 10134560903) (lf 10134560903)) (lf 59928551661581) (lf 9372063017957968363734) (lf 109964249792584)) (node (node (lf 319523) (lf 891809493309505558) (lf 319523) (lf 319523)) (lf 136903762043081) (lf 3195173) (lf 112158508154896)) (node (node (lf 61026049777679) (lf 134155988795496) (lf 61026049777679) (lf 61026049777679)) (lf 7449944167) (lf 3490145) (lf 819750798014988334)) (node (lf 565315) (lf 1144046262788374758) (lf 95668450738220) (lf 1080963973644025910))) (node (node (node (lf 900812293645844612) (lf 7969732104954111623176) (lf 900812293645844612) (lf 900812293645844612)) (lf 132505178579145) (lf 136905641238745) (lf 1144031961552699459)) (node (node (lf 56628540153895) (lf 11812519974) (lf 56628540153895) (lf 56628540153895)) (lf 8389369933) (lf 3391797) (lf 900812289283194920)) (node (lf 16107577512) (lf 108807751488355205487820840) (lf 3457393) (lf 963865986091106350)) (node (lf 13490495621) (lf 1085498367919587504) (lf 95663954616366) (lf 112158508154944))) (node (node (node (lf 11745222791) (lf 8560181037701221892104) (lf 11745222791) (lf 11745222791)) (lf 1761367) (lf 14093884496544902529118) (lf 136350381604984)) (node (node (lf 57727112224777) (lf 15839133804) (lf 57727112224777) (lf 57727112224777)) (lf 193520556802136) (lf 3522881) (lf 1144009971319816236)) (node (lf 11437512784544503480342) (lf 15906726091) (lf 3441021) (lf 8322023476)) (node (lf 57730333745223) (lf 13724918087124272316468) (lf 918834390481076278) (lf 139646433460288))))) (node (node (node (node (node (lf 1106053) (lf 109959485063240) (lf 1106053) (lf 1106053)) (lf 57730333745161) (lf 66528440377431) (lf 1080963977066709046)) (node (node (lf 149534722342920) (lf 118756383326216) (lf 149534722342920) (lf 149534722342920)) (lf 65426781003799) (lf 140204243271902) (lf 139651063988348)) (node (node (lf 101716168335497) (lf 13154844740) (lf 101716168335497) (lf 101716168335497)) (lf 1990885) (lf 3342661) (lf 8321925164)) (node (lf 101167352037526) (lf 68727060930637) (lf 3383707) (lf 1144024264971190324))) (node (node (node (lf 4630683653) (lf 1144031961552781398) (lf 4630683653) (lf 4630683653)) (lf 8560262138234951729288) (lf 140204444672215) (lf 131952334995520)) (node (node (lf 14429905047) (lf 13959806990) (lf 14429905047) (lf 14429905047)) (lf 66526963769431) (lf 3383707) (lf 109955995140112)) (node (node (lf 7181017131) (lf 118760544075846) (lf 7181017131) (lf 7181017131)) (lf 7852564549) (lf 3473751) (lf 136347495694380)) (node (lf 4362592303) (lf 8523735147) (lf 13087014928) (lf 100062001102902))) (node (node (node (lf 13355901063) (lf 1441819) (lf 13355901063) (lf 13355901063)) (lf 130306155323589) (lf 2039929) (lf 112156629106755)) (node (node (lf 1351717) (lf 9002983967960930648086) (lf 1351717) (lf 1351717)) (lf 761931) (lf 3326247) (lf 8322285584)) (node (lf 131403519221927) (lf 7986798663) (lf 3260771) (lf 95663954591790)) (node (lf 1630403) (lf 1974385) (lf 117658683621420) (lf 918844280247222336))) (node (node (node (lf 13557153931) (lf 891809492369981448) (lf 13557153931) (lf 13557153931)) (lf 5839151123) (lf 1121531563521933496) (lf 136347495694403)) (node (node (lf 100617059377319) (lf 118759605272664) (lf 100617059377319) (lf 100617059377319)) (lf 778327) (lf 3473719) (lf 1144006672785080360)) (node (lf 64324987412501) (lf 132506789388457) (lf 3277175) (lf 1116988373421981742)) (node (lf 6912925767) (lf 7986913395) (lf 100066497314868) (lf 117656066375744)))) (node (node (node (node (lf 1597573) (lf 963882478765523020) (lf 1597573) (lf 1597573)) (lf 110514274869385) (lf 66528440279127) (lf 1144014369366499382)) (node (node (lf 14094090387) (lf 11811323916) (lf 14094090387) (lf 14094090387)) (lf 103367511432038939215151126) (lf 140204243271902) (lf 6442811408)) (node (node (lf 101716705222793) (lf 1704120) (lf 101716705222793) (lf 101716705222793)) (lf 1990887) (lf 3375437) (lf 112155286831148)) (node (lf 135252212498582) (lf 68726792429613) (lf 3506559) (lf 117656066375732))) (node (node (node (lf 13221798021) (lf 1117024657037197408) (lf 13221798021) (lf 13221798021)) (lf 630859) (lf 136905775308983) (lf 10939760704)) (node (node (lf 5972860937) (lf 96768029392916) (lf 5972860937) (lf 5972860937)) (lf 66526963769417) (lf 3490065) (lf 131948912050192)) (node (node (lf 59926403964965) (lf 15973613678) (lf 59926403964965) (lf 59926403964965)) (lf 15638241445) (lf 3359067) (lf 95663954493486)) (node (lf 8523341871) (lf 140203907735787) (lf 8322048016) (lf 900819987475267638))) (node (node (node (lf 2751602697) (lf 972885277557686299) (lf 2751602697) (lf 2751602697)) (lf 129756131049668) (lf 66528306077785) (lf 117658683703382)) (node (node (lf 88255274414891845003001860) (lf 1098975077108449316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 614427) (lf 3506477) (lf 139646433460240)) (node (lf 130853696299150) (lf 16040911047) (lf 3211625) (lf 1144009971319963694)) (node (lf 97926681079912863791333380) (lf 202317723713640) (lf 131952334995500) (lf 1117002666804314176))) (node (node (node (lf 42332338626565) (lf 891813890416492552) (lf 42332338626565) (lf 42332338626565)) (lf 16309215443) (lf 1024123) (lf 8322285635)) (node (node (lf 6715398561535624495238) (lf 1062958375522631750) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1827031) (lf 3473723) (lf 1080956277062631464)) (node (lf 1387172460461703188) (lf 132506789159081) (lf 3449251) (lf 100063880069172)) (node (lf 1035945575462789314) (lf 135256306770130) (lf 6442876963) (lf 8322285632)))) (node (node (node (node (lf 1204363) (lf 112158508318796) (lf 1204363) (lf 1204363)) (lf 119311039013061) (lf 69826975162455) (lf 112155286855744)) (node (node (lf 3691175955) (lf 13960151052) (lf 3691175955) (lf 3691175955)) (lf 135804250415255) (lf 3293443) (lf 95665833492496)) (node (node (lf 6789194545579406164104) (lf 15973417070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1990819) (lf 3490125) (lf 136347495432236)) (node (lf 16644513960) (lf 132507057823949) (lf 100066497314832) (lf 139646433230900))) (node (node (node (lf 4764917767) (lf 1144050653250650208) (lf 4764917767) (lf 4764917767)) (lf 13758980235) (lf 140204310323383) (lf 139646432993344)) (node (node (lf 1237135) (lf 1507348) (lf 1237135) (lf 1237135)) (lf 12691900407449987498056) (lf 3375385) (lf 109957605818384)) (node (node (lf 1351139264859291660) (lf 130856380121176) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 16443547845) (lf 3408225) (lf 819750793988456494)) (node (lf 21475369022) (lf 140203907735727) (lf 92369916264488) (lf 9371864823832450269238))) (node (node (node (lf 110512261111941) (lf 114358336258056) (lf 110512261111941) (lf 110512261111941)) (lf 1504262754990112782) (lf 136905775554745) (lf 117658683932758)) (node (node (lf 125355399856260) (lf 127554355527716) (lf 125355399856260) (lf 125355399856260)) (lf 14899888330) (lf 3457327) (lf 92363272126504)) (node (lf 11879694504) (lf 9076870068535266164902) (lf 3285391) (lf 918829989817319470)) (node (lf 125907840344261) (lf 132507057660081) (lf 95668450885678) (lf 112156629106752))) (node (node (node (lf 1140973575) (lf 936856483759947784) (lf 1140973575) (lf 1140973575)) (lf 16376332498) (lf 1711436586065756252) (lf 139651063988320)) (node (node (lf 22542605918217) (lf 1062977067220303976) (lf 22542605918217) (lf 22542605918217)) (lf 1585320401457348696) (lf 3440961) (lf 819750793317302316)) (node (lf 11437512784544503578662) (lf 7449976939) (lf 3375485) (lf 6442975284)) (node (lf 1646665) (lf 68727597867061) (lf 139648916504628) (lf 1144046255204073536)))) (node (node (node (node (lf 1409392645) (lf 1144026463994871884) (lf 1409392645) (lf 1409392645)) (lf 119311039013001) (lf 140204444672243) (lf 6442975267)) (node (node (lf 12282159251) (lf 11812323342) (lf 12282159251) (lf 12282159251)) (lf 9076798002144061571222) (lf 3449251) (lf 8321925136)) (node (node (lf 8560118009301034123400) (lf 972891881875374148) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7047258181) (lf 3490127) (lf 112156629106732)) (node (lf 1007679) (lf 131957302001868) (lf 117658683621392) (lf 139646433460276))) (node (node (node (lf 11208302727) (lf 1071931485487063048) (lf 11208302727) (lf 11208302727)) (lf 12249052438445024641036) (lf 9372063017957968363702) (lf 109962102538312)) (node (node (lf 352291) (lf 1098975076168925206) (lf 352291) (lf 352291)) (lf 16711885001) (lf 3326245) (lf 117654187327504)) (node (node (lf 11142112669538808283150) (lf 135255500439656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7986815079) (lf 3514795) (lf 9371765740242601426990)) (node (lf 581699) (lf 9372026984762366017710) (lf 100066497314860) (lf 1116992771199860790))) (node (node (node (lf 109962438189190) (lf 90169080578056) (lf 109962438189190) (lf 109962438189190)) (lf 14027423944) (lf 136905641238713) (lf 1144031966183538774)) (node (node (lf 88859811120685952419553314) (lf 114361558679590) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1826911) (lf 3424565) (lf 918826688061112360)) (node (lf 3691421747) (lf 108807456308923179341512744) (lf 3482023) (lf 1080959575597514798)) (node (lf 15369609413) (lf 8892402629997261095088) (lf 1080959579020197934) (lf 1144026463994478656))) (node (node (node (lf 95667109314694) (lf 972891877848842248) (lf 95667109314694) (lf 95667109314694)) (lf 65426915254355) (lf 14093884496544902529086) (lf 136347764326467)) (node (node (lf 1333088032240467976) (lf 15973351534) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 843877) (lf 3547567) (lf 100059182432300)) (node (lf 101717107859607) (lf 16040943819) (lf 3473789) (lf 139646432968756)) (node (lf 57729259986953) (lf 16712114419) (lf 963870386754863158) (lf 918844281589432392))))) (node (node (node (node (node (lf 1138821) (lf 1144024264971386952) (lf 1138821) (lf 1138821)) (lf 12101460469257547055112) (lf 69827109511271) (lf 100066497888310)) (node (node (lf 149534722326536) (lf 127552476479496) (lf 149534722326536) (lf 149534722326536)) (lf 65426780905495) (lf 17114775790) (lf 92363272028176)) (node (node (lf 101716705222821) (lf 13289062470) (lf 101716705222821) (lf 101716705222821)) (lf 1876163) (lf 3162439) (lf 100059853537324)) (node (lf 135252279746726) (lf 68727060930605) (lf 3408255) (lf 112156629106740))) (node (node (node (lf 4630814725) (lf 1080981566635507798) (lf 4630814725) (lf 4630814725)) (lf 8560262142083443769480) (lf 140204444672183) (lf 136350381572160)) (node (node (lf 963870385950048390) (lf 130851414065166) (lf 963870385950048390) (lf 963870385950048390)) (lf 6510288983) (lf 3375377) (lf 112155286831120)) (node (node (lf 3154468875) (lf 1044953874765250648) (lf 3154468875) (lf 3154468875)) (lf 7852564517) (lf 3490135) (lf 8322285612)) (node (lf 8523358271) (lf 8523735143) (lf 131952334995472) (lf 1080963973643763766))) (node (node (node (lf 13356032135) (lf 13960151067) (lf 13356032135) (lf 13356032135)) (lf 1062963875027697860) (lf 66528440393833) (lf 112161125793868)) (node (node (lf 29140078370853) (lf 91270471270436) (lf 29140078370853) (lf 29140078370853)) (lf 761883) (lf 3457321) (lf 139646433230864)) (node (lf 131403519221903) (lf 7986798631) (lf 3309923) (lf 1080959575597252654)) (node (lf 1663171) (lf 62129856946281) (lf 6442811427) (lf 963880277192015936))) (node (node (node (lf 24740152582155) (lf 114361021562888) (lf 24740152582155) (lf 24740152582155)) (lf 1761491) (lf 1121531563521802424) (lf 136352529055840)) (node (node (lf 127005338443943) (lf 127555698294888) (lf 127005338443943) (lf 127005338443943)) (lf 8523604055) (lf 3506487) (lf 900812290893873192)) (node (lf 64324987297813) (lf 136904835899561) (lf 3375481) (lf 1144009971320455214)) (node (lf 5839052807) (lf 7986896947) (lf 10939269172) (lf 1144031961552699456)))) (node (node (node (node (lf 1204359) (lf 9371909871923351961676) (lf 1204359) (lf 1204359)) (lf 119311039013063) (lf 66528440148023) (lf 1144021519950659638)) (node (node (lf 3556941843) (lf 96768029392908) (lf 3556941843) (lf 3556941843)) (lf 103367511432038939215052822) (lf 3187075) (lf 139646432804880)) (node (node (lf 128105521225897) (lf 14497022040) (lf 128105521225897) (lf 128105521225897)) (lf 1892515) (lf 3391821) (lf 117653516058668)) (node (lf 136901614297257) (lf 68726792233005) (lf 3539327) (lf 131948912312372))) (node (node (node (lf 107763146489989) (lf 131949717749856) (lf 107763146489989) (lf 107763146489989)) (lf 876619) (lf 140204310421719) (lf 8322048064)) (node (node (lf 153937533648904) (lf 129754184122388) (lf 153937533648904) (lf 153937533648904)) (lf 6510288969) (lf 3522833) (lf 136347495432208)) (node (node (lf 59926403964941) (lf 16376266868) (lf 59926403964941) (lf 59926403964941)) (lf 16443613413) (lf 3391835) (lf 1116988373152989230)) (node (lf 21475369022) (lf 132507192090799) (lf 139648916504592) (lf 918834385984782390))) (node (node (node (lf 4899086345) (lf 1703963) (lf 4899086345) (lf 4899086345)) (lf 129756332400836) (lf 1693419988264583256) (lf 117654187327555)) (node (node (lf 92370051022980) (lf 11812503588) (lf 92370051022980) (lf 92370051022980)) (lf 104576584825608356753915930) (lf 3522861) (lf 92363272060968)) (node (lf 1071953480082833550) (lf 16577781959) (lf 3260777) (lf 900815589428756526)) (node (lf 11953940559313576148996) (lf 202317723697256) (lf 10939760684) (lf 109959484866624))) (node (node (node (lf 42334217707533) (lf 114361558433800) (lf 42334217707533) (lf 42334217707533)) (lf 14430134419) (lf 1040507) (lf 139646433230883)) (node (node (lf 8486285992611741450374) (lf 13288996934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 2089183) (lf 3350935) (lf 1116985074618466344)) (node (lf 1499191) (lf 136904835670185) (lf 3539321) (lf 109955995140148)) (node (lf 963880284776317062) (lf 2007157) (lf 10939531316) (lf 139646433230912)))) (node (node (node (node (lf 1335435) (lf 1144026463994642508) (lf 1335435) (lf 1335435)) (lf 114912455598217) (lf 69826975162423) (lf 117653516058659)) (node (node (lf 5838659603) (lf 1507340) (lf 5838659603) (lf 5838659603)) (lf 135804116066455) (lf 3326211) (lf 4295393296)) (node (node (lf 8560118009301034123428) (lf 16376070260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8929278100447367282850) (lf 3539277) (lf 8322023468)) (node (lf 516147) (lf 131957302051044) (lf 10939269136) (lf 131949717749812))) (node (node (node (lf 4765048839) (lf 139646433460320) (lf 4765048839) (lf 4765048839)) (lf 1053954476615417994) (lf 140204310192311) (lf 139651063988288)) (node (node (lf 14899396750) (lf 792723704437309462) (lf 14899396750) (lf 14899396750)) (lf 14564384969) (lf 3424537) (lf 1144024264971190288)) (node (node (lf 1351139264859242508) (lf 134154915053656) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 16443547813) (lf 3440993) (lf 7527091332868290822190)) (node (lf 21475369022) (lf 140203773485231) (lf 92365419733032) (lf 963870382258569270))) (node (node (node (lf 92368171745412) (lf 828752500516749320) (lf 92368171745412) (lf 92368171745412)) (lf 1504262754990080014) (lf 136905775456441) (lf 117656066375747)) (node (node (lf 1368103) (lf 101166882275366) (lf 1368103) (lf 1368103)) (lf 6510321741) (lf 3506479) (lf 92365419610152)) (node (lf 16107577518) (lf 1908841) (lf 3375473) (lf 9371864819434403758126)) (node (lf 112713432342661) (lf 132506789224625) (lf 95663954444323) (lf 1080976068271767616))) (node (node (node (lf 3154255887) (lf 936857583271591944) (lf 3154255887) (lf 3154255887)) (lf 16376283332) (lf 1711436586065690716) (lf 131952335093872)) (node (node (lf 57727112241189) (lf 15570698344) (lf 57727112241189) (lf 57727112241189)) (lf 193520556818524) (lf 3473729) (lf 95661806960684)) (node (lf 11437512784544503578646) (lf 109412288176133265261412394) (lf 3391869) (lf 131948912050228)) (node (lf 57729259987013) (lf 66528306044981) (lf 100059853537315) (lf 136347764326464)))) (node (node (node (node (lf 2483134469) (lf 1080981565830070358) (lf 2483134469) (lf 2483134469)) (lf 128107132035209) (lf 136905775538391) (lf 10939531328)) (node (node (lf 14429642899) (lf 114361558482958) (lf 14429642899) (lf 14429642899)) (lf 9076798001593970114710) (lf 3482023) (lf 100059853537296)) (node (node (lf 8560118009301034107016) (lf 1044949475913433156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7047258149) (lf 3539279) (lf 112158508154924)) (node (lf 417835) (lf 1957999) (lf 6442737680) (lf 900819985864589366))) (node (node (node (lf 13355786375) (lf 96768029392923) (lf 13355786375) (lf 13355786375)) (lf 12249124504285601153036) (lf 9372063017957968232630) (lf 109959484866627)) (node (node (lf 417827) (lf 11812388886) (lf 417827) (lf 417827)) (lf 136354006221000) (lf 3162407) (lf 117656066375696)) (node (node (lf 11142328850567594852390) (lf 135256305746036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7047274567) (lf 3539297) (lf 900815587818078254)) (node (lf 614467) (lf 1144046262788374702) (lf 4295327779) (lf 100063880413238))) (node (node (node (lf 109962438189188) (lf 7969741112153366380552) (lf 109962438189188) (lf 109962438189188)) (lf 16107839692) (lf 136905641107641) (lf 131948912312355)) (node (node (lf 88859811084653856798556166) (lf 12349390886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510338135) (lf 3359031) (lf 963862685005905960)) (node (lf 3557187603) (lf 108807751456828358694338600) (lf 3506545) (lf 1116988373153349678)) (node (lf 13758931077) (lf 1085498367919390896) (lf 1116988376039227438) (lf 117654187327552))) (node (node (node (lf 9346855575561) (lf 1044949471886901256) (lf 9346855575561) (lf 9346855575561)) (lf 65426915254343) (lf 14093884496544902398014) (lf 1144050653250650179)) (node (node (lf 1333122667058069512) (lf 16376004724) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 106994141370981130044981282) (lf 3178821) (lf 4295393324)) (node (lf 135802102669479) (lf 1941613) (lf 3506557) (lf 109957605818420)) (node (lf 57730333745221) (lf 16712114405) (lf 963870381587324982) (lf 963880277863219272))))) (node (node (node (node (node (lf 1204357) (lf 1144024264971616328) (lf 1204357) (lf 1204357)) (lf 12101532535098123534344) (lf 69827109511255) (lf 100063880175670)) (node (node (lf 82814444134824463330082835) (lf 134149546344456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103367511432038939215151174) (lf 17114775774) (lf 92365419511824)) (node (node (lf 97318121808009) (lf 118761215950936) (lf 97318121808009) (lf 97318121808009)) (lf 1876131) (lf 3342663) (lf 100062001020972)) (node (lf 135252279746710) (lf 62129722466349) (lf 3441023) (lf 112158508154932))) (node (node (node (lf 11074084997) (lf 1117010363654537302) (lf 11074084997) (lf 11074084997)) (lf 8560262142083443753096) (lf 136905775440087) (lf 136347495456832)) (node (node (lf 1543675913) (lf 96767089754132) (lf 1543675913) (lf 1543675913)) (lf 5973401673) (lf 3440913) (lf 117653516058640)) (node (node (lf 7181033515) (lf 14497218648) (lf 7181033515) (lf 7181033515)) (lf 6778560549) (lf 3539287) (lf 139646433230892)) (node (lf 4228309039) (lf 7449927727) (lf 136350381572112) (lf 100063880151094))) (node (node (node (lf 1122313) (lf 130854232637467) (lf 1122313) (lf 1122313)) (lf 114362968260804) (lf 66528440393817) (lf 112158508154947)) (node (node (lf 55528894341157) (lf 101166882258980) (lf 55528894341157) (lf 55528894341157)) (lf 778315) (lf 3391789) (lf 1144046255204073488)) (node (lf 96768768655502) (lf 6912794663) (lf 3342691) (lf 1116988373153087534)) (node (lf 1728707) (lf 1657386792662171752) (lf 10939531308) (lf 109957605818432))) (node (node (node (lf 42332338626571) (lf 11812274184) (lf 42332338626571) (lf 42332338626571)) (lf 1990867) (lf 1121531562716496056) (lf 8322285603)) (node (node (lf 100617059360903) (lf 1507504) (lf 100617059360903) (lf 100617059360903)) (lf 1040479) (lf 3359035) (lf 918826689403387944)) (node (lf 1387137825643986964) (lf 136905372803273) (lf 3408249) (lf 100059853537332)) (node (lf 98531217821732469624815622) (lf 16577896691) (lf 4496818228) (lf 131948912312384)))) (node (node (node (node (lf 1335431) (lf 1080976068271931468) (lf 1335431) (lf 1335431)) (lf 114912455614601) (lf 69826975260759) (lf 109955995164736)) (node (node (lf 3556941829) (lf 134152230699020) (lf 3556941829) (lf 3556941829)) (lf 103367511432038389123694614) (lf 3195139) (lf 95661806960656)) (node (node (lf 128104984289417) (lf 15570763880) (lf 128104984289417) (lf 128104984289417)) (lf 1925283) (lf 3440973) (lf 6442975276)) (node (lf 12416630952) (lf 110016824881924623630630988) (lf 10939105296) (lf 136347495694388))) (node (node (node (lf 2617368583) (lf 1144046255204073568) (lf 2617368583) (lf 2617368583)) (lf 614411) (lf 140204310421687) (lf 13087244352)) (node (node (lf 153937533632520) (lf 1441812) (lf 153937533632520) (lf 153937533632520)) (lf 8120967257) (lf 3391763) (lf 8322023440)) (node (node (lf 59926403915789) (lf 16510484598) (lf 59926403915789) (lf 59926403915789)) (lf 15906676933) (lf 3318163) (lf 95665833541678)) (node (lf 21475369022) (lf 140203907735783) (lf 92363272028195) (lf 9150503894947532996662))) (node (node (node (lf 4899282953) (lf 1071984262045827099) (lf 4899282953) (lf 4899282953)) (lf 1504262754990112838) (lf 1693419988264484952) (lf 117660831187030)) (node (node (lf 125355601207458) (lf 12349374500) (lf 125355601207458) (lf 125355601207458)) (lf 1827027) (lf 3359023) (lf 92365419544616)) (node (lf 130853629116558) (lf 16577781927) (lf 3391851) (lf 900815591307804718)) (node (lf 11953940561512599404548) (lf 132507192107185) (lf 139648916504620) (lf 1144024264971190336))) (node (node (node (lf 1171471) (lf 972878683709308936) (lf 1171471) (lf 1171471)) (lf 134154915823812) (lf 1007723) (lf 139648916504672)) (node (node (lf 8486322024707295297670) (lf 1704112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1585320401457348696) (lf 3375425) (lf 92367299018792)) (node (lf 65424633159703) (lf 9150634525732254580904) (lf 3187075) (lf 112155286831156)) (node (lf 1035937878814244998) (lf 66528306159669) (lf 6442999860) (lf 1117024657037197376)))) (node (node (node (node (lf 1335443) (lf 1117004866096398412) (lf 1335443) (lf 1335443)) (lf 119310502109321) (lf 69826975031351) (lf 117658683621440)) (node (node (lf 5838659591) (lf 114361021612046) (lf 5838659591) (lf 5838659591)) (lf 9076798002144061571270) (lf 3350935) (lf 6442876944)) (node (node (lf 8560081976655523119240) (lf 16510287990) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7315726437) (lf 3359055) (lf 139646432968748)) (node (lf 516139) (lf 131957302051020) (lf 4496818192) (lf 136347764326452))) (node (node (node (lf 9597689991) (lf 1144046255204171888) (lf 9597689991) (lf 9597689991)) (lf 1679437) (lf 135805189939383) (lf 109957605818435)) (node (node (lf 303139) (lf 7969732112650693017622) (lf 303139) (lf 303139)) (lf 16711885015) (lf 3178789) (lf 112156629106704)) (node (node (lf 1433647) (lf 135254426697816) (lf 1433647) (lf 1433647)) (lf 15369543845) (lf 3473761) (lf 819750796135940142)) (node (lf 2621505) (lf 140203773452463) (lf 92369916493864) (lf 963870384137617462))) (node (node (node (lf 109960357789828) (lf 7305649318299359805448) (lf 109960357789828) (lf 109960357789828)) (lf 12322920488879004368910) (lf 136905775325369) (lf 117660831416406)) (node (node (lf 30239724216359) (lf 1044931881714122790) (lf 30239724216359) (lf 30239724216359)) (lf 8389402717) (lf 3522863) (lf 819747497601056808)) (node (lf 131953275027624) (lf 108807751488355205487820872) (lf 3408241) (lf 963865984212058158)) (node (lf 15369576645) (lf 1085498367919587536) (lf 95668451147822) (lf 1117004865827602496))) (node (node (node (lf 11745222795) (lf 7969885227341442498568) (lf 11745222795) (lf 11745222795)) (lf 16376332484) (lf 14020088513050675347548) (lf 1144046257687216240)) (node (node (lf 57727112241161) (lf 1099008063262589036) (lf 57727112241161) (lf 57727112241161)) (lf 193520556818520) (lf 3506497) (lf 95663954444332)) (node (lf 11437512780695877238806) (lf 16040960235) (lf 3416479) (lf 136347495432244)) (node (lf 40136939708425) (lf 68727329300533) (lf 100066497396790) (lf 1144050653250650176)))) (node (node (node (node (lf 4630618117) (lf 1117010363385905238) (lf 4630618117) (lf 4630618117)) (lf 128107668906121) (lf 136905775538359) (lf 6442999872)) (node (node (lf 12282159239) (lf 1098979473678565390) (lf 12282159239) (lf 12282159239)) (lf 1777753) (lf 3514795) (lf 100062001020944)) (node (node (lf 3154485291) (lf 118760409858116) (lf 3154485291) (lf 3154485291)) (lf 7315693637) (lf 3359063) (lf 117654187327532)) (node (lf 11585104751532353863706) (lf 8523751535) (lf 10939531280) (lf 918834384642506806))) (node (node (node (lf 13355835527) (lf 96768030105636) (lf 13355835527) (lf 13355835527)) (lf 114912724082885) (lf 9150697582724241866934) (lf 963882481382768716)) (node (node (lf 1351843) (lf 114361558548502) (lf 1351843) (lf 1351843)) (lf 778333) (lf 3211559) (lf 131948912312336)) (node (lf 11142328850567594852366) (lf 7047274535) (lf 3162467) (lf 918829986595995694)) (node (lf 680003) (lf 1144046262788341934) (lf 10939269164) (lf 1144014369366736950))) (node (node (node (lf 1006739467) (lf 91268592222216) (lf 1006739467) (lf 1006739467)) (lf 16107839688) (lf 136904835801273) (lf 131948912312387)) (node (node (lf 88859811120682653817520134) (lf 127554489745446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 794719) (lf 3408183) (lf 92365419708456)) (node (lf 7717953587) (lf 108807751488355205487591464) (lf 3277173) (lf 95665833902126)) (node (lf 1630279) (lf 1085498367650955440) (lf 95668451377198) (lf 1080981565829988416))) (node (node (node (lf 1224988445433233416) (lf 1098992667415445512) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 48934106488855) (lf 14093884496544365527102) (lf 139648916504700)) (node (node (lf 101716705222823) (lf 16510222454) (lf 101716705222823) (lf 101716705222823)) (lf 1892581) (lf 3195205) (lf 6442876972)) (node (lf 135802102669463) (lf 68726792478797) (lf 3539325) (lf 1080973869248479284)) (node (lf 48933166948361) (lf 136355885498596) (lf 100066497658934) (lf 963880279742267464))))))
set_option maxRecDepth 524288 in
private def p16400 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xea406445838352160a4f2c4ad0a79278e0a889e29243097c12641f7923a21f40fb892093c7038c0a649e185b2158c06549df866a034a4eec42305d2121a295c2d5093214aa4edc0e3031112261d9848893b30ea409f49d7835e24fc23e414b829603fc0a749518752254424049d585ae13ea4e9c11f1325135e09f84d704a5274616c8474939f233447c80cf8662033a4e6c425090d160e17085829397047c09940cb871a0b6406549c9928e26c24e3c2d90a550e6e1d9839a938b06540b549c3845608f22c0c39f05ce16024e0c00109d126be17289ae937f069423e48a5875222924d8c2e7136126f62bb828a9377077c14b49b992b611ca4dbc1af0a7e11d24b3c96702e9252e0ba894b08f926d6134808a936712842b649b1873e11fa4d7c40708f926b61328298935708ac12949a98a360bba2c0c58108fd269e15182f6934b0d340f549a3875211fa28cc47f0a32094a4cec44d12fb126c2c3497b882e11f24b7c09902e9258e0d48583881211f226bc4d70a3915de292858a89db13b42be456b866a033a2b1c57b0a2208f2195c0e3028d03b619580ce819b033c06682ff000603b22adc04312e903761a380dc833f04fc269819e864f00fc4ce4181864e06022a9c4f103610c6e18d80568a0f141c0f343378436016a068c33701a1153e01380cc830300940774033806606022a3c2f3095e14ca1b0c34b12e50d7e014803d00ad0bee1b082fb06bd15162a483568a8700f44ba453b85da02d2031c23300c514e600084c08a5f11141ac452d88d20f9c233433d867a008a283c507098603720e5c1b9039514ae235897a88ef0b944be40cb88d611da05bc0b70195073e0dc81ce81c302e407041e78376079a06ec0b901b9036e05c80da88f711b423d448188da120223ec46d08f911e6236847889f711ac4b1447388d611ca23ac46b08e911fe236847e810f13ec04344ad89f612b228dc53b0a71144e29d851a89db14ec289444189da1102000c52f000114462ad85108a13156c28444c58ab61312254c55b0951136e2b584da86eb15dc1ba44af8aee12ba24ac5770929124e2bb84928a1b15dc28642cd8b060b3226ec58309b913ae2a9856286eb153c1ba42fd8a8e0bf2274c54505f912c62a182fc859b14ac16644af8a5a0b320cfc4eb033d1256274819e810f12c40434493895e021a000c4930001110624a800083df070c0f74321817e110200ec321003907b602181ec81db03040764235838a08d2069c0bf01a5033e05f80ce81a302fc06840eb818203aa066c0bf01990116022896e93430cfc011c1fd0045267e01e8952933b0d2c4a944c389da130a0e5c01f00da072a4c4c03700ad259602a831b800a01ea13fc0a5000e01520e6c2e90915008e011898912ca06e418d81cc830306ec13f40ef8372073206fc0b901bd010602080c1030203ba13fc27f03cd266e26182fd09da151a280c2e10a01139e2c184e7033d10e61f3843886530864194499982fe02922b8c41b062915062b8854105f90ca6194836e84fb06ec1a1827d03cd265e085805a864706e419181cc86a301141a8499584ca0a6a242c0b9067e00c406f41eb838607aa0f7c03f03dd0e6e2128484872f0e6c1808396932711ac16c806d12f60e3409984c98af6156c26444cd89f613324a7c11f027d110619b80d2887b0f9c1ff433387ce0ccc1ff40c9827e11b44a7401d816e007409780c8869f10f4185844081df0d3c0774991870624a24c7c2eb052d26360ba894b8b0e13862b584e087d7099c1f54575801e0c522afc5530abd15be235894a893315d424c853305e515a62bc844d0937126c2b445058ade14124c5c03900ad11c6235847087d30fa41694989863607f41ae498785da12224c2c54d05e5260e0e8824693030ba421a848692ff068c0d9497d88da101c23c497b871a11d24bcc2d712ef0b74495c2f50a9b06cc248c5390a7613da02ec39f1255016e02e800300b5123e0008491091d07c602181f08a030bd423f84bb928e14c225ac535052b15ac25a41f183860a541a681f083db070c0f644b984ca0b4a148c52f0a01055e1ea8156841b15c425c41ed852208340f64497892e12ea294c54d0aa614a24bac1c303d9254e0e181ee86a3070c1a8451992a614621a8c35103dd25ce0e181f092e325ac17a496f81820d44077496d84ca09d228bc5830a2d13fe2b884fe8a3f160c28f449d893a1462263c577098d25ae4a4853292d3259c14745258a761492290c49b0a41259e292853b09c9259627f85710a95258e1f9847286ef0ddc1ca4581879216042c1855492c30f242acc49d0ab1257e23682e7073e11e24a1c46d073e250a251c4a309ba05d24aec1a1096d256e29f81ae895713dc040849f893e12aa26cc57709b125660e281c705a5255e0e1834b008607ba4aac3850265251623583f3035e11c429fc94909e112f62358385079215542ab84a30932145c2ba8475057e251225bc15b02e9055e0868156877f12dc1dec56f09790c261de8309077d13e60d784a1894213e226bc4a109ad1236246853f05f9253e4a7847e92a7156c2c44951827e253e2c484d38ab6134a267c583099d2536132827292970f2423a8557129315dc2ba49478b0616024a2c2c304a5250e0d282e708fe25060d9893f8b02160c27742f985be0bd217bc2f9057e0bda0dac1a10369) (q (ReplayFast.packedGroup 6 0x126c254816908c629c4037815101c6030c546497d82a20b9c3f483f307b20f841ce83b112fa09643e984ed0e1d25f63f487c7056225f420084070fba0bac0518a7103de27d24bec44d12fa11e22c2c2e70fd20fcc2c2837d08e215cc4a38ac708fd161617383d9073a11fc2c285870b12252424d849d08e6118c1618a7100de094a19ac4cb0fd21dcc3f583f301c6054448a83351579146608f8a8489971d0c56087ed0e861dcc3f487eb07e601d41d482e7134616144a4847305861462198c07d1516034e1b4818d02a2038c08d8115004e277c069846906620f8410d898b0305032e3a1870f023e032a24fc7430e1e047c53140cb80da284406584cb07da127c23482bb14be0212531c25914be298c4ec484788da01d41d48847033d02be15880ae951b2a54041458187e611c22abc04d0f5515561d489aa830706340c144bd898e12540b0813080fb1fac3b987e70fda1c3c1c2807d0fd20fcc238857b0ab22b12231ca8d0fd101f63f587e70e1e0e143f68aa105ce16041cf818d032e12f41e485550aae251c263894908f22554238840100fa0fb42318871021e239a0c2c18d0309092e1258ad904910036009800d00f52b462118ad095b3074412f4a95808e045a4e1c37d13852a4e0ad81689523069454a498d83522a4420b809913190ee6186830f07722a4a548c2e515212a3654687dd15af101c2264ad5817e030408a4ad387520e7c3ad4abb81322aea568c2b713292b3e0dd8538903b20bc4bd881c959b06840d287be895712ac0db4acb825a139a564c77312861e32563c39d029110ee1f3843a958b0e7c1e44ac3800601ea560c1a303561fb229cc0350a72037255fc12b02d10cd61f383ff06c60cd408a4abd93b602cc1954abb8352105c4c6897a95730e144e74ab78802119a523c259148d27e654c82d1130525764fc895c956b0ff41fd8a3095670bfc1ff4ab1835226c2557c3fd06292ab60e381c104dd2aae4d887208f6b2aac3da87be95572aac419840d10452aae2048417103d2a863d187ed15421f9a554c1a5136128c61da8a30869f0d3c48b4a55912a29544504aa7809a020a552c24b05a209d2444c40711112a8e160828a954306a42c04a9f825611c254ec1a505ce06c449f89629537099454cc1d104e12a5e27687d2952b250423f4a9381820522548c4170901027e13282b503a209ba04dc09f0136006252dca5b01592a3e51a8056951b1fa415487dc92df10344b745778aee0a1a545c7430e1e03243f644c9938e132409a4a89950a1f4a543c54503592a160d5807507520b9c11584d6826b01b41c6813495070cc41bb4555870a15541e44a81834a06ca53fc04b015d29f60d589a294f70adc4a64a7985d602d253bc2e30a2e147c53ac25305920a2a539c46d08d620d24ecc1ab00ea2762065c0cb09922842538c2eb014602d24b0c961036d29be176895894db0b9c28c496192c213d2535c86711b203cc46647bb80ea02023dac7bb080e1ed2534c1f510e928d601c8a3494cf219c532c8af014e22f2442c88510bd298e26a849f145929860d589ae92cb00dc4b24a5f809a1f1a52ec039014909fe01c827e94b705d426e84b294b3024405a454589ea12a45164415834a06cc2778947134510462088415091a1512442c85b01ea2212245c4350915295e448807d1135295603e887093970edc2454179930e0eac0bc45539396131c2a94a53873a100424149a385ce268a528c2bf08f9293e168824a947b28f40414a4d8802121a522c1e104a101e603c8a4489db271c2768a28949707444f94a4980f614ea523c1d1049928a616c838d145128ce03a825289a704fc26984f50359088e1118a330449291603b8018901f203c4c987209487092c1098248948301bc0414a3f8846073250dc1d1143609ba51ec49f09ed28ee0258a2c81d7068c0754a39836e13d42548a378096020a1e7c3cf130d03ae0d08736807700ec0754a35806e14ea122c1d1048928ce0e9825c89070bb42414a31876e0c52517ca1508e928b603a8082945709744c84a2980da270a508c38d1421289e036808094330aec50c495b8342256a512ca1f0791288e1b5815107b528862128486943b28744c34a1f873a261a50ec39d1439264e4e389930afe065c27c4a1d80ea04fa50dc2d1048927461c189d09433074413b4a17857611a250ac57f142712840db4429809602b220fc41f08520c52508c06d0265283e03689ea8a030eb41d8831488df11b428040b7864a02da064c2e70191021e058808686eb11bc1ba44938162124a4bdc1a912f5037601a80dc81a3256c238402b80560342190c02b0641283616a82f48307038c0c1497b85ca25ea505c2e5034a101c4eb4a0985c20bca503c3b3130d281615282f68ae30bcc25dc4bb08f9121e1768486884310842b8417985da261c24383af0ae105de0bc819502ed280e15882af05521ff205bc165016d15d60088574940325c423a49ff88ba0af21dfc3bf0039254e1d8895287230e441c98314865b0cbc196826e93fb0b5c4db435385d610ac051829a83d30d9c21381e9076203941a949fb834205c44fcc1b109c213ca1bdc37b05a527de04e80a1003127d6132829c93e7099415a827093e30b544e149ef85c2160c4f6c4bb05e527ae02580848193047c03a80c893d30b7417087e493cf127429140c98356) (ReplayFast.packedGroup 6 0x41651089dd0149022603e82ed130e121c0aa8145016a0224082810b82fe0642082c07d02aa261c0a28a5500fa055424382ed130e051405a81f1028604dc0788107020a0ddc46788dd112a241448883bf01b90416087807d090e0bb44c38145016a07c40a1813701e20d241818105087e09e4149890d11422374487890503f200bc19f8506820b01f41768987028a02d44858307060a097c12e805300c6026a044c07d02aa121c1768987028a02d40f88091076a0d242008a2113ba25640cf836501120414085845708a6088c12f88d103a6072c2ab41d390fa214c43a887b10fe05940fc877c8397013452f81630ef9067e20d84210aea005c052408980fa0bb44c38155028a02d451089dd14aa2974003836500fa0bb44c38155028a02d451089dd08860ed40a180f1146a015c52e801301120b4c11a81d31216086c46e8903121e22cc4d0890c82c706844ae4005800a2b0a0a0c2e700ea155209cc0c50dbd031e4a0897a80fb031c03e81590f261bc439380c5105e2ae441a4133831e239a091c19311cd04861758994818f2b2403e80c7034a06cc27884ef128e056423681211556210c09186ef018a23344e788910ad604b447e88af02c61252091c949070a273c2388165115d04860ac86eb0e4220b4062880f119a032e2b580cf06422a92063c77300fa1b7c0ac87e70e1e03144e783850fd501f607880cb00fa031c3c9882f106606dc27889490e4e20d41c28580820304e446c40c781e2031a07fc19111cd039609080650265031e06380cb036e13bc4a380ff1552210c0db84f1129213642778947034a11b43c6865f105a20ac39084fb128a0afc1c0838b01ca258c4df847f0f72101456983a901c6065446c40ff818e032c0db84ef128e06944d88155026e06dc278894909b213bc4a381a508da1e3432e865f105a20ac390894509f60e2c1c082bf058a258c4df80e50f7210140cf80e3045e0654085810d0a96237c42f804d06b5032e06380cb105e1e4c338866d14e620d40db84ef09e213d44a4855913a220540808acd0f7e056c07f884309ce1c9c1c2812311f211c41fb83f111de0f341e4825f04860ce40f988e9112213a414881ca81ff032c3c981010f7e056c0638acd106a20bc0db84f1129213bc539815501fe1c9c1c2847508e20b141fb83f109ce048c06381b709ea156425486710cda110c1e683c906720e742a0814f0a9601bc553835c8203032c0638793106a20bc0db84f11292274427a8559098e19c40b6818d11ce040409b80ff11ba1c9c1c2847112220fdc1f8814101b6065425f8371024613fc1ca8955065e01a40e7890282830cfc1a083c682030634417876106120e8448940cb818e09ac06581a5020205040a5c1b7139213ba0a0c7b9036a13bc4a3881d056e052c4734101818e032c1358943059503fe0a080ff02022952165c1b709de251c3dc881d056e1e340ad81b709de0bac165833482970bac13281a505ce11fc4df839d08020a6c059814a866b0bac1328947034a0b9c23f89bf073a10040a780b305350b2e06a814114b227ea135c0cb031a031c0cfc94301c623740b681a508da1e3441681b109de13c44a3819f026e036c25f894909b2197c05c88490e4208bc23883f707e212f40918194845f0e2c1c080e50a81067e1a0834508f5065605c899b01b503960af83f1157e139a065c0c7034a06dc27789471362251c0d289a30eb5031e0ca80c70f461fb43f484090ee61fac1f98191122e245421d83e71565031e03e819506d21dcc3d1815b0fda06a43f580c701960e741d8898d0fba0adc072822f0c3a18840cf839107f61182072c77302b60e744c687dd056e05441b481a901ca08be3e9870f04560b9c1c68a2900da142c4f0894707da12040bac40108c103961f0825914be1c3c3b9815b073a26343ee81370c3a188430f861b05d60394200846108c609ac165829b0086254a072c2e7035212042c3858909c212a424e817502e6024404980b500de094c03f8255045e01a429c40cb8f460da40a883df07b20df43f5870f01961f7415b80e50fa608ac03689e106630fb453d40e586d205441ef83d90c3a1884120819f08c2054417583e9072203940a4419f883a0cd2065c77302b606a420b809902ea137c2868a290fa609643e38a5f0661031e03e819501961e8c3f6819f018d0b2e20e826b052d067e3b987a302b61fb41ce8743035211b4387811f00ea0b9c0cf82cb09ad031e1b480c706c60f7a1bac3ed08c1031e3a1877306d2110c30f861b0786042c082870f06c60f5c1be811f02b606a4236807507520b9c4ec819f10762104427895109a20b2c02680c706ea10421b1c7430e1e047c24f8a8881971dcc06583690f46056c3f6861d0c420d8c1ce898d0fba0adc296846908c70ff4280436381961fb43d183690fd605441ec83df06c61f4c1be870f00da1f4c12d822b13c20fb450b43638ee6056c30e862104b21f1c52f83310fba0adc233852d066b109c1c843318352105c04c82a714b5032e3f683690e861c3c08f87730fd61e8c0ad81a908da032c3e9849f06620e7403a8845033d0cc63b9815b0352211a0cac07d06620cd426587ed0ee61fa43f583f301c606541b1836b02221f1c52f888705620ffc44183e713fe028c0c5419581c605443b987e907e616140ca897d06fa11c42bc857b09b6))) (q (q (ReplayFast.packedGroup 6 0x85411183e080fb0c3c1868307072a0ee403e88f5036e23e41dd84f111f625241e285750ce9040608980b7031a003c00b810105da16e453d80a5016a121430d8987073a11ec30185bb0c0a17ec1c282a5077d11ee1878307072a02fc0d0815b035a13bc23d85c312f21732242c5e30be217a40d0897888f7121423d8165107e20f44468acb119116e62f68a7b0bfe003c00b80bf014a192c04c88a7116a059445d4101822602dc0c685cb022602dc0c685cf034a176c0d88a7b09de13c44a38949065e040420b85b88b9f173c30445db822602dc0c681a5036213bc4a385db12f6181415283e88bb702dc0d884f1129229ec32985c313fa127c1be86250ca1172e2f685ff0cde056c55d8a7b0c9504062dd8605138e04042fc45b98ca618fc4e385c282030c3c18380c10012003c05f8101072a0da408b805704b20aec0e884111305040631283b900fa0c3c18683bb0182003c00a85db0b9601ec080849f0b7118960608009001e02fc1b4811700ae17ce12282bb03a210422e7c66f0cfe10f60da821d85ae0872106c44d136606da05bc0b70322044a05bc0b70bca189418383130c560ffc1f988fc816f044c05b820d0879121632788f6887b10f432e447b9156222c09788ac887b0c1c18980bf119a0ffc45788fd02ca18d42f884850be508360078015090e05fc52440b78cba03c418680c1001e04dc195814901660e740c5840108f610d44b980c111da236406e84bf041a02fc466843d11fa02dc457447b8b9e06dc27784f7128e146c23d81a50cde19fc15782d7097511ee23d85f3060e0c4c05f83ff0cc219fa2e7c5cf034a06dc49f847a8ccb0b9c548466187e6193c4a2465d8cf2198432dc2d70caf06dc10ec4f70a360be2089c11315aa00240078057043a23822e5c5cb0b490aae15589ee848b0964122464f911e04bc4654639817e233231ac6610bda0fcc33445db8cfe250c33a45cb8b9619dc06485da8c5f105c25b462180ae045a30dc00f002a281c03d460d852e0a6420080911295168e1748ad0887b0c1c21e4491892206da057c04d015d161e36086c508121a7a2c2c8bf1162029c436425585c6078412a457189ea06da2aac9e501050a6e15282f284db09b404e829a885b10c421682da89231244179452f94ba001c4c543e787e60f9a280c01b0b3d091e01f897483ab093419088d081df0754123400b801603ba04dc00b0135107e0058a308723002c55a4079801601e20bcc00b02f10d8e0058500862b002c20f4311801627da182c00b07210b6e00583148033002c00c41f986760c6429741c785ae0b842aa41c383f213c20e0c351022d002e00581c1053e2ab40e383ed0385071e182831107fd070e537858503820a7c0e181c7054a0b6c341865705c206940d884ef128e26fc200898e85b729bc2c281c1053e0b5c239857d0afe146c25081b505ea0b6c170857106c618322c2c1c1053e29bc31a8aad05c218bc1f682d712e211ca0e0c3030c5e0b5c25d8533129207022c0c2d71309040644d810111f507060e081c705ae11cc1f682748aeb0b5c23940f9910a03cc07c88de8a9b1534463457185c20b7432d45698456155e0d583a900ea29b22aac49908e9153646a80f511c914e616a852d85960bd2283c1a908dd138612e8928877f0efc17b445994ee14c21a0c18d13b507ee0fd887284030bc42888536838b0e74129401180da1eea005c305062207040e3834104ea0ffc0e281c30022002c0e082bb08ba18e402b8200838b002c00881c500ae0c1418881c1038e0d0415d84e0838b168c1a081c5038607040e382bb056e09d431c864f08b201340f08878838b19940e281c705a6188417582ed0c9e282c33944e187fe09d21a0c1c1038e09c2100c34103f6080448044df87a2261a0e9c1d30af9134617482d286c7070c0e383628997080453444bb85be0bca24fc38505ae11d2242c2af07d111a605c8ace82df02e41f1816f05fa119e26180e088c70b5c196443f862e0f141ac443b87060dc21f4c1a505ae0fa2215c38506e110860d282e513ad106e12f892688230b44137433585c20cd2068c38501a110160ad8aba87d3153450443e78ad211ca1e6c385136d0f1e17c83bf8792156429b43b1855e0bda1ccc1b106ef074c27b42a385ba0a8c17940b7804202da1b8c2d714010d960d4873286c710ac14b435d834a068c0d0873a8693271c344434190d207d4435433d85a209ca19ac4bb05e90cbe17089be865b0b840d2892a86070bdc165c491036d089615d822485270134056426b8402246a121c2e105e908d60d289b8845f0b842b84113817e044a111c307061e0e6210bc32d0731044e0608112841f235443080f711c9081616b82d50fb1035e06b88da83f325244e341d38a360bda0e5c2af089d067e156817d809a08120a2ca3d036d050e16e828682670e344f040ef87f62aba054caa309f5022601580cf0499006e03e80890036048c5108132803701f404484870286239c0c8817d02da26040bf88d9112222bc00d80a911ea044453340a9917a22bc0788485097e13fc53280a910ce23c408482bd119a07cc10b831d01de23a20a1c08900fa121c0a188bd115e02a4473845711e1050e059808901e201f42218a2113ba295c4578867146a2974477800700ae0db410d820f042a23d447888ed067a23a2044c08902b1) (ReplayFast.packedGroup 6 0x252428486630b4217bc27d828f149605f431b420186de0804335821906de08041ff40bf817e0ba41328019090602d4090829d056a0c9a1ffc6810c5a0ffc4c0860687ff06841cc43e3856a09ca10cc14306de1954100c3e30402189c16b85e7043213ea100c20107c719c4331861f0bde0fcc0db866309e6126c1c8ca4d08990dbe0a1836f0722277430c439187220ebe4ee8654872308044ee864c86f7120c13282b7052e0dec1a5800886df1a04338863304030b7c1004363875e28fa192c1bb037a0c3616f825085b701b42e4428f85ae0b64321420185ae066a0a1c28f05b60b7410081430b2e184c2f3862d08d60b5c0898627037206fc0dd81bd05e6151c29b8509033e183c0e882bb1095044e16b811309f5050e100836305ae026404882dd037e06ec0de85ab0c8e181c1b7867b061a1a0424389870a7610041ce806f064a050a1b7c1b90376288434081a5036213d4284819f0c7a074415d891e86c70b740cd420185ba08041b182d509210d8e2cb806d0b81066e0df81bd130a06640cd8546840306e40de82d504010b6e14782dd037606fc14485210a6a0bda147c28f0ce216841b1801a851f0dbc33182e5037e06ec30f85a10bde069414781b10c0213bc4a3851f137e0a242008091034a06c427a84c509de251c53e85d9068216d4025818b0b92035416d436f861a187a147c2e50352105c04c828f02b6259a100c20104750d8e4c3839d090e10040df81bb037a281c2ec82e3050e148c24e825700ea16821a3c23100290ca61438a53049d0c964f3825686470774007431588020a1a0bec1b9037605f2189c401062302640b141d983b227ca187c0a3086a0482186c1a5037e06ec17284070aee26ba183c3ed08ea0df450d428f837e06ec20b828e860b0fb404f42db818a03ea148c2eb135909f603a81a305be13e4495424384a60b0c178421f806a02d210cc3ff0af9084604284a90ae1079e1578302830705e4161855683030d9c12c822682f306ac1d4846e8237068c495410585aa090a004c00903050306004811a817f0024216400b8012002a04dc009013501e6004841e80b300241c84035801201e2019c00902f1008e00483628043002418a401980120c4200bc0090609005600482da801f0064004c02301e200540608009001e02fc45788cd090a239c5358021002e110c22d845511fa23fc0b2832507c60fe42b0829100b207cc10c832311d1005e01180c1002a02fc53588e7090a236446680f1061a0c1c007801706de0ca40f9821f042223a447888ed030200d41a384fd0a0a00cc0f3827d117a09e44cc88fe8047005401185b10b66196c2db40f9870a0b5c2b740f391ba233c079887081eb243c46e80f5119d015607c8885118a03dc4694015861e140400a83130b5a0b9c54084f70a36167c16b82f4802b1404189830f002a196c33740158012003c00a810502a2015418780c11502069417384ef09ee251c28d89bf08fe0ee4200839d0b66053c02580b310e2062c0c745018c3a0c3c00a81050b7e05442d885950012003c05f82d7077214cc29b8949095211d402a804b08bb27ac097885a862700545038104861f00540828a070cfe19a400a81050c5606940d684ef128e05442db85a901820b8423f839d029e01bc51c41058a02041431582df036e13dc28d8a0d05ee2814322829f055a194c54d863a820b041428086230b7e042e16f842a820b196c2804015820a174c0828595020a003c00a815500f60c3c03a898707a2228a082c10b020a196c2ef410b820a042c32d85cc8217068c0d984ef099e047c20a810b0cb60412085c5a9143a19fa082c6690bae25fc27784cf0b8e047c0d1859f001e005403d845d019219bc29d813f073a0c4c24181050215117e0d1845e843b08740d943ff8a360ee2189c307001e0c4c00a858f05da01ec05a810507fe166422e8635113d166616b83b905be14cc4958949034615d42e883f30bb9164e0d1859187e626e2082c00f002e04122c7c5e10cde0f0610e897e861f18c4187830d001e00542e983c100f601d445243e780de05120c1c00b14f500ae0158276823701dc04d8182822b0da40a8811b004e04520bdc54b087d029616b83e68007001c00180a4811705ec045443f867210fa136c2eb04d9154e0d185528a3b0b8c52244f983460afc161825309f21472242c0c10c72236407a88f488f7056c0b5445f85be24aa22ec0750bad0f161fb83f105f90eee526820c87730b5c17c439592b611ca089c96b054501f615789ee8047008c03e8113060e0c4c1ff859507da06342c9859f034206c427889490aea16a203ec0230b3e0e5403e8023022603042d482af05ae06442c884fb07ce15f4200851b03160a8c051859a872b01f401185a6844725244ea410185ae0bca05bc2e108fd01f6089818d004616542c785930b3e06842d482d713fa0f341be838d0b4a18942cc4023822602dc011861d00fa17940c6861d044617dc0078017017e29ec30b80a501320a9408042238182002400780bf08be0aec31041019152230c0b288b680fb17940c685f702b60304004800f017e114c22d845d090e045c318805705c206a4202861705d627cc132820b0c19008e08980b7088603c40608009001e02fc080845308b6117408b805707da121c03e8223115e23c447a88ff11d20cec011422383a2)) (q (ReplayFast.packedGroup 6 0x79c40b41d984ca0ae414b820904e1062616f81b881d31fe43a5871713a61f6a02bc2b51329010616f89aa807b12d4149403981d210dc0c4401384ca00e40098056807300a41384013807200f44d6400d80820a62003c013000e00340ec40f7921e21c407b88dc86370d4414b4037806e0c6a101c2d705aa1d4a0fec20303fa21ca0e6c00b03990f9617484888087099414b80431329073615b842308c20d9c0e643e380de0a440ef830c879b0e744d543c584ca0ec615b8352839b0adc13282e90846168c0e68957052d005615b8121056e109c00a43af9356294c226436593e60ccc1b7434d856e0a4210dc55505ed084e44088ef132e242a0fdc21b042600b20fbc1f7099607ec48c4343834a06ac1b2433d8322242a137c2f713ca021200ac265001600540ed826e866f0ecc51f40e781ce062a197c0e50a910c9e00084c0864b000417e412d87f2157c096407b80f60f120b7c07b02dd065603d8194860f01ec22042fd80f613a20c0c07b0a81059e03d82fc825b01ec25840e580f61232000c07b000102c603d848e80cb07c403283070fba208400d871f036e13bc4a38a0710460b9c0d28a9108fa0e8c1d2839d132620243c4846b0c9202c416280e506fa0e2c096804d00961ff43748259144504b603d81b709ea12a42778145010a01c40398069025a139c1f2815d1381039603d8789036e13c44a484c7132620243248471128a039408a83f107ee207c2748167008e01343fe81d1057606020b3c07b033a06dc27a84a909e213640a2808500e601a40948001011a059a058c07b0f1206dc2788949132620242358649136e11cc2c8837d07160fb41f8881f096213a4275841902b602c402685f30ff902c603d81b709ea12a42778145010a01c40398069025a000405884e6860f01943ee875703e201d40d181ad09de251c53e88230e3e06fe50f830e822b25242358475022a11c2068c1a3035a13c423583cd070a047c0688115858a12f2032c1bf0cb601940df40c1834e12da032c1f1060e01943864093874a11e41a1824e80cb0b7c21587df00ca281c3f2406580f60b5c16f842b0fbe0ee4299894908ea0e041be84730a6a0a5429b84c5095213b43e881370c2a1dc427d87e101821b7402580c513d6020c07d80fd00ca01a4039833f148e0f143e284c308820ab4149809301c103063ef815106d203043d08507073a0f62060c18d01c60454060832a860f07c438683b90a6e12a429989490e8201d416f82d70856274c23a87df01061f441be804d148e1f120dfc7e305be14b40f887e3060e2094192875905be250c41481e7104e0b0c16a880b064e13bc27b85170a360bdc15687ff037e01bc50f8252837f1e2c29d8091037e120c200842502c61eda193c1b70fc50c961d0827c860f1f8c1838829064a281c3ac4325943e09f2187c1a3023e134a183c1a5035a0cb427b82d50a36202c17b829f055a1ffc12c89f885b725ac1d8428f83a20af419e40a5855e029211dc30708e508664868871066e242a0f8c6bb0d7a0b5c32b86a6837b0b5c495411b85ae046a0dcc2d7037106ee24c84fa837325c44e3402b8ad600aa0bec963127e06d20a1c34d12e607c401f853a802b109c20e801480f705f40dc8663028606f40be81b90cc6050c1588637037619c4174826505a60a7c30f830f0c02086403d823302fa0dbc1f6866b051e0e5210cc143053e05f40dd8671061e06e433182b10c6e0a440c889f30412082c2c241bb82fa06e43318143037606f6154864c837705f40dc86630cd606ec30f81a5036217bc27784f107e6251c4a48a5108e506ee0be81b90cc6050c14f8401081204840518600837305f42d0817d0bde187c0a181bd0c9a06ec1538637037206940d181a10ce217643008a07084a097424181bf80b228620dcc17d028617bc0de864d054e18dc30f81bb0cd606c4278850d0372286412c85c907da034432f41bd82fa187c335846b02860a7c53d826506a60fb4300815b072a06d40d08218837705f42f781430c9a0a9c31b82e30cd611ac0df81bd047619c416d828f0372142c166819903750b6e0a1829f13f108ee0be81430c9a0a9c31b866b053e06940d884f10a1a27e40dcc17d037206f4321828f05b608ea100c2e5152107661758019016906ee17181bf0376121c51084010c0202644b484b682fb05f40a181d904021a0415283ae840305f40a1829f0c5a069415682a50c7a19540d884ef09ee251c28b851b065e04142008647064a0484037806300f507660be8143055e19ea03dc1d9003100d629d8291007e018401a807a83370e14517417d828605f415282af053e066c33e86590c6609941a9843d0c15066e0a182af0336196c313419b82860a9416b82df144227742fe8619034224aa0bec17d02860a94231861882fb050c14f82e105ae0bd4299894908e60fb44a64143828608040be819b064d0dbe13283e283370b5c0cd82e1037206ec17985330a6e071c4a4850908e60fb41f4836f0c26027c307819f0b2d0dbe1c685c083370b8416b819b0c310c9e0a18655040205f4170862d064e191c16a819a864f06e40dd8a4b0c7a0bdc29b8509033e16aa0bec2010286193430f826508da06940be8a7b056e19ac1f683530bde18040d8839502b6086627882c5092a13644a4816908e204ac2e4417d834a19ac0d884f109ea) (ReplayFast.packedGroup 6 0x654082807d0202019415282dd039602640eb81a1036a261427782c10a3e293414541d780ca0a9416e87d9040a1a9404985310a6614d428f8949052a11cc21480ad05260fb436d80470f860db415d827704e6075c13080330512077c12e8224832b0414510810180fa01040328195054a0b740f38817059604020cac1950edd07660f181e506490416082807d0082203407487da83970c0c3cf40ab854a0b840d4841701560b0411741bb880e257a082c07d0082041416b880b054a0c0c1024105820a0104032807d012614f425081bb00fa024c15285331292072c24f84630e15072e17087d5034a26120ddc1b70fb1041603e81bb020a0b5c40d41bb80fa041416b81bb0fb102ae4bd8099015506ee020807d1016066615283771501041603e80410332041403f880c820b06640d289770209066603e87db00fa010403281990ede024c298894712f61e7c38587d9054a071c1c080930a66252423986a50c2214c44a3897b0a6a0a5429b84c5037604dc06986db018a012c21480fb01fa025c19f846700f506ee0498531128e29f439f419980fa088a0cac7d702261f620bcc2af037505be0f0879c81270b7414d407d80fa024c082c04100c901f603e82d50082041403282dd054a0bc429885330a2e14344a482d5045605bc0bc806d138e0c3411e4179943e080a0b7ca07130e05bc0bc40c1813203020c4c099081a0302082c04103e20a9416a81f105ba086203ec07d00820194074c2cb1409024e16a807f85ba0a94248407d8082019415289e900fa1fe4295871680fb01fc020806513d20b5408283630a6214cc03e87f080ff0104032828113d206640828531128e25ec29b84a90a6625241528189066e03a4069807f0a560eaa03fc1050a62251c28b822b012604dc0828531128e25ec29989490312110c29a82950a6e12a41e182a505aa16f438a81c708e60dfc1c483f100f603942a4807f0d9a06541ac836902a2038c46b407f809629fc056808f011a025c183806700fd05e61f4874902f21bd20ccc04100ca0a040828531128e14d424d85330a1a0a944f4819905b6101c23b81d9073a072c19bc6fd0a561de20e5c2d50226072c38a86e106aa01b40a889c307b10b6e389852b0fe90a06020806513d20b54152821985e614cc4a4834880fb251c28b807c80ff01c403f41d994c21ca453081130e910666078804b03260862094c099085102ae20b89bc80fb11b4115839f12be26c41278281033212ba020c1d913ba01f402082db015606940d087b2815701f402082db036213dc28d80ab0772206a055c04100fa07640d884f70a3613d425484f1129213642368a7b07da15d43d886b90e3a1e1c0ad847b05f205a417b82c501561254094808485b70f140ec429987c614ea0ecc1d903ce01020ecc07d0082076440b843d0f5d0766020807d1302076414c81a50731076640b84631031010603e81d900fa010416d83370fb60b8410287d905ea14cc4a4833108e50cd6025821a85b701f4111c7d7055e0bdc299894907f21f620ecc7d90e16042c3ea417587be0e741d68481001605d203ec07d13ba0762101c2d50e2a1c441c183c683b30764111825d072e0b6c101806d125205e4186c3870fe10b6e38a89910e21088e03e83e50081080e1a482db0d5901f603e81d985be14e20dccab10e0901f603e83970372076403681790fe20e1c27041d98d620b8410141b9872e1c44515871480fb0104111807d061a0d3417582d505c20bd40dc82030a6614dc3d3806d0a1a12a428381a913d60e7419a86e108020da40a889f106fa0f6c0ec825a861b1c1438b82d505c20bd4298851709ba141c0d4839d066a10041758265056e0a5c09086fd0456077c048815b04a205c403780d5029d01f6111830d00fa0d363fc86b100da05e203ec2d505c20bd40dc85331292062403e87f4861b1c5c16a82e105ea14cc4a4818900fa1c4a111c2df14e201bc05182d505ea080c2988517044608ac18681df0699088e16a82f50a6e12a4538806f144e0b5411187148757283c370434986921aba1b1c1b908761c4207cc3a101f10d7e1f98132868b0b844f6847883a7074c24f417985aa05e2196c2ad100d05be03a83cc801b003414b4031806205ba104c1a90411082e105835e858f06a4306416f868a05ba104c0990c5d073651f836307560732101c3ff0d4906263d389c70e0905e60dc89c7071a0b1c2b1411b809a086a020c1790082046c0c4875504060cb20c4c2df03120bd416b84151035046e02081790236080c16f82f50a7a12840da89810e69046e020817905be046c16f81a305d625fc104892b09de108c51f82c30a2e0e7413282b71376093a020c1790082102416a82df05ea14f4250841903722a0437c441995021d92020c179083a0b5416f82f50a6214f428b84a10082107c0dc8418883f06d439c441d881205e220cc1b50de50e66157839888130b5422f41898a7a12844bf4179840a062420481790e7d10260c482df01d303a41ffc6af03721a220c4c9dd040a0b7c0c487d90fae0bd4299894907f327543b74189840a06241fc822385be0bd40dc85330e26088c37e43f985be1fd438a82af05e214dc25480110d5d05e60bc87da80830bac2458a71073a01bc02043e98dea01b439f40e981d2060c0c4c1890e910a660f3881883131bd40c4873e8413)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2415682550d69016600582a30d19005e02c800b020a1fe40d1897f05be13dc1cc851b1072095400b405980160554184821d11f5012616b82e102f101064a4823a807f0b5c3b1401780160bd417b82d70659002e0058017140e01fa00bc0490016005c32d8794802f00fc02c801700ca002651f83b50011005e0058049008200fc502853d094206d416e805900f210ac00b86fa80f301240058041007e281429e84a1036a016400b876a80b3002c02481e705e21e5a024c00b0eea1de408586fc807f002c03f401780b210944c383eb073a01e40ed80a506fa2582005c01705da002c0db84f70a362814032842306f5002e00589dd002d002e00b82ed00ca00fc020800b09121aac3f882d7077214cc29b89490a1211d41be80a50392074410787c88017005c032804105da01244c38033139a0954243839d0802002c347869d034e0aaa024c01700ca0b7401f80410d561fc43a282d707720a9429885330a2e147c4a4827d08e61f241f68a18807f019416e80170786010401f8049012610ac1dc83710a6e0df428480a5039207441078708814b0164121409380ca0f0c02080490e2a0a9417b85370a12024c0e481d1041e0a0a049c01700ca010401f8059054a0bdc29b85590786090c1be8a2480930f0c123403f80ca0b7402083c305da091c01f842b05ae0ee437a82250a6214dc38485170ab20b4201fc2dd0e920a9403a83a105ee086c1178531009a157428b82d10f99005e00b803f05da0b5c02084b904660ee405f8533129211cc1f6896c807f00fc00b82d700ca024c29885330a7a147c4a484a108ea11cc1be83ed036e010403282a505da121c200806505ba092438982d3051e0984122828703c21f2a01fc017149a029200bc0170fea00fc243898108021f040d081b505be13bc27b85170a36058c49582f701220b0c14f8298807f1fd40748826802f079c1578041002e0ba4243840105ee14d424d844d07da099425c8233017e09d200bc2af00821f8c16e82ed007e1d244d384870a6214d4200851f093611341f6824905a60984134826704f60a2c14387a7012207842198277043e1f340778a43002e07ec5418986807f010435782ed0fc60b741578075134e14c429b85170a3e12a42ac827d0f9a074414687f104b2093419a80490dc2020c1b58047044200fc140427d80ea09f2178c10b0e010bbe47788f1056a097a0d3c53102b6069c04c84a285a30744146c3a105a20f24114837d149e0b4a00bc017048908f60f081ed90b22154468885708ae063c0f68351031500f6152803d0479095612c82bb13f1089602682ad044908f616e823c8487092c49082bb082105de03a889c809301d444c889704b20af2005c30105fe019417782d700820a941c980490e6612ec03a85310a2e09543ce800b0be5012615282dd01320bc40d384bb048614c429a807109ba147c14a817705160a3409480ad04c6012423442f181320a9416e84b713521392177c2dd0e921e9c03a81a7054a026425b84e309ca12742928a748287050c24342db8346160202ec3090e8a01743a542d5836214fc4ea42d185be28ca13dc2a904f503ce07880f283d70a7c0f542cd80fe1caa165c77f08561e02164c0c515250aae16e86af0d460b5c11e41bd837a1c0a151c6c702161b2a150c77b0eee1db4155876685070a0c3e6405980b2261a126c3cf0499091e34482470d5d09de139827704d2077410f40f98ff21fcc07c871685371f8c24f87de85271f24558879c83731c440dc8716851f1fbc21587f48507042c3e4424782161aaa07bc2830a8d02fe13284d1046202fa03ec1dd04e1011611b807c801b0114006407f81ee01fc39441d386162aca07bc07f0d2a01fc07b82470eee1bf43ba82af03a61de2123c0410eee1de416b824700ca0a8c2998537129212a423a837d00ea2a9c523876c848f1de416b82af00820be41128533009a25243b6823b84b20ad411d40f781ee01fc37e869513ba261c5108065073a1d9c1528246841f07840cf40f780fe0a3a079c54d0a9e083a076c0f301da03da147c69503061dea140c14306c2120a13ec1e104aa14741ce82c9062a120a124c2d1049109ee04c840d051509261478274848f069c08f82df00ea253c26b84d50586146c25d424388b212ea11ec2a105dd08be28d85130485089603a8555097502fe0ee81db017d088e0ff8486843b0e8441b421984f60b3203fc21900fe079c396421980fe079c34c827d03060e744c3879880ff01fc34d807f043a288410c872e843b01fc10e86930d42105436589dd00ca281429e84a10369087603f872f043a14f425081b50ed50876502806513ba08660c1879a80ff0f0403f8a2108c61cc2102c091052501fe10289dd00ca0b5c03f420586ba0872101c2ad05ed002651f83b7001102a61f9844d0aca159c28f8949015107fe219842f002e07fa0f1c15b09e2078c26c8a9283c711ac27784f109ce252454f41d587460e940c040cd83c6231c1aa854f019a083a067c8d1019e07520ffc24d0492076c1a34115822a13c20fec87b03d707f40ca410d821a064a0ebc1d71406207a0e5c2a90395078e47280ed118d075e15382a91001072e203899d14c1031e06286d6817b069406340bb817602f4273414d829a07aa0cac91d124a07fc43e414d848e0d2c1a8814c820326d400740418082) (ReplayFast.packedGroup 6 0x1fb207bc00b102903be005883481d3002c41940e580161b12063c00b0ec102fe0058726816f002c40240af80161fea055c00b1001029600586b2813f002c3be409780161d32049c00b0e3101fe21889ca80fb281c00240798016204c41a85190ebd018e005870f0fd61f4c4e9874280bb002c3878a970fd5016600587190efa200c01f87aa809307f40f5826b03290116005870f02721dca00dc00b003501060d0803f835e26e416281e28043002c3d689d30e0d005e00580168033002c3da4017818e1c1a00acad70aca159c4a384d9138a11f2005c01500160414010803f002e006415782ad0082095423187808083118c3cb40198606005e01080150016041400b82af055a1ddc12a876c802f00640058105002a005c03282f70a6614dc4a484a90ef20b5c23983ed013e1db4553806f14e229ec1504017807e02ac00c800b020a005c01080150dfa1de43b383b9038e14dc254804104aa034c3b686d30196016c026845c808300540108779003200fc0e3837d008a1db4026805c807f002c00a877b0cb61e6a010c00b020a0054010804105c2069401f82a5055a01940de8a4b059501060058105002a00fc15282ad00ca292c3c1403f8606008601082e1002a1dd437e842b0ef1008600a800b0ef5006634a8015802a00841708a8109de251c4df840109ee146c00b800b020a00c450282f700ca0a7c13282eb132a01f400c403180ee018a010c021002a0c0c0db84f70a360ee4005810514960cb2010c06501d2005600a82d700420a7c152806504ca0ee4299894908e60fb413940218082008400a803100920b5c17082f3038e14cc4a4847307da01fc02c8041004200c400a80170016041402481c705ae0b841798533129211cc03f825507e20fdc29a82950a6e14241e1840501260e0401f80f101a61e740b785f5009a01e201fc00b020a032c02d803f0db216bc02681e100f301e4103403f809600fa049c7090e0a013406980cb00b61b3453f8165047901fe17082d705e614d414a853709520df402287cb009a017403282eb154e01bc10280b480bb09e415e81e11106150c49140458016291c08240418042005401880490016041402082ad0d5a09543514041802a0b5c01882e105e614cc4a4847307da005c00581050042012435682550082011402cca7b00c9011620280d30d39010635186890d0a032c02d804f007f031442d4021802a00c402482d705c2002c0828021053e0a9415680650082099417a85310a66251c4a4835308e60c14149402180160054018804905ae0b8408282f30a66252423983ed0082008401f82b7013e106a010c03105c20054024800b020a071c1be82d705e614cc4a4847307da0104298894708da1014022824b048608a4118823303b6077411f80210136213446080f7125d011600581b908561e92020c28f0e2500fe14d870c802b002c082803f008a09543e682ad00821f8c17b8535052a1abc17584b90462081400a4041807e002c082804504aa1f3415680170e2a00c420286af0f4e013406980410dc1011600b803f0e2a18a401882e10fea0abc35782f70a62251c28b85830f4e01143f18a7105d601bc19a86e102a2038c25c8229158e094a022c2af05ee14d424d82950a66131c2988947078601142038ad708ee26bc22783ef07ea0e8c1d2819703aa03942a58551071e01640b2813080b302bc53f835a807f00c4170803f0fe21e9c055815b00ca09941cf8ab10a0e16242c582eb0586127428d824f05ee077c14f82c6807f1abc0058105007e0194538806f14961f34156811a807f1abc01882e1002e0a9431487f105ee14c429b8535128e145c2548559052a06ec3fa839f12be1004209840f007a1b840258a7f085228dc137808f011a025c142805f077e0f2c1278001062e08b417e403d81c60612018c03105ae002c01e8065077214cc4a489d508e60cc43fb403d801601643d48031007e1ac416b8105022602643fb803d04aa1f3a02cc00b006201640328265077214cc4a489d507621fda02cc00b002e00c401f86b1020a1c5c15281130fee09543e7804d01a61b8c020c0cb00b6078406281ec807f002c01887f302161c5a018c00b0ff1005e020805d00622a0427b851b0016041400b8203007e09541dc874e807f2a0427b851b034a0b8400b8399007e0bd2018c05d05c20164020800b020a005c03f87410e920bac13282d700921a3c3a386f505ea0adc12a85310a6614d41a980130e7a251c4a4829506860034156804d08fa11cc23a885d015a0fdc1c0803080bb002c00b874b0cb61d9202cc05903320a9402c807f0082002c08280170d1e1d2417b82d70092071c29985370e8e0df44a4850904aa11cc39e83ed03c2067c0e4805c80f301e41a28413065e07e203cc1d502f501760058aa502090106020800b020a01940aa826505de23bc14f8a9904bd010602c82a500160c2400b82f70a6214f44a384a11502010402e84771266097c15d874680b30a94005801706061d2a020c39f0e89005e00b8183002e06ac1d480b70b16163428d84a115020be416b86ae802f016400b82d700f2024c032845f05ae002c08283b9044a14cc02087ce812701e402c807f002e0b5c005810505ba044c15282db0fee095411287ce80f3005c16b800b08be03e202cc01700fe016400581050d620b7c0d182d505b6)) (q (ReplayFast.packedGroup 6 0x14e53e81d0809f2a9c002403f83ce058a01ec2bd10dd006600c834e8073132410340358326242a016c22103ee0012004c249001203940d281b109ea13142788949007207c4172819d08022a441ce8a0b02aa075c01a81c9007e00b412189c7027100b60e481ed006200f4065809b02de077406280b3005a053c02380d501f500fe12481ed0012039401c81f105ca06742008a0b02aa075c0d2803503920d040b7814b018a014c09c81c30486032c12a800500b6013c42d40398272092400480e5034a00d40e482650072070c12180a1013a028c018800f028e077415b827080730994124800901ca06940d884ef128e0b9c4df840105d6048402b829d056e0d440c58282801304e401c8053006a072412481ed007e0fb41f98155036e066c27782c3057e0b0416c85170a3e090c00481f100aa28640024055854e0784194403f870a092450a84708073281c01ac1c9049207b4135897f09de251c53e80e5006a03c40628153019a064c510818e806b09244bf84ef128e29f4072803500a609240f681a3027200e403281cd1302055413783f3007d00e609c81ed049204541c0838b05da25fc279849b09de137426781a304ee00bc0aa89cd090e0c4c137402f823e0fcc154818908a2113419d84010806059c24184c3073a04f44a7802f01bd00d612481ed01a204e200ac1d90002095c1d382fc800f0aa420382e5002900161028005016e06940d884ef128e001c0558a0b02920874175817114fa0b9c0518a71012e11f401c81ef080227d2003c005016e0694003822d017a08741988058800f001405b81a5036213bc4a38175000a02dc04f80a5034a06c4003810509ea1314069816500b6024c0258993018a03f405780fb06aa032c06a8054800f00140be80b6800b0014055815d045a027c4ee848706260192002c09f02ba08b40d081b509de13cc26e849b000a29340ad896f043a0ba403f8443096e024429d81ef05220a7c146844c800b027c0ae822d02b6068405281b509de13744b7821d05d2099416984cf0886025c003807503be100425b80910a76001401a829f051a08320efc483073a253c049415d94420574055417d9286014a0baca7d012d052622180a5032606440ba80b700362a0427789470cca29f41ce809701c605440a44175888606440aec28d1302002c1dd409582ba24e404a893c82bb0574222844b126d057649d8447126102562248934811b02540ae808d04c6124a08dc11b022603ac11d83f3036a0e5416281e304d1046e08d898102e9046e0ba83f302360aa40be856d072105f6509811282eb031c0898a81141613bc278811b0a2e2524175826509f60b0c15f8a9d033a08ec2008a71014601bc14e81df04a1005e00b823082e302dc0558205153a08b20a3c24901ca0a0c1434101835e289c123408780ea044a040c053044a083c0d0813903aa056c080821b049e0a4c040806f14f202440de8087036a060c277815109ba05c406a81468103083c09c80ef05ce05f40d081bd010e06d40c184ef09ea05441b4894709522a9c08282b903d205d412c808100da092a0bec0ef041e05f4126429381de083c20a8266849f083c09c8987140e0e741338075061e06f2080c40501de0c4c24340538036093a028c05100a6026c0804289819203e213dc1d3087103ce16c89c709f606ba067c1fb138e07e2058c47108ea0fcc16c8246810f06dc27a84a9141e092c0ea80c5009603c44f5808300be01a4037807500e6033c04384c50ae1021e133804b01e2075407e80fb06aa0cfc06a8087031e03cc0ac83d1029d021e133827b02da006c1478a7101c209641cd8065097e041407782e501620784153815d011a02541318289010e149a147c20f00360a840a88293036e0a6414784f500de12a4553810506d60f7a150c20f037a07540c180c50096064c0db84f5098a03f407d835505370354076429993c60a4e1ce83b30cca03ba147c9e3037a01bc0a284ab009a01b408282590495055e230815708c906ae1478113035603e2147c1a50346031a146c09f01560fcc082428b85d60b4a0e1c1c3036104560d1811f022a25fa143c2e7033b06944eb40f5833a134a054c2e5080e0aa405440ed81da153c07a41e7835e03140f3428581ee02fc27680ee83af09bc0f6840501c9002e00581d68507002c2c3428180162b32075c00b01d509f600585c484f7002c333427780161672137c00b0d3d09ae005869084d3002c37b426780161d7a130c00b0ba9094e005866c849f002c35f424d801620c2125c00b1025092600586a8848f002c408424580161902121c00b0d6d08f600582b28477002c39b423180161da2117c00b0f5908b600587aa8453002c3d1422580161ef210fc00b0f7d087600587fc8437002c410420f80161faa103c00b0fa5081600587c68407002c3f441fd801617aa0fdc00b0dfd07e6005878483db002c34b41eb80161dca0f3c00b0f1d0756005879083a3002c3c941c980161a2a0e3c00b0e0d06f600587248377002c38d41b980161c3a0d7c00b0e45069e00586d4833f002c368419980161b3a0cac00b0dad061600586de8307002c377417b80161bc20bcc00b0dcd05be005868682cb002c372416380161bb20aac00b0d8104e600586c28263002c3a8411b80161d5a089c00b0e85042e005875c820b002c40140f98016) (ReplayFast.packedGroup 6 0xe602c800904aa013401c8031001206ac543403980b200c400481ab0366095400b818d09e60a541e28065018e01e421080910802061a01ac369002d00c602c801701a6044c0048289037100ae01b8a8f000614ea00bc059006a00ac00b803111c209540c94035805600d400b803104aa0562018c01700560224468803102b2054c0228039034a281c05d403980120114026805b005606b443684f5031e12a4041806f14e2019402a807f10e900c60158009009a016c432402b801200ac026805b10ce054c01880450012005c015805b009a032c42d4031802e00c401c83d3001200ac02d804d036e051443884f300de064c0c7829514e201940498079110602444ff8457016a062c0738aa5059e022c191403984be00ae0008058802f00e40158017006900ae000825c802f00ac1e2801680730024026825b042500ae00480650072012c01581930076016c049803c807700ac0c980590002242a015c065002e00ac0f581f903fa110c51081d503a20b640d28421081e104c1008235136e0dcc1c4812c8057016401d80090072012c02081bb018a00fc15d802b11a100fe02d8880807700e4032801700122884025803f036e051410884f100ce01b40358949011a06f413e80bf05b200ec239837f0842104c03d8073060d00fe107803b071a06e201dc2d908ea15ec2bf84a90942283c0db81b8802f005c01cc185036e13c428680df0011005e02c818f0012012c0598041015e00e40c7800900960104057801704f20f0c040886d12ca00ec44e88db01ae021c06c82cd0262046c16c810b13ba0ae41b380c7120e242411a809b063214a404f40398072081c02c80b3002e07e40db84f109b206ec16483ed06dd00e60c780590166005c1e1808105b204dc0208009009621b402d80390a9e06840da889311a213d403681fb0b2200fc4ee805e802f0f0c0408009045e02f428a81c7002e133409a40b38012012c02c818f00ca010406080b301d606b427a84a9019a28b411d40cd80820024025809910da09fc45f40b38452021c04c889d016622fa060c041078602040048039140e0f0c040846b050206b427784f109e6251c2868295017a04a44bd80f703a20b64188822b05c6211410c40bd8786039404040398372011401c40bb817e05ec06281d080d301a447940b1809a21c2012c025039d02b604c8078812f0afc548407f86a226942ad818a80f3024c02680ac80e30fcc0e5406980fe23aa020c00104b5008608080750215004613380110379000601080410246096401080790002281c0db84f5026e017e1b3805e808300045038259004201e400083d507a604dc00480410ae2017e00484a9098a144406f804b01060214037805f00e2063c0b68a7100ca025c0368069048a07e407b80c500e62a0421080fb09e2104c070808d064d025e0dd81bd017e0b64210823508020aec1ba407180e2012c03681f9018a0a6c07d4071817e0b9c15d8ab7033901060c980cd036e03b4488804b09ea03541088871098a03ec10a812f120608e40dd40018042096403c800109be06ac0d680410262105407b4041801213bc27884f50a2e2524254807102820b3413382d9008213ec0854071818e28ec0bd404185ce08d40ce83ed08020aec0ab400184b200240108079000205e4098804100961512000c02104b2002403c80010096069c0cf81a3035a13bc28b84dd028205ec243818308020b642c88163144227740ca80c100c900060108259001201e404b83e710c20024428807100e601d4000409780420964004807912ca025c038807300ea239c000c261059a00240c7819314e2288403282670356031c16c81b1046a10844db84f107e20fdc108841306fe023417e806b0001025e0a2800880f3081c00481b9008a1324107404192fe04c2010c00904b20084020807902a203fc12c800900420dac020807902a204dc07883c302da038c14781b7012e13c40dd81fb129203ca04bc1b711ea23644c984f1067e036c0fc8949077a02c42a4838b013901e603c80970262264c133409792fe13d4254801109e225244c980cf012e0fcc12340118022092a04bc97f09e2252427784cf023e068c23982c3057e01d44ec84d7143e0a1203cc1bb035e07ec0de826905b2164a020c0090372081c10181eb00da08ac1af820e80430964004836b004206e4103806303d6083c264806d145208ac0a880c30266142c28a83ed02c2137425684cd144e021450882bb00de011c0cb8461022e0cac20080d502e608a2010c259001200841e18081037a034c51080788043002412c844306d603c41e1846b00420a140d28a8109de13c426c850d1292033c02080e5031a243c42488e7012e02ec1e883d30a96244c4888339062e0dcc0c083f102be26e40b4849505b204ac0dd404184b206941b580bd00ca0ae402083ed08c2100414340419372010416c81ba804300245038a2113ba121c0108065080206d418884f11292033a072c22f1452071a068c0d1040d037e0cc81791452060a068c56901f103360cc818309da05e205bc05510ed02be02d886c815703a40e883f301dd029608d810a814308ec53e821e813f07cc1ab409d83e60d6a04dc1f30479025e0f982fa800b0ac40024093854e001203fc1f50009016600d8008809b01340024021804208ea024c049044e001202ac1e10009))) (q (q (ReplayFast.packedGroup 5 0x46020825c800f03dc0988415040d00160028007140e0162003c00500b200440038223000a14ec17689cd1302000426f8487057a002c0bf88e2800f0014008853b05da01644e680070012010400a817f02ed005624380048023001417689cd130201940378011040607ac10782a907e6005410382d909f615cc2bc851709360b8c1d74015800a01644c0806505da27340088203055200240a1801500020af40268037016d0056002848700520162008c00505da01644e68009000e068c0d684ef099e01bc00b80f113020194013801b002a0c3c08f839d06e604ec24180b90052001c0d181ad09e6126c27a84a909e2252427784dd099e0044010838b005e033a014c1ff0009005600d800505da2734003806f034606b4279849b09e2252426c84ef0a2e133c4c0806503f6023413e81bd035e13ec1f982e305520b0c10684510802100c18b8483073a04fc07a8257024e04940b581e5011e005200dc00505da2734003806f0346006c0de81fb000a0bb44e68945035d006e0df8004800f099c05282cc800b001400480bf01f2074401880e904a6006c1e180ef015606dc27884f31292126c00b84fb08e203c416182bf06fa0e2c1c0800714e20194154820d08a21004205840306aa06042a5809d009a0af402a80951106248c0e9899e800f03e40db84ef0a2e006c0378027038a001a013c001009a0512003c3dd07ae0434087836b016100160188005000e042c20a8202800f00c400282030012005c00d80e302a22b1c3324005806a00e4002800703d6005c01880090036083c1f9803b004e019415e8407126e09ec49a40278062002400d826514e20a2c01b898902a200a40138275042606e402e8891119a239c47481d3048207bc097811100d100ee4338151037203240894039800e07ac00b80310012006c1b5820f07e600ec0288887007209ec44480648077002400d8001002e00ec538806500e2044c0a8832a807701dc030811313060342003c0170012006c026836b008e07ac10783f30072019405480a7000d00e601880090036000417580a3056a015c0248333125900d601880091416019417580a3006a01341b28056806b00245058065036e13d42548a4114e100c601d81ab007200c402c83c5007a03bc0de82670436092c17281b309de13d44a384a908fe002401a806d0aa60df41ce83d700020134042403d801200e4018803d03f6264c0fc403d806200e401d81ab002e06340788059006a0f140328443007a02fc20a8268807b06c42778947132604c407b8245022a0b94210847f07160e04209840f0302152c21f890e807700ec02c403980b200e401dc0d3002d) (ReplayFast.packedGroup 4 0xcc4ee848700ca050c200800f04aa076c026802b10ce137c016400f80b20f0c040806301d606c418884f10a1a0392006c05903d600345038987059a0e7403a830f03f5003602c83c302da02040f5801703a206d427784f1128e25244bd806505d60adc132805305ce0b340ce815108020a5c15b805906d2033c12a800f00260702003c16d000e13bc006828103610036003800d0a16009a006c00709de12cc2528059002e0da40b68255009a00540d481b1015a019417582b704ca004c53d800f0042054400d400780b2001c07c800d018e01d40db84f509520a1412a804e801b05b400b805902a200340328099050a01640328255009a01540a688b90a5e218a006c059002e05441b482eb056e099414282550026008a003c4dd041206a400384f30a1e06c40068027840e28a40dc400d80b21374104806504ca0adc175801706d209540268013001a008e007802114f5003e132832104e1003625384f300b205440db801a800f01640328265056e0bac00b836902da136c139827107da2a4c061800704aa0774009802102a2003408c845304da010c007823305a5008608e811708a60c6a003c05904ca0adc13983fb07fa0bac00b83690022001c0a8802307b6085c1bc82d2800f018c0038415132609a200dc0870105005610f81b501f1)) (q (ReplayFast.packedGroup 3 0x1402c800f0003000419e400f85d6099400380050322013400b82d301e221c40078237121608fc1208903112a244400f831f039e140c24b801d119e041c473400f8022242a006ca8f00fa0162003c01700b20f0c0028081001a08a40f5800f000d00360028013001a003c00a400d800a03ac02c83c3010206cc27789470142001c0064015801a08c2009c01300b20954026823702a204dc1b480f108860f0c47388f510ce042408188cd11b20c7419f83590a96152427f83bd004a0374474820b11d9004e02c8151140e0da400883df07c20e741be800500b20f0c0408281050a025c4db400f80b2005c1b48005140e) (ReplayFast.packedGroup 1 0x9000e00140c8800f0032000400582bd009a21bc5478003001a14ea000c059000e0014000400f800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16400 : (runProg 6 (evenMask 217) (s16400,get4 s16400 0) p16400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [12] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h40 h64 h72 h76 h78 h79 h80 h94 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16400 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5780 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1834,Z2999,(R Z4495 u112 112)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z6862 u40 40) u64 64) u128 128),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z2203,Z3237,(R Z4731 u126 126)⟩,⟨⟨Z1021,(R Z7688 u28 28),Z1021,Z1021⟩,(R u113 Z2507 113),Z3639,(R (R Z5440 u86 86) u90 90)⟩,⟨Z1406,Z2743,Z3880,(R (R Z5615 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5855 u112 112) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1867,Z3030,(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2247,Z3339,(R (R Z4847 u72 72) u126 126)⟩,⟨⟨(R u29 Z1050 29),(R Z7770 u40 40),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u49 Z2529 49),Z3719,(R (R Z5499 u86 86) u112 112)⟩,⟨(R u29 Z1554 29),(R u39 Z2797 39),(R (R Z4031 u72 72) u112 112),(R Z5657 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6385,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1953,Z3050,(R Z4601 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7376 u40 40) u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2298 45),Z3505,(R (R Z4895 u72 72) u112 112)⟩,⟨Z1180,(R u49 Z2588 49),Z3767,(R Z5536 u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z2839 u103 103),(R (R Z4327 u86 86) u96 96),(R Z5705 u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6818 u24 24) u28 28),(R u65 Z233 65),(R u65 Z233 65)⟩,Z2083,(R Z3099 u128 128),(R Z4698 u112 112)⟩,⟨⟨Z962,(R (R (R Z7635 u24 24) u28 28) u40 40),Z962,Z962⟩,(R u45 Z2385 45),Z3575,(R (R Z5371 u96 96) u126 126)⟩,⟨Z1316,Z2654,Z3848,(R Z5580 u112 112)⟩,⟨(R u39 Z1770 39),(R Z2892 u128 128),Z4418,(R Z5740 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5802 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1845,Z3006,Z4510⟩,⟨⟨(R u65 Z447 65),(R (R Z6883 u64 64) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2211,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z4802 u72 72) u86 86) u96 96)⟩,⟨⟨Z1029,(R (R Z7706 u28 28) u40 40),Z1029,Z1029⟩,(R u113 Z2511 113),Z3656,(R (R Z5454 u86 86) u96 96)⟩,⟨(R Z1410 u89 89),Z2751,Z3884,(R (R Z5638 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5862 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1871,Z3034,(R (R Z4545 u96 96) u126 126)⟩,⟨⟨(R u12 Z569 12),(R Z7181 u74 74),(R u12 Z569 12),(R u12 Z569 12)⟩,(R u12 Z2252 12),Z3395,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨⟨Z1101,(R (R (R Z7811 u40 40) u64 64) u128 128),Z1101,Z1101⟩,(R u113 Z2551 113),Z3729,(R (R Z5510 u90 90) u96 96)⟩,⟨(R u29 Z1566 29),(R u39 Z2807 39),(R (R Z4042 u72 72) u126 126),(R Z5662 u96 96)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z6529 u28 28) u64 64) u128 128),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1974 u70 70) u110 110),Z3060,(R Z4673 u112 112)⟩,⟨⟨Z906,(R Z7507 u24 24),Z906,Z906⟩,(R u45 Z2306 45),Z3531,(R Z4902 u72 72)⟩,⟨(R (R Z1196 u85 85) u95 95),(R u113 Z2612 113),Z3793,(R (R Z5540 u96 96) u126 126)⟩,⟨Z1712,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4351 u86 86) u112 112),(R Z5713 u96 96)⟩⟩,⟨⟨⟨Z259,(R Z6829 u28 28),Z259,Z259⟩,(R u109 (R u106 Z2116 106) 109),(R Z3104 u128 128),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨Z980,(R (R (R Z7651 u24 24) u64 64) u128 128),Z980,Z980⟩,(R u109 Z2420 109),Z3591,(R Z5403 u112 112)⟩,⟨(R (R Z1329 u28 28) u30 30),Z2672,Z3860,(R (R Z5593 u90 90) u112 112)⟩,⟨Z1799,(R u113 Z2927 113),(R Z4446 u90 90),(R (R Z5744 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5808 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1854,Z3012,(R Z4517 u96 96)⟩,⟨⟨Z512,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u128 128),Z512,Z512⟩,Z2224,Z3320,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1035,(R (R (R Z7726 u28 28) u64 64) u128 128),Z1035,Z1035⟩,(R u113 Z2518 113),Z3675,(R (R Z5460 u86 86) u96 96)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z2763,(R (R Z3998 u72 72) u90 90),(R (R (R Z5645 u90 90) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5866 u112 112) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u109 Z1905 109),Z3042,(R Z4550 u96 96)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z7240 u28 28) u40 40) u74 74),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u12 Z2262 12),Z3410,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R (R Z7822 u64 64) u128 128),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R u113 Z2555 113),Z3758,(R Z5520 u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2820,(R Z4270 u96 96),(R Z5678 u126 126)⟩⟩,⟨⟨⟨Z177,(R Z6736 u24 24),Z177,Z177⟩,(R (R u39 Z1999 39) u40 40),(R (R Z3078 u28 28) u64 64),Z4678⟩,⟨⟨(R Z932 u86 86),(R (R (R Z7545 u40 40) u64 64) u128 128),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u109 Z2322 109),Z3538,(R Z5335 u112 112)⟩,⟨Z1234,(R u113 Z2617 113),Z3810,(R Z5554 u112 112)⟩,⟨(R u106 Z1749 106),Z2876,(R Z4370 u90 90),(R Z5719 u96 96)⟩⟩,⟨⟨⟨(R u39 Z304 39),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u39 Z304 39),(R u39 Z304 39)⟩,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R Z3180 u30 30) u64 64),(R Z4707 u112 112)⟩,⟨⟨Z989,(R (R (R Z7672 u24 24) u64 64) u128 128),Z989,Z989⟩,(R (R Z2457 u16 16) u40 40),Z3615,(R Z5411 u112 112)⟩,⟨(R Z1381 u28 28),Z2681,Z3868,(R (R Z5602 u90 90) u96 96)⟩,⟨(R Z1817 u103 103),Z2953,(R (R Z4462 u90 90) u126 126),(R (R Z5748 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5815,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1860,Z3023,(R Z4531 u96 96)⟩,⟨⟨(R u12 Z522 12),(R Z7111 u24 24),(R u12 Z522 12),(R u12 Z522 12)⟩,Z2237,Z3331,(R (R Z4835 u72 72) u90 90)⟩,⟨⟨Z1039,(R Z7733 u40 40),Z1039,Z1039⟩,(R u49 Z2524 49),Z3684,(R (R Z5468 u86 86) u112 112)⟩,⟨(R u29 Z1475 29),(R (R Z2785 u86 86) u126 126),(R Z4014 u72 72),(R Z5651 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5872 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1943,Z3046,(R Z4572 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7334 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2276,Z3489,(R (R Z4874 u72 72) u126 126)⟩,⟨⟨Z1167,(R (R Z7841 u64 64) u128 128),Z1167,Z1167⟩,(R u49 Z2576 49),Z3762,(R Z5530 u126 126)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z2834 u103 103),(R Z4314 u86 86),(R Z5698 u112 112)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6799,(R Z191 u76 76),(R Z191 u76 76)⟩,Z2068,Z3092,Z4691⟩,⟨⟨Z945,(R (R (R Z7577 u24 24) u64 64) u128 128),Z945,Z945⟩,(R u45 Z2337 45),Z3564,(R Z5363 u96 96)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),Z2650,Z3829,(R Z5575 u126 126)⟩,⟨(R u106 Z1753 106),(R Z2888 u128 128),(R Z4403 u112 112),(R (R Z5723 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6850,(R u79 Z343 79),(R u79 Z343 79)⟩,Z2189,(R Z3232 u64 64),(R Z4722 u126 126)⟩,⟨⟨Z1005,(R (R (R Z7681 u24 24) u64 64) u128 128),Z1005,Z1005⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3619,(R Z5430 u86 86)⟩,⟨(R Z1385 u28 28),(R u113 Z2713 113),Z3876,(R (R (R Z5606 u90 90) u96 96) u126 126)⟩,⟨Z1826,(R Z2970 u42 42),Z4478,(R (R Z5752 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5781 u112 112) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1838,Z3002,Z4498⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z6868 u64 64) u128 128),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z2205,(R (R Z3258 u125 125) u128 128),(R Z4732 u126 126)⟩,⟨⟨Z1023,(R (R (R Z7696 u28 28) u64 64) u128 128),Z1023,Z1023⟩,(R u113 Z2508 113),Z3641,(R (R (R Z5441 u86 86) u90 90) u126 126)⟩,⟨(R (R Z1407 u89 89) u95 95),Z2748,Z3881,(R Z5616 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5856 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1868,Z3031,(R Z4538 u96 96)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2248,Z3341,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u29 Z1051 29),(R (R Z7781 u64 64) u128 128),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u49 Z2530 49),Z3721,(R (R Z5500 u86 86) u112 112)⟩,⟨(R u29 Z1555 29),(R u39 Z2801 39),(R (R Z4032 u72 72) u112 112),(R (R Z5658 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1962,Z3052,(R Z4603 u112 112)⟩,⟨⟨Z883,Z7380,Z883,Z883⟩,(R u45 Z2299 45),Z3506,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩,⟨Z1181,(R u49 Z2589 49),Z3771,(R (R Z5537 u96 96) u112 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2840,(R Z4346 u86 86),(R Z5708 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u85 85),(R Z6820 u24 24),(R (R (R Z244 u70 70) u77 77) u85 85),(R (R (R Z244 u70 70) u77 77) u85 85)⟩,(R u45 Z2096 45),(R Z3100 u128 128),(R Z4699 u112 112)⟩,⟨⟨Z967,(R (R Z7636 u24 24) u28 28),Z967,Z967⟩,(R u45 (R u39 Z2393 39) 45),Z3577,(R Z5372 u96 96)⟩,⟨Z1317,Z2667,Z3855,(R Z5584 u126 126)⟩,⟨(R u39 Z1782 39),(R u49 Z2895 49),(R Z4422 u90 90),(R (R Z5741 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5805 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1848,Z3007,Z4511⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z6905 u24 24) u70 70) u74 74),(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,Z2212,(R (R Z3263 u95 95) u125 125),(R (R (R Z4808 u72 72) u86 86) u112 112)⟩,⟨⟨Z1032,(R (R (R (R Z7711 u28 28) u40 40) u64 64) u128 128),Z1032,Z1032⟩,(R u113 Z2512 113),Z3671,(R (R Z5455 u86 86) u96 96)⟩,⟨(R (R Z1412 u89 89) u95 95),Z2752,Z3885,(R (R Z5641 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5863 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u45 (R u39 Z1873 39) 45),Z3035,(R (R Z4546 u96 96) u126 126)⟩,⟨⟨(R u12 Z580 12),(R (R Z7203 u24 24) u74 74),(R u12 Z580 12),(R u12 Z580 12)⟩,Z2259,Z3397,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨Z1102,(R (R (R Z7814 u40 40) u64 64) u128 128),Z1102,Z1102⟩,(R u113 Z2552 113),Z3733,(R (R Z5516 u90 90) u112 112)⟩,⟨(R u29 Z1568 29),Z2815,(R (R Z4043 u72 72) u126 126),(R Z5667 u112 112)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6541,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1975 u70 70) u110 110),Z3066,(R Z4674 u112 112)⟩,⟨⟨Z907,(R Z7509 u24 24),Z907,Z907⟩,(R u45 Z2310 45),Z3533,(R (R Z4903 u72 72) u126 126)⟩,⟨(R (R Z1198 u85 85) u95 95),(R u113 Z2613 113),Z3794,(R Z5541 u96 96)⟩,⟨Z1735,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4354 u86 86),(R Z5714 u96 96)⟩⟩,⟨⟨⟨Z260,(R Z6830 u28 28),Z260,Z260⟩,(R u109 Z2121 109),(R u45 (R u29 Z3115 29) 45),(R (R Z4703 u112 112) u126 126)⟩,⟨⟨Z983,(R Z7655 u24 24),Z983,Z983⟩,(R u109 (R u79 Z2421 79) 109),Z3594,(R Z5408 u112 112)⟩,⟨(R (R Z1330 u28 28) u30 30),Z2673,Z3861,(R (R Z5596 u90 90) u126 126)⟩,⟨(R Z1812 u103 103),(R (R Z2942 u89 89) u125 125),(R (R Z4449 u90 90) u112 112),(R (R (R Z5745 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5809 u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1855,Z3016,(R Z4519 u96 96)⟩,⟨⟨(R u12 Z515 12),(R (R (R Z6984 u28 28) u40 40) u70 70),(R u12 Z515 12),(R u12 Z515 12)⟩,Z2225,Z3325,(R (R Z4824 u72 72) u126 126)⟩,⟨⟨Z1036,(R (R (R Z7729 u28 28) u64 64) u128 128),Z1036,Z1036⟩,(R u113 Z2519 113),Z3677,(R (R Z5461 u86 86) u96 96)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z2772,(R Z4002 u72 72),(R (R Z5646 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5867 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u109 Z1906 109),Z3043,(R Z4551 u96 96)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R (R (R Z7247 u28 28) u64 64) u74 74) u128 128),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R Z2263 u42 42),Z3432,(R (R Z4863 u72 72) u112 112)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),(R (R Z7829 u64 64) u128 128),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R u113 Z2556 113),Z3759,(R Z5521 u96 96)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2822,(R Z4294 u112 112),Z5679⟩⟩,⟨⟨⟨Z183,(R (R Z6756 u40 40) u74 74),Z183,Z183⟩,(R (R u39 Z2001 39) u40 40),Z3082,(R Z4686 u126 126)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z7556 u64 64) u128 128),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3540,(R (R Z5341 u90 90) u96 96)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u96 96),Z2626,Z3823,(R Z5557 u126 126)⟩,⟨Z1750,Z2882,(R Z4378 u96 96),(R (R Z5720 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z6840 u40 40),(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R Z3181 u30 30) u64 64),(R Z4708 u112 112)⟩,⟨⟨Z992,(R Z7673 u24 24),Z992,Z992⟩,(R (R Z2458 u16 16) u64 64),Z3616,(R Z5419 u86 86)⟩,⟨(R Z1382 u28 28),(R u49 Z2682 49),Z3873,(R (R (R Z5603 u90 90) u96 96) u112 112)⟩,⟨Z1818,Z2959,(R Z4466 u90 90),(R Z5749 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5816 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1862,Z3026,(R (R Z4533 u96 96) u112 112)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2238,Z3333,(R (R (R Z4836 u72 72) u90 90) u126 126)⟩,⟨⟨Z1040,(R Z7741 u40 40),Z1040,Z1040⟩,(R u49 Z2525 49),Z3686,(R (R Z5476 u86 86) u112 112)⟩,⟨(R u29 Z1476 29),(R (R Z2786 u86 86) u126 126),(R Z4026 u72 72),(R (R Z5652 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1946 u40 40),Z3047,(R Z4582 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7340 u24 24),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u106 Z2282 106),Z3496,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R Z1169 u24 24),(R (R Z7842 u64 64) u128 128),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u49 Z2577 49),Z3763,Z5531⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2835,(R Z4322 u86 86),(R Z5699 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z6805 u64 64) u128 128),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3093,Z4692⟩,⟨⟨Z958,(R (R Z7580 u28 28) u40 40),Z958,Z958⟩,Z2382,Z3566,(R Z5364 u96 96)⟩,⟨(R u29 Z1255 29),Z2651,Z3830,(R Z5577 u112 112)⟩,⟨(R u106 Z1755 106),Z2889,Z4406,(R Z5724 u96 96)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),(R Z6856 u40 40),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z2192,(R Z3233 u64 64),(R Z4723 u126 126)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R (R Z7684 u24 24) u64 64) u128 128),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,(R u49 Z2490 49),Z3620,(R (R Z5431 u86 86) u90 90)⟩,⟨Z1394,(R u113 Z2719 113),Z3877,(R (R Z5607 u90 90) u96 96)⟩,⟨Z1828,(R u106 Z2975 106),Z4490,(R Z5756 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5782 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1840 u40 40),Z3004,(R Z4506 u126 126)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z6873 u64 64) u128 128),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z2209,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z4788 u72 72) u96 96)⟩,⟨⟨Z1026,(R (R (R Z7704 u28 28) u64 64) u128 128),Z1026,Z1026⟩,(R u113 Z2509 113),Z3642,(R (R Z5443 u86 86) u96 96)⟩,⟨(R (R Z1408 u89 89) u95 95),Z2749,Z3882,(R (R Z5620 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5858 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1869,Z3032,(R Z4542 u96 96)⟩,⟨⟨(R Z562 u76 76),(R (R Z7169 u64 64) u128 128),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u12 Z2249 12),Z3392,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R u29 Z1056 29),(R Z7797 u40 40),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u49 Z2531 49),Z3722,(R (R (R Z5501 u86 86) u112 112) u126 126)⟩,⟨(R u29 Z1557 29),(R u39 Z2804 39),(R Z4034 u72 72),(R Z5659 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6501 u28 28) u40 40),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1971 u110 110),Z3054,(R Z4614 u126 126)⟩,⟨⟨Z894,(R (R Z7500 u64 64) u128 128),Z894,Z894⟩,(R u45 Z2301 45),Z3512,(R (R Z4897 u72 72) u112 112)⟩,⟨Z1184,(R u49 Z2590 49),Z3773,(R Z5538 u96 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2841,(R (R Z4349 u86 86) u112 112),(R Z5711 u96 96)⟩⟩,⟨⟨⟨Z250,(R (R Z6821 u24 24) u40 40),Z250,Z250⟩,(R u109 (R u106 Z2110 106) 109),(R Z3101 u128 128),(R Z4700 u112 112)⟩,⟨⟨Z969,(R (R Z7637 u24 24) u28 28),Z969,Z969⟩,(R u45 Z2394 45),Z3578,(R Z5377 u112 112)⟩,⟨Z1327,Z2669,Z3858,(R Z5586 u126 126)⟩,⟨(R u39 Z1783 39),(R u49 Z2908 49),(R (R Z4426 u90 90) u96 96),(R Z5742 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5806,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1849,Z3009,Z4512⟩,⟨⟨(R u12 Z462 12),(R (R Z6947 u24 24) u70 70),(R u12 Z462 12),(R u12 Z462 12)⟩,Z2214,Z3318,(R (R Z4812 u72 72) u86 86)⟩,⟨⟨Z1033,(R (R (R Z7717 u28 28) u64 64) u128 128),Z1033,Z1033⟩,(R u113 Z2514 113),Z3672,(R (R Z5458 u86 86) u96 96)⟩,⟨Z1448,Z2754,Z3886,(R (R Z5643 u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R (R Z5864 u112 112) u126 126),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,(R u45 (R u39 Z1885 39) 45),Z3037,(R (R Z4547 u96 96) u126 126)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z7233 u24 24) u74 74),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,(R u12 Z2260 12),Z3399,(R (R Z4856 u72 72) u96 96)⟩,⟨⟨Z1105,(R (R (R Z7816 u40 40) u64 64) u128 128),Z1105,Z1105⟩,(R u113 Z2553 113),Z3735,(R Z5518 u90 90)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),Z2817,(R Z4046 u72 72),(R Z5675 u112 112)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z6625 u40 40) u64 64) u128 128),(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R Z1976 u70 70) u110 110),(R (R Z3075 u28 28) u64 64),(R Z4675 u112 112)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R (R Z7511 u24 24) u64 64) u128 128),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,(R u45 Z2312 45),Z3534,(R (R Z5316 u86 86) u96 96)⟩,⟨(R Z1199 u95 95),(R u113 Z2615 113),Z3797,(R Z5546 u112 112)⟩,⟨(R Z1736 u42 42),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4362 u86 86) u126 126),(R (R Z5715 u96 96) u126 126)⟩⟩,⟨⟨⟨Z263,(R (R Z6831 u28 28) u40 40),Z263,Z263⟩,(R u109 Z2122 109),(R u45 (R u29 Z3121 29) 45),(R Z4705 u112 112)⟩,⟨⟨Z985,(R (R (R Z7659 u24 24) u64 64) u128 128),Z985,Z985⟩,(R u109 (R u79 Z2424 79) 109),Z3613,(R Z5409 u112 112)⟩,⟨Z1360,Z2674,Z3864,(R (R Z5598 u90 90) u96 96)⟩,⟨(R Z1813 u103 103),Z2946,(R (R Z4450 u90 90) u112 112),(R (R Z5746 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5810 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1857,Z3017,(R Z4529 u96 96)⟩,⟨⟨(R u12 Z516 12),(R (R (R (R Z6991 u28 28) u64 64) u70 70) u128 128),(R u12 Z516 12),(R u12 Z516 12)⟩,Z2235,Z3327,(R (R (R Z4827 u72 72) u90 90) u96 96)⟩,⟨⟨Z1037,(R (R (R Z7731 u28 28) u64 64) u128 128),Z1037,Z1037⟩,(R u113 Z2521 113),Z3679,(R (R (R Z5462 u86 86) u96 96) u126 126)⟩,⟨(R u29 Z1473 29),(R (R Z2782 u86 86) u126 126),(R (R Z4006 u72 72) u96 96),(R (R Z5648 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5868 u112 112) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1920 u103 103),Z3044,(R Z4552 u96 96)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R Z7308 u24 24),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,(R u106 Z2270 106),Z3434,(R Z4867 u72 72)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R (R Z7831 u64 64) u128 128),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u113 Z2557 113),Z3760,Z5523⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z2828,(R Z4295 u112 112),(R Z5693 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z6795 u28 28),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R (R u39 Z2002 39) u40 40),Z3087,(R Z4687 u126 126)⟩,⟨⟨Z936,(R (R Z7567 u24 24) u28 28),Z936,Z936⟩,(R u45 Z2331 45),Z3542,(R (R Z5347 u90 90) u112 112)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),Z2628,Z3826,Z5558⟩,⟨Z1751,Z2885,(R Z4401 u112 112),(R Z5721 u96 96)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z6848 u40 40),(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R Z3182 u30 30) u64 64),(R Z4714 u126 126)⟩,⟨⟨Z993,(R (R (R Z7677 u24 24) u64 64) u128 128),Z993,Z993⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3617,(R (R Z5420 u86 86) u96 96)⟩,⟨(R Z1383 u28 28),Z2705,Z3874,(R (R Z5604 u90 90) u96 96)⟩,⟨Z1821,Z2961,(R Z4469 u96 96),(R (R Z5750 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5853 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1863,Z3028,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u79 Z551 79),(R (R Z7120 u28 28) u40 40),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2241,Z3335,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1041,(R Z7742 u40 40),Z1041,Z1041⟩,(R u49 Z2526 49),Z3688,(R (R Z5479 u86 86) u126 126)⟩,⟨(R u29 Z1477 29),Z2787,(R (R Z4029 u72 72) u112 112),(R Z5653 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6353 u24 24),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1948 u40 40),Z3048,(R Z4583 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z2293 u76 76) u112 112),Z3498,(R (R Z4892 u72 72) u126 126)⟩,⟨⟨(R Z1170 u24 24),(R (R Z7852 u64 64) u128 128),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u49 Z2578 49),Z3764,(R Z5532 u96 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z2837 u103 103),(R (R Z4325 u86 86) u96 96),(R (R Z5700 u112 112) u126 126)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z6811,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3094,(R Z4693 u112 112)⟩,⟨⟨Z959,(R (R (R Z7587 u28 28) u64 64) u128 128),Z959,Z959⟩,(R u45 Z2383 45),Z3572,(R Z5367 u96 96)⟩,⟨(R u29 Z1260 29),Z2652,Z3831,(R Z5578 u112 112)⟩,⟨(R u106 Z1756 106),(R Z2890 u128 128),Z4410,(R (R Z5738 u96 96) u112 112)⟩⟩,⟨⟨⟨Z354,(R Z6857 u40 40),Z354,Z354⟩,Z2197,(R Z3234 u64 64),Z4727⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R (R Z7686 u24 24) u64 64) u128 128),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,(R u49 Z2505 49),Z3632,(R (R (R Z5432 u86 86) u90 90) u96 96)⟩,⟨Z1395,Z2734,Z3878,(R (R Z5612 u90 90) u112 112)⟩,⟨Z1832,(R u106 Z2986 106),Z4491,(R Z5774 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5788 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1843 u40 40),Z3005,(R Z4507 u126 126)⟩,⟨⟨Z429,(R (R Z6882 u64 64) u128 128),Z429,Z429⟩,Z2210,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z1027,(R (R Z7705 u28 28) u40 40),Z1027,Z1027⟩,(R u113 Z2510 113),Z3651,(R (R Z5449 u86 86) u112 112)⟩,⟨(R (R Z1409 u89 89) u95 95),Z2750,Z3883,(R (R Z5623 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5860 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1870,Z3033,(R Z4543 u96 96)⟩,⟨⟨(R u12 Z567 12),(R (R Z7176 u24 24) u74 74),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u12 Z2251 12),Z3394,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z7802 u40 40) u64 64) u128 128),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u49 Z2532 49),Z3724,(R (R Z5502 u86 86) u112 112)⟩,⟨(R u29 Z1564 29),(R u39 Z2806 39),(R Z4038 u72 72),(R (R Z5661 u96 96) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z6517 u28 28),Z141,Z141⟩,(R (R Z1972 u70 70) u110 110),Z3055,(R Z4615 u126 126)⟩,⟨⟨Z901,(R (R Z7501 u24 24) u28 28),Z901,Z901⟩,(R u45 Z2303 45),Z3528,(R Z4900 u72 72)⟩,⟨(R (R Z1195 u85 85) u95 95),(R u49 Z2591 49),Z3774,(R Z5539 u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z2862 u24 24) u64 64),(R (R Z4350 u86 86) u112 112),(R (R Z5712 u96 96) u112 112)⟩⟩,⟨⟨⟨Z251,(R (R (R Z6828 u24 24) u64 64) u128 128),Z251,Z251⟩,(R u109 (R u106 Z2115 106) 109),(R Z3103 u128 128),(R (R Z4701 u112 112) u126 126)⟩,⟨⟨Z979,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),Z979,Z979⟩,(R u45 (R u39 Z2396 39) 45),Z3589,(R Z5385 u112 112)⟩,⟨(R (R Z1328 u28 28) u30 30),Z2671,Z3859,(R (R Z5587 u90 90) u96 96)⟩,⟨Z1789,(R u113 Z2921 113),(R (R Z4427 u90 90) u96 96),(R (R Z5743 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5807 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1851,Z3011,(R Z4515 u96 96)⟩,⟨⟨(R u12 Z473 12),(R (R Z6979 u24 24) u70 70),(R u12 Z473 12),(R u12 Z473 12)⟩,Z2215,Z3319,(R (R Z4815 u72 72) u96 96)⟩,⟨⟨Z1034,(R (R (R Z7722 u28 28) u64 64) u128 128),Z1034,Z1034⟩,(R u113 Z2517 113),Z3674,(R (R (R Z5459 u86 86) u96 96) u112 112)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),Z2755,(R (R Z3990 u72 72) u86 86),(R (R Z5644 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5865 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u45 (R u39 Z1886 39) 45),Z3038,(R (R Z4548 u96 96) u126 126)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u128 128),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,(R u12 Z2261 12),Z3403,(R (R (R Z4857 u72 72) u96 96) u126 126)⟩,⟨⟨Z1114,(R (R (R Z7817 u40 40) u64 64) u128 128),Z1114,Z1114⟩,(R u113 Z2554 113),Z3756,(R (R Z5519 u90 90) u126 126)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z2818,(R Z4269 u96 96),Z5677⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6657,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R u39 Z1998 39) u40 40),(R (R Z3077 u28 28) u64 64),(R Z4676 u112 112)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (R Z7521 u28 28) u64 64) u128 128),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,(R u109 Z2318 109),Z3536,(R (R Z5322 u86 86) u112 112)⟩,⟨(R (R Z1200 u85 85) u95 95),(R u113 Z2616 113),Z3803,(R Z5549 u126 126)⟩,⟨(R Z1737 u42 42),Z2870,(R Z4366 u86 86),(R Z5716 u96 96)⟩⟩,⟨⟨⟨Z300,(R Z6832 u28 28),Z300,Z300⟩,(R (R u106 Z2183 106) u110 110),(R u45 (R u29 Z3125 29) 45),(R Z4706 u112 112)⟩,⟨⟨Z988,(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),Z988,Z988⟩,(R (R Z2456 u40 40) u64 64),Z3614,(R (R Z5410 u112 112) u126 126)⟩,⟨Z1380,Z2678,Z3866,(R (R Z5599 u90 90) u96 96)⟩,⟨(R Z1814 u103 103),Z2950,(R (R Z4451 u90 90) u112 112),(R Z5747 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5814 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1859,Z3018,(R Z4530 u96 96)⟩,⟨⟨(R u12 Z521 12),(R (R Z7110 u24 24) u40 40),(R u12 Z521 12),(R u12 Z521 12)⟩,Z2236,Z3328,(R (R (R Z4833 u72 72) u90 90) u112 112)⟩,⟨⟨Z1038,(R (R (R Z7732 u28 28) u64 64) u128 128),Z1038,Z1038⟩,(R u49 Z2523 49),Z3680,(R (R Z5463 u86 86) u96 96)⟩,⟨(R u29 Z1474 29),(R (R Z2784 u86 86) u126 126),(R (R Z4007 u72 72) u96 96),(R (R Z5650 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5871 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1924,Z3045,(R Z4571 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7313,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u106 Z2271 106),Z3488,(R (R Z4871 u72 72) u112 112)⟩,⟨⟨Z1148,(R (R Z7832 u64 64) u128 128),Z1148,Z1148⟩,(R u113 Z2558 113),Z3761,(R Z5527 u112 112)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z2831,(R Z4306 u126 126),(R Z5696 u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6797,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u39 Z2003 39),Z3088,(R Z4688 u126 126)⟩,⟨⟨Z941,(R Z7572 u24 24),Z941,Z941⟩,(R u45 Z2332 45),Z3543,(R Z5358 u112 112)⟩,⟨(R (R Z1252 u72 72) u96 96),Z2649,Z3827,(R Z5572 u112 112)⟩,⟨(R u106 Z1752 106),(R Z2887 u128 128),(R Z4402 u112 112),(R Z5722 u96 96)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z6849,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z3183 u30 30),Z4718⟩,⟨⟨Z999,(R Z7679 u24 24),Z999,Z999⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3618,(R (R Z5426 u86 86) u112 112)⟩,⟨(R Z1384 u28 28),(R u113 Z2708 113),Z3875,(R (R Z5605 u90 90) u96 96)⟩,⟨Z1822,Z2964,(R Z4470 u96 96),(R Z5751 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5854 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1864,Z3029,(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z7125 u28 28),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2242,Z3337,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7753 u64 64) u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u49 Z2528 49),Z3716,(R (R Z5494 u86 86) u112 112)⟩,⟨(R (R u29 Z1483 29) u30 30),(R u39 Z2795 39),(R (R Z4030 u72 72) u112 112),(R Z5654 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6355 u24 24),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1951,Z3049,Z4598⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7345 u28 28) u40 40),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2297 45),Z3500,(R (R Z4894 u72 72) u112 112)⟩,⟨(R Z1172 u24 24),(R u49 Z2579 49),Z3765,(R Z5533 u96 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z2838 u103 103),(R (R Z4326 u86 86) u96 96),(R Z5701 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6817 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z3098,(R Z4695 u112 112)⟩,⟨⟨Z960,(R (R Z7622 u64 64) u128 128),Z960,Z960⟩,(R u45 (R u39 Z2384 39) 45),Z3574,(R (R Z5368 u96 96) u112 112)⟩,⟨(R u29 Z1261 29),Z2653,Z3847,(R (R Z5579 u112 112) u126 126)⟩,⟨Z1765,(R Z2891 u128 128),(R Z4414 u126 126),(R Z5739 u96 96)⟩⟩,⟨⟨⟨(R (R Z375 u16 16) u40 40),(R Z6860 u40 40),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z2198,(R Z3235 u64 64),(R Z4730 u126 126)⟩,⟨⟨Z1020,(R (R (R Z7687 u24 24) u64 64) u128 128),Z1020,Z1020⟩,(R u113 Z2506 113),Z3633,(R (R (R Z5438 u86 86) u90 90) u112 112)⟩,⟨Z1396,Z2742,Z3879,(R Z5613 u90 90)⟩,⟨Z1833,(R (R Z2994 u90 90) u126 126),(R Z4494 u112 112),(R Z5777 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16400 ok16400)
