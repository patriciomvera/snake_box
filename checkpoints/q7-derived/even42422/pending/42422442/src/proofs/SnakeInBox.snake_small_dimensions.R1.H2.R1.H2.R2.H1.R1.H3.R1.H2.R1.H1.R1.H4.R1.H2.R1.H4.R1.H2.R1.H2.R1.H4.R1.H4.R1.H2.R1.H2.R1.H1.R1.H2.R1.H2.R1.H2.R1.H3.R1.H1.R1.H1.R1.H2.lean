import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s38856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 1071986468182671468) (lf 57349)) (node (lf 990895282651873428) (lf 8264843990133075312664) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 13422411848) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061472918) (lf 127553281785876) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1677795335) (lf 3506491) (lf 1677795335) (lf 1677795335)) (node (lf 15637717129) (lf 7084324429206577840156) (lf 15637717129) (lf 15637717129)) (node (lf 581699) (lf 16509747227) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 130853024677926) (lf 1843297) (lf 1843297))) (node (node (lf 3288440841) (lf 3457393) (lf 3288440841) (lf 3288440841)) (node (lf 131403519221931) (lf 7822239229252087496734) (lf 131403519221931) (lf 131403519221931)) (node (lf 119310502109321) (lf 107761266884616) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 17181868148) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879251) (lf 11544059948) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 129751768203276) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 1098992670636671032) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 7084324427007554584600) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 10402988040) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627771322520) (lf 9002893894868871446548) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 8264952078723155656732) (lf 7181033515) (lf 7181033515)) (node (lf 112713432342661) (lf 114361021718576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 13960151096) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 29138736029715) (lf 702645109250031640) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 10603839518) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 972868788104249352) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 972885282792177702) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900690) (lf 963869287243235380) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104703966975552176150) (lf 100067638165556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308434414017740820) (lf 936831195394785294) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 134705476960436) (lf 1098992671441977412) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 7379517368183718068248) (lf 15369412773) (lf 15369412773)) (node (lf 4228243487) (lf 882790748645785614) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 13959872534) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049483) (lf 3391829) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 10469621788) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 14497218715) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 17181474884) (lf 1925283) (lf 1925283))) (node (node (lf 117108525670547) (lf 954852741669879836) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 1044949471886901256) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 972885283463266352) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094462601) (lf 13087801408) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 17181032462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815033) (lf 1044953874094161990) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3440943) (lf 4764852231) (lf 4764852231)) (node (lf 100617059360903) (lf 10201186328) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047669808) (lf 12349038648) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 107763145932836) (lf 14832804045) (lf 14832804045))) (node (node (lf 3154239495) (lf 3440993) (lf 3154239495) (lf 3154239495)) (node (lf 6936768500368374268044) (lf 7379481342685233922078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1477220814650114056) (lf 9002650693891923230728) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638241445) (lf 15839461484) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957683957892) (lf 918823944785068062) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 954857684640317484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 1153055654153191432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 140751448440880) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 221203) (lf 14228414548) (lf 221203) (lf 221203)) (node (lf 12416639129) (lf 117659958689846) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 1098992667818098702) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753998954686) (lf 17181638864) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1153055660595642472) (lf 1106053)) (node (lf 10551816850382935736334) (lf 6641539518842936737816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 13690847308) (lf 1548443) (lf 1548443)) (node (lf 119311441764505) (lf 17181081620) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9740205143286557491204) (lf 3440961) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637880969) (lf 94568469331996) (lf 15637880969) (lf 15637880969)) (node (lf 1630403) (lf 2097307) (lf 1630403) (lf 1630403)) (node (lf 193520556818524) (lf 101166881374256) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 149536802717704) (lf 3277175) (lf 149536802717704) (lf 149536802717704)) (node (lf 131403519221903) (lf 864777995108745246) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 127552476479496) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 972885282657959972) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 864786796906020910) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 112161863598126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 936845488911941644) (lf 16309199059) (lf 16309199059)) (node (lf 7852679221) (lf 1098997068683182136) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 872488965) (lf 3375389) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 7084333434206809341976) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 698139315498287116) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 140751448211476) (lf 1007709) (lf 1007709))) (node (node (lf 13624500363) (lf 3539273) (lf 13624500363) (lf 13624500363)) (node (lf 11745452171) (lf 100066027552796) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 1071953478740197424) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 130854232637496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004497941) (lf 864774695835664408) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477615) (lf 123155906297886) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 1153018270757289992) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 118761215803430) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 8265006135112823734324) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530389) (lf 91268994875406) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 1098997069488488516) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 1044920335231418382) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 134150485868566) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 123155772080156) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044231) (lf 1099008059235991579) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 129755660517446) (lf 1876069) (lf 1876069))) (node (node (lf 117108525703317) (lf 10940022812) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 8264961094718503436332) (lf 12148170899) (lf 12148170899)) (node (lf 130306960662733) (lf 1107999866670202888) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233580) (lf 972886382974910512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 864791189248278582) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 6789194530728616263694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716105818168) (lf 1108004268877463622) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9597689991) (lf 9597689991)) (node (lf 15637733541) (lf 117657945423896) (lf 15637733541) (lf 15637733541)) (node (lf 141300197744817) (lf 13288562758) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338135) (lf 127554355527716) (lf 6510338135) (lf 6510338135))) (node (node (lf 43433863667727) (lf 3539297) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 95668115193886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 6124985639985762959368) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 2097368) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238247673875) (lf 963877533244899358) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973740181) (lf 116559775957036) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879339946054) (lf 7231790286609372577804) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7315726385) (lf 1098997068146311216) (lf 7315726385) (lf 7315726385))) (node (node (lf 1269907) (lf 14362001475) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 918839882334961728) (lf 12953526425) (lf 12953526425)) (node (lf 135804250415303) (lf 9076870019049658892302) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248813248) (lf 1108013065641574504) (lf 17248813248) (lf 17248813248))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 1597573) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 7526983234382605828120) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 14227767374) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 936845489448812564) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279761125512) (lf 7822203199355556839452) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 118758262923300) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490649) (lf 127555160834096) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 105563719991326) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 17180983304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 1044953871812460580) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532435) (lf 11677491246) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 8707691942095406694412) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 1153056756886061112) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 6715425574329711493144) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12684992669) (lf 118757658820620) (lf 12684992669) (lf 12684992669)) (node (lf 680011) (lf 9003074038853966594068) (lf 680011) (lf 680011))) (node (node (lf 3020005387) (lf 3457357) (lf 3020005387) (lf 3020005387)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 140749837393976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 108864805060676) (lf 1876163) (lf 1876163))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 401453) (lf 95669054717996) (lf 401453) (lf 401453)) (node (lf 12249124496039062568972) (lf 972885280778911752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1071986469458493610) (lf 1107999868683468838) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 31337759285257) (lf 12215148598) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418967) (lf 109963242962996) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007239381) (lf 108861181181966) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880247) (lf 1153055658179723332) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109418018) (lf 7822284261949826400280) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819226783) (lf 792718756500865044) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 972874286601994262) (lf 6510321741) (lf 6510321741))) (node (node (lf 918820095354028164) (lf 3539287) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577765) (lf 7084324430306089467934) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 8707493781512778776584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 1769680) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339626117) (lf 783715955963707422) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308920467) (lf 7822284272944942678060) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 1071975467697684488) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 9002902917461288992816) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 13690830915) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543157) (lf 109963377180726) (lf 4362543157) (lf 4362543157)) (node (lf 52232641372183) (lf 1153018271159943182) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 8781713137456840015942) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 10134610055) (lf 10134610055)) (node (lf 12416508041) (lf 6715326497336932417564) (lf 12416508041) (lf 12416508041)) (node (lf 141300197695665) (lf 1769499) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376054815) (lf 17181212708) (lf 6376054815) (lf 6376054815))) (node (node (lf 86871016292486) (lf 3342691) (lf 86871016292486) (lf 86871016292486)) (node (lf 61026184060967) (lf 7527082316872943042590) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 8781316786604770230280) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 17181769832) (lf 1892455) (lf 1892455))) (node (node (lf 47830433718279) (lf 13087522846) (lf 47830433718279) (lf 47830433718279)) (node (lf 134702322573461) (lf 98967723868206) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879339913230) (lf 91268860657676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 202317388120112) (lf 936856486981173304) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 10478164980977407000588) (lf 15033172035) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 1008911876090347584) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 90169885884436) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 1108016364176457838) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 1597575) (lf 1597575)) (node (lf 999903581552459926) (lf 86871619387416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638600) (lf 8707691946493453205524) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 900803497552822404) (lf 3342661) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154485291) (lf 7379508363183486566428) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 114360350629926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474257) (lf 135251742343216) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 8781505959783715651726) (lf 7822338308443889827870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302231115) (lf 8781388844198808289288) (lf 5302231115) (lf 5302231115)) (node (lf 860263) (lf 9002803832771928522790) (lf 860263) (lf 860263))) (node (node (lf 118209782210711) (lf 864790088797028387) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 7527091336166825705524) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1062968268711362572) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 118761216049220) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 810731501045317656) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 9530466318) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 91269531746326) (lf 1810643) (lf 1810643))) (node (node (lf 3020136461) (lf 3440975) (lf 3020136461) (lf 3020136461)) (node (lf 26941055082509) (lf 918820091125661724) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834058006599) (lf 1044942876092203076) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547))) (node (node (lf 86321931657363) (lf 783715955829489692) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460911) (lf 7527082324569524437036) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323595) (lf 8707754990291166740488) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564993069) (lf 972878686393401392) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1261038683667202056) (lf 105558351306816) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9076653869361651925142) (lf 12080234548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 129751902421006) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 1071971073811923014) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 2617319431) (lf 2617319431)) (node (lf 12282355879) (lf 7822320290746845429784) (lf 12282355879) (lf 12282355879)) (node (lf 11806208975238779568176) (lf 11812429872) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6241755165) (lf 118761215672342) (lf 6241755165) (lf 6241755165))) (node (node (lf 918828892453707908) (lf 3473755) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915460010125) (lf 8264916051025648255006) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 6124958618387998687240) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 16376266868) (lf 6778560549) (lf 6778560549))) (node (node (lf 6641530511650192507012) (lf 878301993499017246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 109962706092076) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 8781713103371979554824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 1062963873080770608) (lf 7449927727) (lf 7449927727))) (node (node (lf 972878684850651272) (lf 1335374) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416639157) (lf 1008906378532208694) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 1153029266276384782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248936159) (lf 129756869296236) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 13355901063) (lf 13355901063)) (node (lf 11879620745) (lf 7822131141761518780444) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231151792) (lf 15570264168) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321375) (lf 108862791794726) (lf 15101321375) (lf 15101321375))) (node (node (lf 783713206178758790) (lf 3285391) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957880799342247591950) (lf 98966650126366) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311039013061) (lf 90169080578056) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986864231) (lf 134156391448686) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836371463) (lf 900814494413422636) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025317) (lf 8264961095818015064110) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097868) (lf 108861046964236) (lf 15034097868) (lf 15034097868)) (node (lf 16443662547) (lf 118761215950904) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 6715317487938654404632) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 8265105220901695832128) (lf 516139) (lf 516139)) (node (lf 9076798002144061571270) (lf 107762072190996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 1071984269159415912) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 1108019663248212084) (lf 286727)) (node (lf 990895282651873420) (lf 85772107743256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 116561655005256) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 129752305074196) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40133852209159) (lf 3350935) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416589961) (lf 7527046286976412385308) (lf 12416589961) (lf 12416589961)) (node (lf 614467) (lf 16510050422) (lf 614467) (lf 614467)) (node (lf 193520556818524) (lf 134151559610406) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1225005487863463944) (lf 3482023) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 97318524477583) (lf 8264961087021922041886) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 108860778528776) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 17181884534) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 11543273516) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 105564793733166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 134149814779916) (lf 7718232147) (lf 7718232147)) (node (lf 1108019665060905138) (lf 1107999869891428408) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1597587) (lf 3408153) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 7379472332187444281368) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 882790748243132424) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 936857584076898324) (lf 778333) (lf 778333))) (node (node (lf 13624254603) (lf 3375433) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 98966515908636) (lf 11745468587) (lf 11745468587)) (node (lf 125908377215173) (lf 118759068229680) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 14497022008) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719405) (lf 116558836432926) (lf 3288719405) (lf 3288719405)) (node (lf 15772246155) (lf 9002758780282980319240) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542600) (lf 1153029267886997542) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026202252887867526) (lf 1008905283517022260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 7527136372163099492404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509764628) (lf 8781325797102559870990) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023543) (lf 1107999870696734788) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 819738700300075032) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 891797947900542990) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 14496743446) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093899) (lf 3424597) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 8265096193911231774748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768159698950) (lf 127557308735592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 13960265798) (lf 1990851) (lf 1990851))) (node (node (lf 117110136283283) (lf 954870333855924252) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 7084369473998944649260) (lf 3557187603) (lf 3557187603)) (node (lf 121510062301381) (lf 1062963870396416008) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 9002893910262034235440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119307280507017) (lf 109964249645128) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 8781388847497343172622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 1062968272603676742) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 8265096191712208519192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187618913452080) (lf 13154607172) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14832803997) (lf 108862657576996) (lf 14832803997) (lf 14832803997))) (node (node (lf 3154370575) (lf 3473761) (lf 3154370575) (lf 3154370575)) (node (lf 8707709976289488486564) (lf 7527055295275178770462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1477237857281687560) (lf 1152999579059339272) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16443613413) (lf 15973679214) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309060) (lf 918841536971112478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 1008900880974069804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197556295) (lf 78074720927756) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976937) (lf 1044953872617766960) (lf 7449976937) (lf 7449976937))) (node (node (lf 221195) (lf 14227767363) (lf 221195) (lf 221195)) (node (lf 12953526453) (lf 123157516910646) (lf 12953526453) (lf 12953526453)) (node (lf 119311441748119) (lf 140751448162318) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753462083774) (lf 1062977069367787624) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 1138821) (lf 3358987) (lf 1153055660998295662) (lf 1138821)) (node (lf 10551960965571011592206) (lf 6715326495137909162008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 116561923440716) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 9002749779680795328532) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 10268778631) (lf 3473729) (lf 10268778631) (lf 10268778631)) (node (lf 828759099600830600) (lf 6715398554930970476572) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663171) (lf 2097275) (lf 1663171) (lf 1663171)) (node (lf 23623114846) (lf 108863462883376) (lf 23623114846) (lf 23623114846))) (node (node (lf 149536802701320) (lf 3375481) (lf 149536802701320) (lf 149536802701320)) (node (lf 96218744414351) (lf 7822284265248361283614) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 129751499767816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1153029267752779812) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 95668451000366) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 954858784151945262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9002803818478277361676) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 1108004267937939512) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 783709903281045528) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 10403020812) (lf 12953559197) (lf 12953559197)) (node (lf 778323) (lf 1044953870738718740) (lf 778323) (lf 778323))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 7527136358968959959068) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 114361558589496) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 134152767569976) (lf 1892581) (lf 1892581))) (node (node (lf 46731190542357) (lf 954852741401444376) (lf 46731190542357) (lf 46731190542357)) (node (lf 401455) (lf 7084333445201925619756) (lf 401455) (lf 401455)) (node (lf 59928551661581) (lf 936849886690082824) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1062963872409681958) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 864791188510081078) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 105565196386356) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 96766553096206) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 140751985475652) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199943) (lf 7379562404179991855128) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292335) (lf 1071941932995690510) (lf 12819292335) (lf 12819292335)) (node (lf 999920077649821850) (lf 135249997512726) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112711552835717) (lf 3408215) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 6420241643651337650206) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 1099008059705819244) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 134153707094086) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190661) (lf 10469531676) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301325) (lf 140751448113160) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 8560181059691454447664) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119309428007061) (lf 112163272900684) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543159) (lf 7822284278442500816950) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 936845489046159374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716105719864) (lf 140751985492038) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 12416589991) (lf 123155503644696) (lf 12416589991) (lf 12416589991)) (node (lf 106115557171377) (lf 1703963) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338127) (lf 129753378816036) (lf 6510338127) (lf 6510338127))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 6715425577628246376478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 7305577260705321746440) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 130857453863016) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830433718291) (lf 10603487262) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025331) (lf 117659287601196) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423038629232654) (lf 82472767504396) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 202317522370664) (lf 1108004267401068592) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 864792845495992472) (lf 7822338327135587500096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441649815) (lf 1153055654555844622) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 1071986467645800556) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 711652309242986520) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 1008923970718318670) (lf 1466523) (lf 1466523)) (node (lf 123709622493337) (lf 972874286467776532) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936280432230536) (lf 95667980976156) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681115943860034904130) (lf 1071946881670430756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345490641) (lf 129754184122416) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 900806792127774750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 6125057697579801018376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1153052357497307172) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145171) (lf 13087653934) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 936857583540027404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 936857587298123844) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 7084360455804573614104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864795044384964764) (lf 698139315632504846) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1007699) (lf 9076897043945958047764) (lf 1007699) (lf 1007699))) (node (node (lf 5167489035) (lf 3539277) (lf 5167489035) (lf 5167489035)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 891820488761327684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 13960249412) (lf 1876131) (lf 1876131))) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (node (lf 532529) (lf 6715425585324827770924) (lf 532529) (lf 532529)) (node (lf 12249124504285601153036) (lf 1153029265873731592) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941613) (lf 140751448358950) (lf 1941613) (lf 1941613))) (node (node (lf 10330428896601853558792) (lf 12214362166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237781) (lf 13959806990) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 118761216065606) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 8265006119719660945432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564847) (lf 10403102742) (lf 1564847) (lf 1564847)) (node (lf 6510321693) (lf 936849887629606934) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511117) (lf 7379472335485979164702) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575395639430) (lf 5460875831733246869512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 15570960488) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525670533) (lf 810737553727979550) (lf 117108525670533) (lf 117108525670533)) (node (lf 8929043885775664726162) (lf 8265006130714777223212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 1098997065461956616) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 1153030368069730352) (lf 7449960527) (lf 7449960527))) (node (node (lf 972878684850667668) (lf 13691805772) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825639449) (lf 918834384776822838) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 936849887092736014) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001711) (lf 1153052359779008582) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 15637880999) (lf 7084261378811794538524) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 1769627) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6375989279) (lf 96768163708966) (lf 6375989279) (lf 6375989279))) (node (node (lf 95667109314694) (lf 3178861) (lf 95667109314694) (lf 95667109314694)) (node (lf 61026049777679) (lf 810734799580200990) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 9002677715489687502856) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 134156257230956) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 7084369475098456277038) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 96766418878476) (lf 123709085556937) (lf 123709085556937)) (node (lf 1990771) (lf 936857586492817464) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 15033983072) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499739) (lf 12885540928) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 91269397528596) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 140753461969006) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 6420241640352802766872) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 123159530176596) (lf 4362575925) (lf 4362575925)) (node (lf 1008925627905638552) (lf 9002839851673342902292) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 2885787659) (lf 3162439) (lf 2885787659) (lf 2885787659)) (node (lf 3020251147) (lf 7527082315773431414812) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115943859833552900) (lf 828759098861748272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345441489) (lf 17181311024) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 112160789856286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7181295691) (lf 9002749773083725561864) (lf 7181295691) (lf 7181295691)) (node (lf 860261) (lf 1153018272770555942) (lf 860261) (lf 860261))) (node (node (lf 118209782145159) (lf 864790095440904244) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 819754093462863924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 140751985016844) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706416484532) (lf 1044949475913433156) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 8264952076524132401176) (lf 11611185285) (lf 11611185285)) (node (lf 4362592287) (lf 738675560569667598) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 96767089967126) (lf 1810635) (lf 1810635))) (node (node (lf 5167620109) (lf 3457359) (lf 5167620109) (lf 5167620109)) (node (lf 59926672416805) (lf 7822338307344378200092) (lf 59926672416805) (lf 59926672416805)) (node (lf 56630687948871) (lf 114362498113606) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 130855037943876) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190675) (lf 810737553593761820) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 810742496161595436) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 9002902895471056437256) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 8560118009296671146032) (lf 7315693645) (lf 7315693645))) (node (node (lf 84122774184073) (lf 12885426211) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 8265096207105371308084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 130851414065166) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 1098992671576195142) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764803079) (lf 3522861) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 7896107267041817853976) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 11812167728) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305045) (lf 1107999867609726998) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 94568603549726) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 936826796945555464) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 16510484598) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822122132367603810436) (lf 864780749256523806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 918828887218683948) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 9003074032256896827400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 1071971072335527984) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 639043) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 12214452278) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104419007622332438) (lf 118761215606798) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248936127) (lf 130856380924014) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 15637815461) (lf 86871887822876) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620231119024) (lf 15838961772) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1827031) (lf 13960003622) (lf 1827031) (lf 1827031))) (node (node (lf 1006739465) (lf 3375473) (lf 1006739465) (lf 1006739465)) (node (lf 91277957943850287122169870) (lf 7084369466302363254814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 91268592222216) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 135255903092846) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447049751) (lf 94568939372588) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097864) (lf 13959790604) (lf 15034097864) (lf 15034097864)) (node (lf 16443662515) (lf 1044949475108126776) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 7084252369413516525592) (lf 121506572181645) (lf 121506572181645)) (node (lf 516123) (lf 117660629778496) (lf 516123) (lf 516123)) (node (lf 8191327264458147414166) (lf 108861583835156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 1099005866923688040) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548871) (lf 3211529) (lf 140753864687732) (lf 548871)) (node (lf 8117414155484147122316) (lf 6346391613663047041048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 117661166649416) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 134150351650836) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1677795333) (lf 3375425) (lf 1677795333) (lf 1677795333)) (node (lf 15637881009) (lf 774704903049543708) (lf 15637881009) (lf 15637881009)) (node (lf 680003) (lf 16509788278) (lf 680003) (lf 680003)) (node (lf 193520556818524) (lf 135251071254566) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 149534520999944) (lf 3539313) (lf 149534520999944) (lf 149534520999944)) (node (lf 131403519221927) (lf 100066161770526) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 13959757832) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 9002803831672416895012) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 13087637548) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 900815588220796974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 135249326424076) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 140751448506424) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 774702704026288152) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 891797947497889800) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 972886381095862292) (lf 761939) (lf 761939))) (node (node (lf 11476787339) (lf 3424585) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 7084369465202851627036) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 1044931880975925296) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564909264) (lf 127555697705016) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 46731190509587) (lf 774708756306296856) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719405) (lf 8265105202209998159902) (lf 3288719405) (lf 3288719405)) (node (lf 1053954476615417994) (lf 1153012773199069192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 936857585284857894) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 12080930868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 864790089736650804) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 1153003977508569102) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896983) (lf 140751448604740) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 7822239225953552613400) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 114359612325902) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 129752439291926) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835723) (lf 3473749) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 116558702215196) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 130855843618926) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 14497136710) (lf 1990819) (lf 1990819))) (node (node (lf 86321931657349) (lf 963859940924637212) (lf 86321931657349) (lf 86321931657349)) (node (lf 7717953587) (lf 819749695416352812) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 1071971069651173384) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1153029268558086192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007063) (lf 13423108168) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813337) (lf 7379562420672666271798) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 1153011674090078222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716105818216) (lf 1071975471858434118) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 4764917767) (lf 4764917767)) (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 13154345028) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 13959987236) (lf 14832738461) (lf 14832738461))) (node (node (lf 5301854223) (lf 3490145) (lf 5301854223) (lf 5301854223)) (node (lf 8707655931444491223180) (lf 7822203200455068467230) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1477237857281671176) (lf 81372987424776) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15906676933) (lf 16376332404) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 89620801503262) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 11543363628) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61029271330887) (lf 936826797213990924) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449976881) (lf 1062968271127281712) (lf 7449976881) (lf 7449976881))) (node (node (lf 1286299) (lf 14228676692) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 7896107289032050409536) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610110881991) (lf 140751985033230) (lf 122610110881991) (lf 122610110881991)) (node (lf 135255903944894) (lf 1071984268622545000) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1204357) (lf 3457291) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 7084261376612771282968) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 117661435084876) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 6494001592850987663380) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187370119) (lf 3506497) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936280432230564) (lf 7084333436405832597532) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1728707) (lf 792723704772952100) (lf 1728707) (lf 1728707)) (node (lf 23623114844) (lf 13960085552) (lf 23623114844) (lf 23623114844))) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384971431) (lf 7896071241543333707806) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 134149546344456) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 972886382169604132) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 107214061289518) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 1008901980485697582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1153018271025725452) (lf 16309215443) (lf 16309215443)) (node (lf 7852564533) (lf 1153049060304551992) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8264925054926368129048) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 792710508485935116) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 1098997066267262996) (lf 778315) (lf 778315))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 15771984011) (lf 864776895597117468) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172896167502018) (lf 1044936279022436408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 135252279214136) (lf 1925349) (lf 1925349))) (node (node (lf 29138736029701) (lf 963877532842246168) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362477613) (lf 7822203208151649861676) (lf 4362477613) (lf 4362477613)) (node (lf 12249124504285601153092) (lf 8707691939896383438856) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 1071971071664439334) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301653) (lf 963877534855512118) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 900818886755680308) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 101164599672846) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 1153051260133146692) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 7527136356769936703512) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292319) (lf 140747891392526) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 17181098006) (lf 1810525) (lf 1810525))) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 6641602572536254922782) (lf 130303739125901) (lf 130303739125901)) (node (lf 963880284776317062) (lf 76974940848136) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 135253218738246) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235077) (lf 13087506460) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 7527136367765052981292) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 1044953869933412360) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833036972) (lf 8707755012281399296048) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 119309428007049) (lf 13690830883) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655833) (lf 8265006136212335362102) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 972874286065123342) (lf 1761367) (lf 1761367)) (node (lf 206715971502136) (lf 8707908146763358076998) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 11879637129) (lf 6346391615862070296604) (lf 11879637129) (lf 11879637129)) (node (lf 141300197728441) (lf 1704091) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510338079) (lf 134151425392676) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938911367) (lf 3195235) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 7084360459103108497438) (lf 1433647) (lf 1433647)) (node (lf 119311039013063) (lf 936830095480487944) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369543845) (lf 134155988795496) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 10940039198) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 123156845821996) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920480632667160590) (lf 8707538819708075819020) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 202317522370608) (lf 140751985311792) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1286173) (lf 15033172003) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 112163071557696) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 1153056754067488782) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 1099008065410072684) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 7822131139562495524888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 14362001486) (lf 1400987) (lf 1400987)) (node (lf 119311307448473) (lf 9002803822876323872788) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432214152) (lf 6715425576528734748700) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926090784102505085681668) (lf 792724802137096230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 130853695766576) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 109961766567966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 7305649318299359805448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 1153055656032239652) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488007) (lf 819754091852234787) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 123156980039726) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 118761215590412) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 972886384317087812) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 7379508360984463310872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 698140415144149006) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1153055654958497812) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1946263557) (lf 3359055) (lf 1946263557) (lf 1946263557)) (node (lf 59926403964965) (lf 7822320292945868685340) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 114362363895876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 14497120324) (lf 1925351) (lf 1925351))) (node (node (lf 46732801122309) (lf 734173611149213724) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 7084360466799689891884) (lf 11879702701) (lf 11879702701)) (node (lf 12249124504285601103884) (lf 936857583271591944) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742797) (lf 1153055656166457382) (lf 7315742797) (lf 7315742797))) (node (node (lf 1261038683667218452) (lf 13087719478) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 7010591510958326464662) (lf 954862082686828596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 14496677902) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 1044949476047650886) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 105563317338136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564831) (lf 11007123492) (lf 1564831) (lf 1564831)) (node (lf 6241820749) (lf 936856484699471894) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828892453707914) (lf 3391835) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304812916909) (lf 7527046288075924013086) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 15839395948) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 140751984984072) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960495) (lf 118761215885360) (lf 7449960495) (lf 7449960495))) (node (node (lf 7969822186296669536392) (lf 117653516173379) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543129) (lf 112162400469046) (lf 4362543129) (lf 4362543129)) (node (lf 12618104422856248672326) (lf 972878684111699982) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001695) (lf 1153055658313941062) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 15637733513) (lf 7526983236581629083676) (lf 15637733513) (lf 15637733513)) (node (lf 9445602264933595545776) (lf 1769595) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321431) (lf 101166210285606) (lf 15101321431) (lf 15101321431))) (node (node (lf 95668115988618) (lf 3195245) (lf 95668115988618) (lf 95668115988618)) (node (lf 91276186993368266130636814) (lf 7822230222052832739358) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 82472499068936) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 135255768875116) (lf 7047274567) (lf 7047274567))) (node (node (lf 47830836371475) (lf 810742501865848876) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447573) (lf 7379517380278345973806) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 101164465455116) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 972886383511781432) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 5829873772398985314328) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007677) (lf 8265096213702441074752) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 96766955749396) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326211) (lf 140753864622196) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335435) (lf 3358995) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 6641602569237720039448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 123159664394326) (lf 4362575917) (lf 4362575917)) (node (lf 977398781112287384) (lf 1153022669609173012) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 80396297311661228071944203) (lf 3211591) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7181017131) (lf 810733700068573212) (lf 7181017131) (lf 7181017131)) (node (lf 117111747322053) (lf 882802294390292528) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191888) (lf 107764488110136) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 954849988058923038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302214667) (lf 1153011673687425032) (lf 5302214667) (lf 5302214667)) (node (lf 860233) (lf 936849888703348774) (lf 860233) (lf 860233))) (node (node (lf 6715326495144419672198) (lf 98966985883700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 7822239241346715402292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200348022960848916) (lf 1153051256375050252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1103514964915290292) (lf 1062963874422947908) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 98966247473176) (lf 15369347237) (lf 15369347237)) (node (lf 4228309039) (lf 747682759824424974) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 101165136543766) (lf 1810587) (lf 1810587))) (node (node (lf 5167751181) (lf 3539279) (lf 5167751181) (lf 5167751181)) (node (lf 59926672416781) (lf 112160655638556) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834057990151) (lf 118760544624710) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 134153572876356) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235091) (lf 864776894657355804) (lf 117108257235091) (lf 117108257235091)) (node (lf 105564995961004) (lf 7822230229749414133804) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 1153030365385375752) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 1153022671488221232) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462613) (lf 12886237248) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 116560312827956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 134149948997646) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913385) (lf 1107999870830952518) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702584) (lf 12348489755) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 96768029491236) (lf 15101305037) (lf 15101305037))) (node (node (lf 3154239499) (lf 3375457) (lf 3154239499) (lf 3154239499)) (node (lf 130303739076749) (lf 6715398556030482104350) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 972855593964519432) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 2097360) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309074) (lf 864777994370547742) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64324987297813) (lf 7822338316140471222316) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 9003083039456151584776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 1098992670099800112) (lf 16040943791) (lf 16040943791))) (node (node (lf 237595) (lf 1597518) (lf 237595) (lf 237595)) (node (lf 12953526455) (lf 116560447045686) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248573974) (lf 1062963870799069198) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753999085790) (lf 134154915807348) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416491657) (lf 6420241642551826022428) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620096901296) (lf 15973179502) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14967038111) (lf 14496874534) (lf 14967038111) (lf 14967038111))) (node (node (lf 3288457229) (lf 3408241) (lf 3288457229) (lf 3288457229)) (node (lf 91277957943850287122137102) (lf 7527091324072197799966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455598217) (lf 96766150443016) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 17181818990) (lf 7449927719) (lf 7449927719))) (node (node (lf 87421443301523) (lf 107213927071788) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 864786791201767470) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 14496661516) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 1062963873617641528) (lf 16577880275) (lf 16577880275))) (node (node (lf 846763051944411276) (lf 7379400274593406222360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007679) (lf 123158187999296) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571222) (lf 13959856148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1108013066178445416) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 140753998905462) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 6420178589958019465240) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 123158724870216) (lf 1548459) (lf 1548459)) (node (lf 119311441764553) (lf 135249863294996) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 4899151881) (lf 3408193) (lf 4899151881) (lf 4899151881)) (node (lf 15637815433) (lf 7822194192156302082076) (lf 15637815433) (lf 15637815433)) (node (lf 1614019) (lf 2097179) (lf 1614019) (lf 1614019)) (node (lf 193520556818524) (lf 17181229094) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 149536802717708) (lf 3277173) (lf 149536802717708) (lf 149536802717708)) (node (lf 131404458762415) (lf 7527136360068471586846) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013001) (lf 14496628744) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 1153022670682914852) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171548823) (lf 810743601377476654) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 17181016076) (lf 14430150867) (lf 14430150867)) (node (lf 7852679253) (lf 1044953873154637880) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 114359612276744) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 118761215655956) (lf 761931) (lf 761931))) (node (node (lf 13624270987) (lf 3457353) (lf 13624270987) (lf 13624270987)) (node (lf 15772000427) (lf 819740899323330588) (lf 15772000427) (lf 15772000427)) (node (lf 125907571875973) (lf 1062946277337956400) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214430691536) (lf 129754720993336) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 15944596496389) (lf 810737553325326360) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362477615) (lf 117658348077086) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 936845488643506184) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 972886382303821862) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 12080144436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669491) (lf 7822284277342989189172) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 90169483231246) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 1044953873959944260) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 8264961083723387158552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 118757658837006) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 130851950936086) (lf 1728667) (lf 1728667))) (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 117658213859356) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 127557845606504) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 127556637229126) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339658901) (lf 10469269532) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 7822239236948668891180) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 1098992667415445512) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833233612) (lf 936857585955946544) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 101715094446217) (lf 13422362691) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655861) (lf 7527136373262611120182) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 1153012773601722382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338862825528) (lf 1098997069622706246) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 4765048839) (lf 4765048839)) (node (lf 11208532105) (lf 8265105198911463276568) (lf 11208532105) (lf 11208532105)) (node (lf 141300197744825) (lf 13288824902) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 14496858148) (lf 1826911) (lf 1826911))) (node (node (lf 5301985295) (lf 3514795) (lf 5301985295) (lf 5301985295)) (node (lf 8707709976289488486540) (lf 8264925058224903012382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 6051198663690790535176) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 16510550134) (lf 15906676901) (lf 15906676901))) (node (node (lf 17044108140563) (lf 107212987547678) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740197) (lf 8265096202707324796972) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028197523471) (lf 81373255860236) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449944113) (lf 1071975470382039088) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302683) (lf 14362632278) (lf 1302683) (lf 1302683)) (node (lf 12416622745) (lf 109964048269376) (lf 12416622745) (lf 12416622745)) (node (lf 122610110881943) (lf 1153049057485979662) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248821441) (lf 1099005866386817128) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335429) (lf 3522827) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 7379409281792660979736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 123158993305676) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 9002758786880050085908) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 13490004103) (lf 3522881) (lf 13490004103) (lf 13490004103)) (node (lf 1044931881714614408) (lf 783712102304301084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 882795697320525860) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 14496956464) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971407) (lf 8265006123018195828766) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 135249057988616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 9002902910864219226148) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 11678277678) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 11677581358) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 936849886958518284) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1153055657374416952) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 95667712540696) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058205) (lf 882790748511567884) (lf 12685058205) (lf 12685058205)) (node (lf 1007711) (lf 140751985082388) (lf 1007711) (lf 1007711))) (node (node (lf 1946263563) (lf 3440973) (lf 1946263563) (lf 1946263563)) (node (lf 8633859947400709554314) (lf 7822284264148849655836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 140749836845083) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 17181376568) (lf 1990885) (lf 1990885))) (node (node (lf 46730922074117) (lf 10939990040) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362477613) (lf 8264925065921484406828) (lf 4362477613) (lf 4362477613)) (node (lf 12249052438445024641036) (lf 936856483759947784) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15772246187) (lf 1098992669428711462) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301641) (lf 12214255651) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 7822320306140008218676) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 107761669537806) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 1153052359644790852) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 864774696573861912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564855) (lf 10403086356) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 936845489583030294) (lf 6510321749) (lf 6510321749))) (node (node (lf 774704907278172292) (lf 3473751) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390243469) (lf 6715389548831227346974) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 936825697433911304) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 17181491270) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136316053) (lf 774708756708950046) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308953267) (lf 864785691690139692) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 1062968268442927112) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307430383788) (lf 8781541988576371720240) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 828746454143238280) (lf 13691543628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 105565330604086) (lf 35737953542169) (lf 35737953542169)) (node (lf 47834326425623) (lf 9002803819577788989454) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007731) (lf 8781695123058330501190) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 13355786375) (lf 13355786375)) (node (lf 15637815463) (lf 6641539521041959993372) (lf 15637815463) (lf 15637815463)) (node (lf 141300197728433) (lf 1704059) (lf 141300197728433) (lf 141300197728433)) (node (lf 6376054863) (lf 135250937036836) (lf 6376054863) (lf 6376054863))) (node (node (lf 783713206178758790) (lf 3309923) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189316623) (lf 7379508364282998194206) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 8707529810309797806088) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 135255500439656) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830836387863) (lf 10603749406) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573477) (lf 7084360467899201519662) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879339945998) (lf 90169349013516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 202317522337840) (lf 1153051258790969392) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 10478020865789331144716) (lf 15033720928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 954868679756595264) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 82473304375316) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 140753327751276) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 1335431) (lf 1335431)) (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 855787295240175770) (lf 15033172046) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622395033) (lf 936849887495389204) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13490135177) (lf 3293509) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 7084360458003596869660) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 891803996086911014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474265) (lf 134152230699056) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 918821190637289502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 972867688592605192) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 936845490656772134) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532423) (lf 878301994975412276) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638307581975) (lf 7084369478396991160372) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158341) (lf 140751448145932) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706416615636) (lf 1153030369411907652) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 7527082313574408159256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 10403037198) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 90170020102166) (lf 1827037) (lf 1827037))) (node (node (lf 3020005381) (lf 3408207) (lf 3020005381) (lf 3020005381)) (node (lf 33538393350181) (lf 109961632350236) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 118760410406980) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887))) (node (node (lf 83418980732527781374738436) (lf 711654507528044572) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 7379508371979579588652) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 972886380290555912) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 936849889374437424) (lf 7315742765) (lf 7315742765))) (node (node (lf 1261038683667218440) (lf 900825483422752832) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361651925158) (lf 1008905279020580916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 127552879132686) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 1062963874557165638) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543577607) (lf 3440941) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 900803493592891416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 11141341222) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 936857584211116054) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 774706002561171486) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 6051171642093026263048) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 15973613678) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283269) (lf 819744752982736926) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 900814488709169196) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 1153049057083326472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 1044949474571255856) (lf 7449927759) (lf 7449927759))) (node (node (lf 972878684850667656) (lf 117660831105102) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719541) (lf 954863182198456374) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617996332616565440534) (lf 1153022669206519822) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249001663) (lf 127557846040680) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 11208417415) (lf 11208417415)) (node (lf 12416589989) (lf 711654508266242076) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151800) (lf 15570526312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 107763280150566) (lf 1843423) (lf 1843423))) (node (node (lf 95668115988614) (lf 3342701) (lf 95668115988614) (lf 95668115988614)) (node (lf 91277957943850287122169894) (lf 8264952079822667284510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 936831194992132104) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 17181802604) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832446984211) (lf 864785697394393132) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702859493557) (lf 819750794927980590) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027423944) (lf 107761535320076) (lf 14027423944) (lf 14027423944)) (node (lf 16577896691) (lf 9002902921859335503928) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 6641530511643681980440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 116561118134336) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 101165002326036) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 1062977069904658536) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3178773) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 6715389545532692463640) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 96767426125872) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905540248) (lf 936856484565254164) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 3154468875) (lf 7822230220953321111580) (lf 3154468875) (lf 3154468875)) (node (lf 125907840344261) (lf 891809493645049904) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764496) (lf 108863999754296) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 15944596496403) (lf 734172511369134104) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450033) (lf 1008893184392675358) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 936839991085285384) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 936856485773213734) (lf 15638257865) (lf 15638257865))) (node (node (lf 7895918115861830975622) (lf 954862087988478004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 8264961099116549947444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 82472901722126) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1103514964915290292) (lf 1071971073677705284) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 7084369463003828371480) (lf 12148056197) (lf 12148056197)) (node (lf 4228309023) (lf 828747553117241358) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 108861718052886) (lf 1827027) (lf 1827027))) (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 954848888547295260) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 1044943975603830854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 135253084520516) (lf 1925315) (lf 1925315))) (node (node (lf 99516339626131) (lf 864780749122306076) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 118761215557640) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930162339885) (lf 936856486444302384) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 119307280507029) (lf 12885450816) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 135249460641806) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 140751448621126) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 112160387203096) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702576) (lf 12349300792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 101166076067876) (lf 15101304989) (lf 15101304989))) (node (node (lf 5301723147) (lf 3408225) (lf 5301723147) (lf 5301723147)) (node (lf 130304812884109) (lf 7084333437505344225310) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477237857281687620) (lf 8707502788712033533960) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638241477) (lf 15571026024) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230218758660702340) (lf 900827138461597726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 112161729380396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 1153052355618258952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1107999869354557488) (lf 16040911023) (lf 16040911023))) (node (node (lf 253979) (lf 14227767331) (lf 253979) (lf 253979)) (node (lf 106115288719513) (lf 8265105215404137693238) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441748167) (lf 1071971070053826574) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999085758) (lf 135254427435126) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 6641602571436743295004) (lf 15637880997) (lf 15637880997)) (node (lf 565315) (lf 16375832692) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 127554489745446) (lf 1826975) (lf 1826975))) (node (node (lf 3288457225) (lf 3441009) (lf 3288457225) (lf 3288457225)) (node (lf 97318524510351) (lf 819741998834958366) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906181) (lf 101164197019656) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 135256305746036) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834835) (lf 1008900885470511148) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 7822284274044454305838) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 127552744914956) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1071971072872398904) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 7526974227183351070744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417835) (lf 112163608428616) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 14496727060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 140753059381352) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5407b84d3217219f42268218899b040402c805500a613347468db31cf60c0c13790b904d63b4c1d98ea10f823b6a266c10100b201540298e73099a1c5487b9105222e36d2882c71521ee0c0c6da50f7891243da739ce730e2a441288bd0b90e2a122407b819909a544562f484d08b7716ac2dd864aa2270d3c20b5111868e0eda887c04d02bd44367bc8fd70f823f7a885c2b10679442608781a2899b014c73e84890999441e27390eca20b43b42768e8ea207161c32551018a8a15da625cc4b0c9543fe376804f0961225e46d88969087246442150fd8eee1eea266c5eb09da133287dc4ef21f31c1c87650f78bd613b426850f58222105a879c04b0702057a424c5e90f751fde3fb8848815707ac05550f1814e03c2877c489099943b624484cea1d71c3438a8314a1c3122487050cf847600923ffc83f0d121ffc4744835a19e20d2874c56b21cf1fec41d50e586060a42871c2630e1e1c4c3f250e18e2a133a86fc22704c5437608a819ca1b7043c0ce50d98ae61a7a810c65f2041435e1518335063143562188200a1a719ac32990d18ad61a2445ac8b5219f247446e50cd82a6050401250cb827a053401250c98d7a1e62100c6630401431e33085c2a18b045420b50c38e22430624484d2a17f0fa485ec33b08e542ee244871509a542a60f290a8a173089c38a8262a16f19742b98558a16b161c2e450b38d9a1b443b850b18cc605242e5400583ca0012857c91d116942b63bb879690e31ffc438489592322252464c91d119122ee41588de8ff71fec45d485592362152855c7f9119942a633280058856080a001c33908e90006002800300021b6424b8235214f225c46d8846a14b10a457750238cca408a851c86d122220b2812c1e703d603c2479c6a9204a23ca850c7270e91427e19c908ea13b0a8c18a509b8e0a1c8a84cc2a30e8a08f4171509787ba3a2284ac6dd0f321adc39150939dbe1f0c75149018ff62402848c42908e5423e1f48472a0530f94814508d877e422e208831ca11303241015087845208ac20b50718c4e206c2b787ff11792bbe15182e695c3036c18e484b9096245c4494a238f7e3a8a4bcc5210c95200657085730d361a4c32e87e714462bbc5f38979100241c2842c7bd1dbd420603880f0a09f221c22e480187a207b4199904f08c2079c10c821b110a0594400887321022f44841c43720a142063d187e506123a3a838c57320e22cdc5d85077910e20ae48d882aa0e3107c1998bd116b241dc21b83cb0172079c10d845b01b6206644681070ffb1ff440c497997ce2bbc4bc8ab6966f10b4151833504722b4c2a682e295a708e421682e092f32cdc0d4897907d60f547514979a0462b4c0f2906f085e080c23180ad0186032409f897895a710745ac4979a0e225e40128ad320fb03b410d507187aa0cbc230888b0ff6205c083907701b6086a59bcb3714ba0794837907d03fe14ec064864b20ee41c483fc117043141f60f28139028a41c283cc88710d7246c4355071a0ee086410d818301d62714012506f89161234325506d86820d8a832c5810b3d41862c085d896af032c12182e895df2bbc5f34ad395a62d5c8379064966f2cdc8344aefa0e2418483683d115de41a483bd07720f610ec58a4aef966e41e4577507b8666117a59bc41d166d41b6830906ca0f310bc231814714b941de58a9075910a200441a843b20e7077c600867301ca083a838d06107aa41b68368c0116b22c54838841d20c941c660080e5162941be56980e516ad41b6811904ea0d70d1c8315069883e2ada827c33308c22214400883518022adc58a81dd01ca10ec827506781ca40d2577caef175a0394832c6732069418e151842d082d418619981e70432412410d8a5d07aa3a3c751830920b9417e08e81b4a0bb0eb43f2502d8c4640b282dc3d507a228d282cc42f028e118a82bc8011192176282ac20303fe10bc0af4b75887210dc5ba505385f60ffc1cf505186820e7a827c673041d288e5118c00a09b0f840eb504b87ce41160a781d8944741145118b86a093079c0c2821894473b8c3e98a2317cd411e36e872294470cac21c904708be118420c841b083a107c1ea8a23156d411e19580e711161fec40b8901020e403c3b680ad0e663b9c3de8c731dca36d407a821900e203cc005801f014e192c2af85ab1b771ba42594b8590822c4e48b884a95c315cc34d845508a61f6c07a8b8515c22c4c073875b1b752e168238b8501c636d2823c0e51b7641163ad8b8691d70cac6d540f581ea004c07b488f8ffe223a433c7ff10cd1fb63f688eb0d51410e04590418312075a59bd02316b1218e48188629447408c2318a23028e2cda42ec91d10b940fe0878024a07b079c10d503b8b0e171281cc23f052140de03480f0a06b077c199843b08be083c819c8852063247441a483d91ce20f2817c473080a0eda816c6270add40ae1f19029884e11ca813c42d05c5409648b88eaa047079406690218862080a80fc439083e0774190845f017222340fa88318ffa20c280ec1dd017207d480dc1071056246c40950198cd61a22100c1e50292080280bc6bd0d6a079c10c8187030a1eea231c1e50401118623183ed08c140560ee8653083e07ca809c1df0cda10ec1065011812e0762807c3290eb61dba346c51f0aad1a2e34686230d1540361e4843708c1) (ReplayFast.packedGroup 6 0x94c52d808889971224265438d80ea133a1c4c38d080a0e228ccc65b232f19d434f5195830e19f42fe51938292198c2e251918bd2132a8c7c5730f41463627d86df0e45462e5d59189883610745a051878c6e461622787e0834b3a8c0d88dfe8343069400a81a0a3073c04738835d1c1146066728d0d06ba33e28bfc43b0cda44728bec10f02b11e8632d86110d3d1e6e3d086af0f351d3e00d80c320a91d363a786ad0e9945ee35085070d4545e62b9865d0ac121664818858a2ef1e3c5fb517583fe043c82a485b9122216a8b9c29905f545c63768246a2df16b4325516d813e033a8b5c7770f3145a63bb86e90f31086e20484030cf2086a8b3c3a9074e105a8b2c6770d3d458e22583b4a2c3043c0cf515f9ef63dfc3b18f7ca2bb039c3ad8dde8467087c01982bf0465456e087815ea2b3027c0775157813e034a7add087082e1dfc1a94f579eb23d6c3b18f56a0ff079c83f864aa29b05048a642638e26098a8aac7e70d4914d62228534a2a703cc152809f05d14546243865b0cba12d28a7c33b0852431622484788433431410c46a7867611e2352c6a70c6e1a9243ac91110e94536331846284070794101514b8cf21a7a8a2c09f01a144f60f581e501a144ee2c48782a273027c078513586d20562899c229054a0092898d02b226942f61c98254a00711142394f8b85da1d827c3c0170d8d39fe38084bf890212fa483d0030f863e2a422c48100ce13023c8c05900ce34ea11bc6d7046e1e4442288f9120d2f961a3841696eb1efc7c34a5b9626200a525c1170bc6164a520c11102b123fe13e82e091871694325476b802a006c078441385460c4a1bcc91111850b562438501008612ca168c6c70efa192a163c6810fd1000637187470e9200042a9854f0fb21f4c3ed91330ed60b1c34f85b50f421e5c35b8409082a320c3e082d105c20de465542d1866a1d82163c6e30e8e1d2400085530fb644cc204841508261fa447f82c705aa11cc16883830b7e45123b5c54f0aa61b8c3b588ff8f4216d4639476b8dc61dac3f4869f0b6a1e5c35b82d718ed1dae216841505aa42f216bc4ff0e450b56214837908e20b82163c429066e44c471f40018dc61d1c3a490230a4e1e14399875105ae1f643e987db227244f43b582d505a20b1c8438417067e1dec3cb87990b6216e41aa836b068e41bc363875f0e060cec000409b89723ed2000c31f05620002018c3cb1491000676987e90c22181438e871b148200c447f800116e900c61e683d5178900061118d751cbe3a746fb8031013608dc23f8001023e001c42089170fd529063f486110c0a184c5208a4b14b61eac1e58eac96eb2dd45f28bc50f560f347564b7583ba0f5420f8b7508c231842008885123a21ea3b5c6e30e8e44e489e87db0fa60b5c3a482b10f0a1ccc3a8913b080e104415182cb0ec21adc381870f0e1a1e5c3cc85b9070639fc81587e90c221dac1948e8ca293087c85382368ed70f043b5871d17cd39fe81587e90c222e1c38e8e7e94971fa43088a4aa28f10e422d490f887211723fcc7f9121d23fe55b871d0ed71f3448787f911fe1daa8a2c7970d6e1d828a1c47f092d35a6019803b1ad1226e48b889aa27b18f43248558a27744e43ed87d305ae1b8c3a38749227a44ea73fcd7f1d8e39fc7348eb71dde088437f806700661b641198b8504a5450610f8232a27b1b8c16d84170ef60dbc3cc513b8a4e0b84202842d08521e643d087e90d6e1b0c2ca85b90c26181430890950ec2132c89e802700a2450414683111d4244ac89d514185da0fac138838f22823b1c73f8e691d6e3bbc24082210dfe019c36c849b109609528a0cec30dea12047598e7b0d9a126c110884b04a144f689e83eb04b20a3c1df913f80d6026289ec28d052a096c04c513b9d321f0474851398fb20b5c37187470a821554636864b225e169c3cb47798e061c8a16bc6e30e8e1d2481187d90fb61de40f484090c7a191c324869f0ab21fa416b80cb08e640ac3d085c3226b0fa40ac47798fb61f6437187490e8e44d416b85410aaa0b3416f869f0c96105c3f4877908e60dac3cc51358fb61f6437187470e9244d435b877b2272197433087e90f4210a420b82c7205544e63ed87d90d3e1fa421491378ec20a8c20b51358dc61e5c3cc8661085a1a7c2ac87e90c8a170c1bd837108e60b1c20b51338dc614f42a787d90c961de42d58796a2630de4170512f8ef2192a896c3570d9e00dc11a512b9af603f46d95129821e056a893c1870cfa087206cc67f08aa1f8a06ac0d500160362824c44d20914496330849d0ab1448e33d87b70fc144860ef843f02da083288fc1df088203a4107511d8d12117c88dc8e511ce223288cc1e70431441633b91048a6b0a8c19b83188a6314c43138534a22f193c34151058fce43de22487e2a17319c40ef816f041611f62ec8163a15620e20aec15d001a058a23dc47d080611ea848c04d095d1fc640287ef800e1fc43f74e8b8e561492739c0a30a76034a269c07909a538fe19b9090904b244441244d3891217dc38884d29c73114c3f243038dbe12b207bc05700b2016c02a8053020203dc6d88e3f1d1639e4181826f1d8e38e43898ecd0f8209ac74f4e3984de3b1c113826b04c63a7c1d987c11d991336367823281ef040402b805900aa014c24484cd18a6367c71c8e3b0606)) (q (ReplayFast.packedGroup 6 0x1fdc11a526f80ce1c048d94a5b94b61302936c04105c9172e03785caa4d7149c2bb5269828e10bc933c66508c549962a3857ca4c70c2407952178076126411a8595242d15863f484670fc9156e2ad863b0ac148fe58991d9238a006c91f51d98e02019c58991d904a54986188870f21bd16ce012818f01dd16462c8877f023516a62d985a8a4bf110c23a525d8d0e207446f525b868e0e0a92cc2ab0d8d16fe2df84b4a4af1ad43a352558e5a494e05082aea4a3111c23c524f8e06472a926c6652469492e2278416874b0e940d1437b86f61702924c70d2181491e32d85c2a48b1154921c67f2079490632e8556a47f0e3c0d1523d8daa126291dc173098148e620183bea46f0d1c1c252358856118a919c447042948c61c89088a45f1b7c3bc522d8cca07fa915c6450ab1489633f8216a40f19e410b51e98b7e36ea8d4c06f21dd45d629080aaa11b112c84651358fe62142871c05f240d426637b8252a1271c3426850899cfe420e8da91c4a0fb1b6c39150558dca12c280ec67920792dd632f81fe94b7228442982528e2b1c54268491d80b2296a48dc1e522e908de10f8236922f079482a4911884a407224bc47f092d000639380009213089c8714903a1263b9247cc487244923c602c91be91df121c8d448e780ce47a2472c1112269236e3de8b74899b087c26641f383ba07ca104c1df0411083e0ef820e91b319948444231843e08c211ac21f046907d60ee81f483ef07740fb41ef83ba07ba0f8c1dd03e1124e23f8492892b11fc24a449b88fe126a46bc3c3210508460ef8210841b077c106420b83be082a12bc22104ad093e110824e8983120426042538442094a128c22104a12356228907c91230cd484c44c38902130a406c891101921e64488878907f224441f4833912220ca40dc8911035220e47388e4904f239c41347f591061fd2404c88310111fce46d87f2913f236c44f47eb92061faa458c9031161229e48188a6902f240c40b48a592222292436c91110d9207648d881c9017246c40548ad923622b243ec91d10f9043648e810c813b247404e4873923a21ca469c8f91211001e48b80068d5323c4354488191de1aa231ac8d70c6921fe46c863490fb234c31a481d91aa18d2200c8810801203e43f8400901721f4200410d903a043204ec80b01392036407809c8fd7203404e40078fd6001a3f9c7f3000d1fd63fa8006a3631b8c8d852298d7a1d228efc1e523bd47b638684ca80c301848f652278cbe452a8ccc6052331471603391c4877b12241de438d89120e328b8c22522e108ce3698232949712345254e7f80ce39fa6b4c0371ad1449e0f391269d17122c745511f8ce6447a848c487212138fe2228e3e8607121c181502183ca408208dc1e902350abe11482ae8a4b122c29241fd83ca07f20ffc1e503fd08160f28204848f089412344af890e12ba25ac4870969134624484d086a708ac1a94593891a164a10bc1e7042d08760f3821c842b079c10a44b1890e12c2256c487095947fe38891fea247113c89150ff890e43fa912c5470961488e208840d076d48862c385f885d705f401242e585ca101c175521f80de430290ec01b019d486e03792198e1a43b28cfc6e5233d41ae225906aa42f0d540af48539106214a90ac5210ab9125e01a80bd092d484e00580f28e9f19943a751918e224642908c59b241f237c460c91b118142ee03d90baa2df044c32545bd8b7a45ba906c22105e6094a24cc47f093109561108254a4171c2c8e5426380ee089c1d98262a4131b8c85651b3844246ca466c635119a244446b52078dee46fa902c0752181480e03881a2a4031ca432545f58e4e1d1a2f7c5f50bdd13ce03c84f28b5316a432551ff891201e42fb84d0923319842e244cf891201bc26748f5923223d28fec01b01f1470636f91c0a3f7135439151f98cee1a8a8e0c5b7238147de384872290f7247443d840085af1b7c16b44eb8e0e13aa8fac301082d47ce216838aa37f08848df51f1819a056a8f7c7610d7a1eea8f6c6fb0ace12fa8f5c6bd0ec147a61c891c4a3cf07248f2c03f0131478e224902a8b97122438384f7099d171e2e386390b9512ce24384b2a3c3114c18a51df8cc607fa8eec6ad0ec1476e32286410bf1475e2038312a33f121c02491d686d30dd41b48416a17b088485e43a9874e0ea416244f38e0e1224279919ea3b30bb407951b5a36a227a8ebc553096115462a8853f0c9513ae36f84ea8bdf17bc325511589121c142799114a3ab19ec3f151d3831a075a476c91911da1aa28e8c22100b242f637f90bca39f114c20b44eb89d61c8a8e6c47f005e12628e5c7270ec144260de9108a383121c8e046018c021d1a8e4c2210dfe0e6412a51c78e0e122427984cea38301348e051c584421c0412a51c388aa19fc3f051c189fe12ca8dfc2ef04a546f622a91bb8cfe4462169c22101ce094a162c2d3058a105a8dcc895113946de3dd870b220946d646d88508bcf19042ab45e38bce178c32551b385e2094a8d8c7490c031af43cb45ff8bfe18fc30051af80f643828d6c6092357161c2fe51a98eee1ba436351a78dd216d416a4dbb890e36ea8d2c089100f236c40343bd8e2201bc26843bb8776102c1de51a3807a455a896c21f225946863cb834b0f35467e2f584d0a33b0034004819ca33700240cf4a5b8442) (q (ReplayFast.packedGroup 6 0x331e65e8c59185603f40808c3700d2308265ecc59185603f465e42b780761b64a0a82b6997b409461b4cb7996e331c26b8cbca82f1ac43598024a7eb1b9402184fd27e950568539142a82707a40f58487008600929f4c415081e4fa2a08d0250625503e36d85f4a81b0f9c145540b8db64282a04c7050fc94fa618a93e8985f00a40178c2e98c7318c26c8c66a19343243a452fb8db64bec3a54c25997a136465b4c23984a135c6114c27984e137465a487f8b0214a443f50e1a1c20a3aa03c4f90a8a16d425654058ece3162a01c6e70e8d5006026917ca7ff016c260437b83d2079431e864702b60dec0ac53fd8dca4fd29fdc6b50e954fe636686cf193a013c64653f78dca13e49fac54509614fce36d85050e45325e64b8232a7e313b490c52b98ed231da64bc847100e4ae207ccc4301f2325a9f7c70323194fb60f581e701f30c4407c53eb8cda4eb29f4c1eb03ce03e29f3c43b08b94f960b7820aa7c702fc0fa53e184b20f8414953df829e0f9c0ea53dd8ca202fc0fa92d727954f6e37286e30b814f6643a8888a7af1cac32553d58452089c18953d38cc6029c32553d18ca64bfa9e7c191032e00929e6c5870c0e170a9e5c65126a11e9e3d387870f914f26226867d033244623cec6b70d561e729e3c5150a1a1c1c86053c58ca64ea29e1c44d030a08529e0c67d030e085a467c7fb119d4efe33e818722314ef633593bb8ca64ea49dcc8bb0d114ede072820f276b20d434553b38d16041c9d8c81b11d14ebe0648204a75b1ffc10753ab8c124e3a9d4c425017207d29d3c57b0ab53e6e7cd8d4109b23ed29d2c7290a494e8e2f0864aa74338e4952864aa73f221c22d485787a2215a9cec14707114e6e03a8602a7331bac123431b84b60a2a18bc31b081a0c5a9cbc14923bd4da62179368a7130a4c9c4828aa72b160443e539384b20eea9c8c8010aed4db63db936ca71f05242e1538d84b2488c18a538b8316075a9c4c6e1048d4c361e8930ca70f1c5c3e2538588a61f8a9c1c41d065e116a9c0c65f20b14dfe18c826b06394df633a860d0d3d4dee3c78c02a6f311243f3936ea6ef0d0499353758272163c08d53738856427e222909ea6e302f46ce53298cbe10ac23184490fce19dc9948476a6df109c1f28476a6db06341dc52db8c264b6a9b5c6770d414da60a381fca6cf03a4433c2fb10ce15ba9b2c11326c71df42c953618efe4af29afc42708ed4d763a89104a3f31f9c8fc535b815a1934101535985f620f443252d98cb64b629abc25906294d562038403080a096418a87d3076d4d3642e82fa90af1e3c20e934d110e116c1fc83f705860d8c4368856a69b2154435934ca6a7116c1fb8362a6a31464299534f82ca41829a6c2c307fe0d8a9a5c6770fc94d263d5839ea68f09848b153458fe622029a1c33b26830f7423949138d06220c489533f88520cec99d533d84720d241c1533b889211ca99cc42d068e4cde11c8382a66b0d1c1c353338ff615ba998c48f0ab14cbe37284b2918f21cc3d588d690e321c4463532d8a3214b2995c65f2042118c02280c102720092994c1cb0d414c9e21f867102f61eac108839f264b21d441c53238dd212c296dc67725b54c8632f8462a63f114c1894dcf81ea373a98ec58b02354c6e41988c6a633223c48a531788520cec978531587d2022c0eb50bf8852112485f5313828e0e1a988c23907094bae214833725d54c3e2c385faa61b1e3c3e4530b8cea183435053098a3215ba968c6af25a14c1e21492f0a60b19e482453038e22132a980c0ad045a0b8297fc12903e54bf636d874725f71ad439152f98e5e149297bc41105c54bd623992f3881a0b8a978c4490fce11e28f5d1b70e1647aa977c15508c54bb62248476a5d7111423c52e9888a0c622d3c5a70c954b9e25c85dca5cb197c91a52e3856a202a970c173073d4b7e1a0887aa5b319d496c52dda5ae14ba96dc65b0d414b6630286a090cf219c45e52d7916220ba96ac711099d4b4e17082a70e8d4b4635e8746a59f096418952cd8cbe0012965c65f04054b2603c90eea58f110c1ef8476a58b02f40718323101f083c3f5c107072f205c41d42b78db24a02159c1bb22c107ee022816103ca07ec3254177843e1204402880310862c4c44d9141238a12fc26082b705660e5c1ca8177101e1fbc28e87eaa5871b843bc503f80e240fa960c70104a54afe22791baa57b04441a952bba546105a930c07324c143ce2dc90f2a3fb01c48fe81a6a57303dc04452b785f6218c40752b58cee1f82959c075243148f62cc923c90ff19542b787fb10fd3e2e7c58252a53f1adc8f5526589f24992376c6ed253d485e36c9216a56319f481e52af8ef60d4a956c049095d4aae34d8578a5531b3c94052a78dda013c25a52a581463a2a951c72d055d4a862358416a53f013c25945df8bca177c32552998d9a4a6294ec5b721214a6e36f84fb11f147a602691e891f3012447c52998932450c32a8581252f14cc458887ea52b1b5c94051b38dfa46ca947c359251d4a4e03c90f8a5231b648a152898e0e4a22947c6d704694a3628f8730a5170d1c1dc528989de0e32943c1c3227d4a16221902aa50701a404f91d8a50300cc15c9140a4ff00e41ab8234a4fb018c1c88254a4f71a6c2bd52798c6e17f293bc42d15dd49d60c0811aa4e718fc34f52719132) (ReplayFast.packedGroup 6 0x4f4e1b682e8a76f0bec42e8884a757051c2178204a6db10bc231532b84720a52962c44125894c4e0f293d2a62319ac9db4c97884a4f72019c033192d4bfe327859e8e9f002c3a752f78cd24182618c6d718614bbe02d9426a59f113c9b652c18b0e4eaa619c67127c9308e6198c22a55f10bc98951bf88464bfa1d2c42d2621078e08a83a483c3017c8df410d83c2043204ec1e3013920360f1880ca38f0cd48e35185884a4612948c03b25214a6603392c0856701ac159527f8cc64bba8c8c489232145c6223901c920f241c3de87c11f1123660f288d891ab079c46a4c498856080238ac371189116fe37485be80f701ec38a404f809e45c291ec447277d471e229875f04ba42728d2c6510d11461632c93e2a1c319e430986a0a133196422e907727c541f632984230d0e22ec9e84f8ba1fe467c1704f8788c6080c04f90cc998b097c034828e998709648b14cbb8cee461265cc657275114f632c853c996b10c49954cb382da404a654c347030a0f6c6339225062232963f480d8994719a4329868699430f542304c9f887e0f340b68209107620e4431887520a511f623e820c993b083c64cc3970211324e2178200992319c40b7820c991f0cc44884c8d88964b3a633c185089a0ed2631c411080a08e41714c51885a4bdc1c2454f809a16f4997453d817607d21d1c53d0a9e192a1d0c3a307ee0e82625c67321d2082a624c111255d311602c90989887225442192168b7f01342df4c4180761b6424c4c3f80d6043c0dd81a2986b07a40f58c408c031b8c3004c2b985603ec61b4c3389b613746594c3186ba08d2617c6e5280d30a644a8c3a984b002487645658db2159206bc6d90076035a324c099039a0a32014c029184231b43248c2518f51926004803d1979159601d864881af48f41ae927080c31c040338b131f15015601d86d9228100a663d802901ae135402a8c51233e331a02acc7b00c200a406b80550aca318a612d42f198d03e603a902481af00a426a8c7b00aa1c1c83e402998f6015436d80d700521c1c07c40d781ae00a60148c6681af035c8128c4481af316403a8c348053015461280290056035c6178c29238230c206bcc25005a315463d8061184a00bc0f281eb05ba50cc06b4c2580c231ec663942f184a331c62c8c33186a079c61ec073227130ce20a840f03ce0c5407a8c34984b331c62c8c7b00aa1b6c39387470e92153416e8e6518f6153438187270ec20bb461283111869309663d854d0a4e016c64c94332582212c9484c1f80323e1a324d143214e45022b2c4fb27f9018662c8009197a011c024802700aa31ec3248c33187a3094a1a82731886016c61f8c1f036215940448c471006226c0304c1f801232f40228c1e987f03fc61f4c47984e06c48d28846988703fc6214c258e12002465e8049184a4fcc6284c3d80aa002465e8c4918f530ce6238009197a31ec02a86db186600249f480ff1879311e004805518f609246258c8d27d203fc6234c8d8012312465e4c4b801232f463d80550db6312c619824900124fa461a4c4b801232f42828c4a98a332d426c8cba989715342bb4c498db630ce393874701961d22324c055001243ec02a86491981309e36c927e8c9300248e340f989de1c8a02ac07f18f6331c02a84d5233e03e426d84dd184e32cc6198009008e438207cc055198e31ec26a919f194a01fc0f281eb1972136465f8cc309121534324942301f1192600486489883089402380248c9303fc8128c4880ab015463b456581fe310202ac055198e31ec2b2800900ea50bc62245658c9201542b28c7b082a103ca0894148acb1924663807f0aca32846198047051d30cea178c7a8acb03fc3b385648c93015462c8c3300f603fc3244c3380f64fb46198c45994230d607f8c4498674fc462380ff1945307e62880ff18651926a0285658c92190c31e8647204a312a0edc131046903e606b82dd051d0156663856503b60154013802f005a31ec0f281eb2866035c16e8e65191e4fdc648405598f607940f5805501a250bc06780f905620b7444c8c1f1cc903e62938c3480ab31ec004804501f232342938055112a30d661d943281f3011c02280090562015442184cd18a9015602a81e903ce201444e808901fe06a463386f509821734812819f186606ac61a405583d6079c02d805900aa03e2646c1e501a9076e64f805b18f607940f58c9318f6076ca1b4c1f8fee13320edc6f5183e02b40ed81e50092011c9fc8c9d191a32a406a82b1099a2104423889b112e12fc26091430a3219bc94c4ca998f615346504565998e31ec6628c9f1952016ca1b80270ac950dea178ca08acb1bd460f80ad18f6076c0f28049008e32746468ca10a9a035415884cd1082211c44d8897097e13042b285632531331663d86490c8618f432380ff0ece312c662942f286b002481254338a9a154c65a4c93804e00bc0168c9d191a154c16e80d698771b348a148f18e0223c2030cc3b00c2324a652cca509ba32721dfc7b7077d50c60c681d2a85f153489e541783d207aca0b542d8e161d82a15cb85228150a620a840903ca07ac06880d5008e0b8aa13c4d9097d509602280cea84707a40f5822700f60092a10c30901e9507e32481e50c7a07ac06a80cf0092155aa0ec6170c1a132aa0dd11f283340cc22e54158e1a472a294c52910f9)))) (q (q (ReplayFast.packedGroup 6 0x5441c1553180e601dc6cf552f879a294aa96c1090ede54a640d890498a30914628551b801a068aa21c33b20554ff60728c168f171e2c5fe91e38676478a7b3cf671ec61d8c7b24a2d807e0e223c5c4570eaa0ccca8d83c107b21fa45f18461086e2214818878b27fa501a3c5c4570fd20ccc9fe84570eaa29aca948087180e0214040807f2a361fa406c875123861c2c3d1867f08aa0f04199846111121fe4412888b12022214439885d07b22f8c21b823913e627c44f789ed145a07942168b9512121e2c60d9443051e1c5c3b7478b8f4e1f243e587850f161c64a95839f036a0cfc08e838aaa5705940b4821d01b60a8417d86a9053e1fd2a94d51b0782115c19984611112209444588170eaa29ac08480db244a05940db551b88ae1d5453583d508ae546a957c453255d549e2289062aa4b031c17043b983320ee2a91c16d073d54860b29118a873198ca1c4a2d866628b2a8fc43707921172516ca2d2a3b1fa474d4a2d866a28b2a8dc7e91d5d242633f84551211501e5358b951652501c5f14a2d8fd251a43f487551d3608e473882b106aa28b41e0826b050a0f6414184611d0e3bc45bc8d11110a1b3c37b805910ba21cc11888411626094c12a845520a719fc06c91c3223240f43a887a302ca036c8294a2d8fd232242168eaf296628b41a3844d0872105c14b951b08be107c564551b910a217406c92430ea2036c17d55198f6e1f92a8bc4170cfe52f2a82c88508c1540e0c381d2a983053c1c454838ebe38e2a3cc57b1b654abe3af875d290532a64088813215e20ac2b7862703e91d56654875529820d1c0f2842f0896051c1ed8383255e1bac4f9947904b20edaa60c75519520f6c1a394c116da1074a825433a88e03943f54395a062038c1ca862f041d31766308c5d101532a63aa950307b60d1c5648ca9259e107c5948c1d2866305aa57d4af0a79545602480ceaa070ccc3aa83db068e2b245ca87e9089e4b3c20f8439183a3224a82845f085a221420b903110ba0a5ca81544d867e5132a89c23f0705544611f83888e27114c3af83150e2650eaa87c5791d41528e19e8e888eab0f9c3f48754a03702ec80d4755a9462f8a150c2a10eaa0beaa86c0e32069542e0728d62aa131034174550784b2319aa7fd03129fd54165978b9516da4b3c21c8299183a117c442903110ba540ea088b29030a319c912824901b60bd2a80cc17110a40c4a2354ffa88e305aa7ec41f0a7953ee3a887a3287553e602485c2a9ef115433f94c6a9eb01a403881d0a9e7071488c54f18876511aa77c71d0ee153b60c584c70bfd53ae4458458a9d318e4322855ea9af053c1a494d6a9cf08aca4354e588a619fc65283092079538e3269058a9c30a9c20b439583be40c442e839510f5537e3fe810885d7060c1755481819a5202a6ec45529b7036c92154d98d621e5aa6bc17d2639535625c856aa9a718242c39192a9a3110410754cf83d20d24831548f81da523aa66c7e923854ebe0a893ae97e303945f8541181c61104a0854cb90b220baa64c0db2449531ea619368a98b45640049156a98740f404f945ea98310b41a39337828e4cdaa5fc67f209152f681e80a528bd52ee3cb8386a97304fc0a88024a96f1e5c1c454b5a0660822a59c3d50796291aa58c411062952be83b845ea95b10ec1ea9419192152ae1ea8d74a95340cc10754a7803e03c2a52d3cf2231528e1e58eae945b0f5451654a1827e164aa4fc52128bd242648480732485477635591dca93b05cc0da51f1808a47c2a4dc297082d52663a286eea92f105c1538760a92b2c4c12854938822101c20a9258942f299c0bd8a16a92310442038384a91f03ac0124bdfa23241fc0d14b03948e2f7c0b78b02a91b2d8c0728ad8a917240444554898abe13e42ae548786920092a42c3331d35520e2169063210e0d2c3635359a23e11049ac439585ea0e5410454818cca0812a3fc785071550d63da9434a8fb04fc01247fd8ffa2232a3dc51f0a420abaa3cc4530f6a1ec492c547388c651cc1015259a10e496420b4bd997b203945815477887610dc5814b2f864e0cb4597505d8cfe417488c5475808e45b25bcc43916f151ce02280d2a8e3080c231804522ad51be83b8460a25744ac7464b79886e2de21b3c41706ce0b82a36c34b082d51ae35786ab0f754f769ee838aa8d303d4a33d4611b815196a108dc0a8c7105c84382a70d8d50fe216943ea8c351845c680e515cd518607180e7163d517e88c903d00e203caa2ec3271d35516e8198458a8b3006c0d15457908608c2a2acb850469514e2bc8edca8a315342bc544f80d2489290fc515243e142aa26c165073d512e19e8e9aa8930294157544781ca19cc1075445a38650b406c54438f4610b43318155040a0b1406080c7067e0d2c1a4839f0f7600940b284c70c0e4c3aa20c49d0c2a171aa1fc2e3287b0d9c20b543b8cfe11543f2543982aa0812a1bc75f0d8d50d63d886c69f0f198c7c354338ce2419aa17c0bd020d4a36153928ca16318548585427875a4462a11c235170a09529c7c615271d5046338820ea80f038c0b68208a80b1d7494653fd866a3a6a9fcc88f08bd4fde2268416a7e70f5422e534982ca4d2293fc42f24fd4fc60bd867104194fb63228556a7d310b40aa80cd04094f9612082948ddf127c37753e3893a171a9eec41105d1) (q (ReplayFast.packedGroup 6 0x83c17d8be3183a199c3a884432a3136366c68c8c9e7b082c0b2939319861f4ca58439b887e21cc818839b0412092406d83129b1b10446614c61ab1e20b2070cb6d01c22ff41968ac9084a07743aa8bc32ada10cc0f384550fd20f448e184610f462214443887310564ea40f78629025229ac79e8be318c20d0421b88d71b1a21ec0b28297244a105c8b6877f2bb53cf606c83e1030a3cf4a959224abf31bfc12955f787a21172afac34d198554ae184833ca3eb162c2c483529b9710dc9c14c61a3ea0cf2126c30f1b950386afb8be30eaa2f0c5b68ac92ada0cc463083e914d604a407084711ae64914afa8df481c32db43aa8bc308460d0463083e914d604a41e381ef105a21b41af822f06c61e243c6882910e62174198844701c22e5419c8e9a81c30cc44f889ed053210f433f80d923861d443d182fb05ee0e7c070824d2a5531865b683310eaa2f0c1e38c61172a0ce47444c6196da0cc43aa8bc30682108c0ee8299087a491463080db10f655caafbc3dd2ada1d545e18ac9088e19fc8248a6b02520f4cafb502f84b20ce4223902eabef40f46ba8df72beb01148b655f38af63b62af8c33908f5291e1e983c7148d432637190c8875f098418942fd875e0c4a17cc2fd07f20be2af7c297080157b637082e4a8c356d432291249b93518407a8dc8a7b3235c9ec8458abd7108c32b813303e557a621b845cabcf00fc0ac53f1887e4fc2af2c6ab0f3147d622891f501b2470c184877f244a578e0be8352abc304541a955df905607caaeec82d10da0d7a992c17b0ce20e7c992820cabb700341a9436188b241e41b055d98dba1e62aebc445066e11d2aead0a306c5574e27885faaba3007400780d0a86f1d74a1b551b965e546c06955cf883a0b0aa83c3e72a0d5736004815aab970e1c0258384ab8716243254c3d863230f418a4b2f80260024069478b803e00440674755965e1d543c592452b862d4c65283092a39540692284512a0211e20abc4ab02ae431aae4c3091949570625c8ec4aa030c2406c54b3a96657023aad5c317fa1d545358b290f162db4196841d08760f54a808458ab8f40c4ace8c16ab870f8cae155c5ab56305aa97c4d5252152cea59952eab872cbc2298427067211caae0d4b3179939160b68e44a3eb079c8fa80d8ab7f1b8436e8388ab7b15343a64b5386660cc45a94c9d8ce6039464e5037862a0c5c1549036ab7705cc0b68b24ab731af435a87baab6f181c2c395b5893a431a48ac6e30e9121e643c8914ab5f1f4cad755b38cf61f929eac0f127a956c60349138ab5f0c341db55ad8b0e181c330849d0b8156ae07287eb2b3956a635a8748ab4f06540c78024aa0f0d1ca83559d887e511aa89c045008e0e22816c0452a252cbe3c5902d165e5674ad2c33d2a39568e3309102ab431154a61559f801203caacec3e320594a8e33f945e9b9702949514b2f87c62cba6c4cd271b9603ec6c454c982ca5322acdd44f01314ebe332842f275d566641593a8a5c31eac97055978b1e192aacac42f2b270544a8952ed883a117a17ad03110ba082417a816504920ed2816d2ed0fd21e2c816842f03ca112484389f316da564c33f954528fa1d3460780bd0e7a530c6c05593972a1e2c1958b2916da0a64071957b182d564641c958f904a06d2a3ed27f085e0794332926911b21d3ca3e936cab031e1408e9064a5db1e2c9768b2f2b021d5419e8a6b07aa3cf2ac6c3830dd60e1aac0d2ed17f94fde1a393f6965f2cbcac08b80ab170a64abd52eda05a10bc9765589a06230caac3c839104a06caa3dd47b082d56161cb8102ab0700fc0ad5581864e0c8c5a954cba9960b0aabfc6e7214154460a59510a68b09341259344aae301c40ce48f3849a23caa6dc70921bd528e024916ca2b319bc85788c90ade18c42ec502d8f1640b48ac8ab10eaa2cbc50083d5294552ae83b8ca0a2b340b4a6d95710172456422a867f14d62ff4a6194aaa2b340b4a6d878b2afe55c405c915914d60f545fe51599aea36b48ac800922d955fe06d924528c1536e3aa8bfc87730d1c1dc502da05a2b22a03c447207940b65ca832b280e55c405c94db2ae642bc60b875b205a323aabec6610aad536e22394daaaef19f40cc821ca80f55dc2138b95089211cc18f8b292ae22b2414c844101c602e4ab9903110ba501c10482f502ca0924aa5557b8eb64d62abcc7ab0b0205ec2ec5577884e1e2cabb844708e60c7c5ca9571053219fc824903d01b655b45f19573087a217417d875b182d55deab88b290f162e5414c832b01c61104564956d084a55cc818839528222f8c60e9575868e4b3aab9c811020d55c63c58b6c8fe31fc4044556f888e40a2ab6cb6d01722b22ab5c165036955a633f906ea8131c0ca04556781ce041aab2c33308c1558e83b845caac3160423ec67108f9557e151833505c5556e32b955a993b10fc64e555d8cae107caadc12b03e501b6034806d062555662bc8e8ca68f06249a352f3a5e611d2aabc12b20c955562238476aaa702ec0f855518cf61fa49c2554f81ca0422aa6c4d71a69552e1a383b4aa93021c0db544f80d6513aaa3c67f2a8b4464038903caa8710b40a880c703f955063cb8384aa7f01ac0ce553d807a02629f4c66327d154ee30481d2aa731c743b755379dc23b8c3b18edeaa6b0db420b5153a396454aa99c42d0486) (ReplayFast.packedGroup 6 0x4a456154ff8cfa46aaa58d587041932ae22b8caaa93f106c1b1429b853602c416141ff819207faa4dc13106c551a6320949ea8bb04c48325427907221d4a13525188564942a13c341078a548aa01c50723cd4f661f4847aa7ab20dc4358362a687002c00d815ea603110c1ee8476a5bf1d3477b8c0f981e1cf45b64dc9879e51bc8df4cab94a60f5451d426584ca0b82070cdc901c1043611d962e81c3043407083351955457e00e801727a9428e3a8962888031854808410d821a1fa4a348dc908012e06199832b170140be1e8846088031004655c10d290a2ff25bcc23d05c910063aa840117851a9e480953888031a9c20c8403021a1d54655867f2232059418f87e10f4610048248b7917c63cee1e193d89d2b12e47dd46338cc2157c319855c9b9304343f446a7821a1fa465586a728ba2e52656c2e10e4e500a655c10d17f9326e2118c9a994f3a4c74a87631d21326eaea95ea992b15e46d94c5b803a005c07747598eb21c643b74c398f561f22616c0bb2961291e00d801501e523de42988f6948301fc0e846a78d4e04343f494688d4f2b243aa8bc30d4e0c7c086875508462e545fe8be3087a117c442888710ba21cc41595eb0a7a306c60787e90cc210f433f845503ce03648e187510f46235c0b2922501b60bec14b841723ea4f5ca1646a78eaa1a9c5e149ed8ea254e2353c10d0fd2108c33f8455063e04343aa80d923861c2c200818507c2489406d8b9517fa0f444878887111620ac40b95eb0a7a306c60786612c66472ca16872b1f0a157c319c49d0af5100652994271d5d0436070810d08022b243aa8bc310da11243538429066e108c4f683e914822f8c6078b290c6614f2520d1c7112229041e38be294830a8c3aa8a41023a04cc60d8661148e331c57784170ef647d4a2085c9180e1c8c2a2871d1ef5291e1518a470c8e00a464d8769195632b42bd85052b69291e33084170ef647d4a2085c90f121c8c2a385530fb2457a520cbe3165210fc1a0842305462904170822d06be53fc4344a4197c62ca421f8423015a07bca7f882893db291c5f1834108460a8c5358b29025205b41cd882910d25864980835e90db112419b960a8803038408684490852079c19b867f211e20f4564875517860a8c20b833f0eaa108c52384012c3620bc41688b110da29ac60b8c0f0252146432c80bb06be587429949198e66557a200c9192c3202b42004919948e108c20b833f105a21b4535812906be0d8c200822d2c6a1f4241ec33708520f74b1495ff0fa640ba353c4290d4d04360709343021a2b22418c6ad0f311e26330864b0a7e1722086c429067611243aa810d17862e545948be301c611041a083c7264e307433d8789015a02ec6638c0f01ea305c88f883d10620fa41958dc890632f0c5f18341084607742008c392bdd1f463c78c1a8f131d545e18be3078e2e5459480e306824c9c60e84230f1257ac29e961903de306c60783e9023a18242c389192b6a301c84a832b0e3a3cea3c4cbe3165218ceae38828821b04341958b94859b10f496f410d8eaa2f0c166890908520cec8478423148e586c414882d10da27b44f88b9514d62f8c094843d06820d7c1b1822d0f121e34319810d052e0b82319c1e708921d5462d949b1be90b363aa8bc3121210a419d908f0cfe079c22487550846291c16689ed13e22e545358be3025210f41a08401052e20c41b187890f1a043441491bf0c4e188c60b80e70eb6219a086c43d03ba21ec31987d1185a325405780b5268a05a4086483188460774434886f10f620c431491be88032f8c1a08a6b148e0b9c17084170e8a08b411d84010c9a195c60d877b23ea0e8c52085c88ef71dec3cc48f3a14646fa200c423025257748df42cd948e108c29389090cfe079c0ee844908520ac43aa80ad2c3220b4418886d13da27c45ca8a6b17c604a421e834106be0d8c11686d70f1e1e2460d9635052e0b3420087d1192a329c4798740ac6b198420b82e30a8247d43255343889203842149342ac6702b408356318f6e46b2b17c0cb05c155de3c0858f06a52f365e6957717512f361e883c717992ede0728bb6ac5b0d3c1db53fda7fa2ca2b15c507052558a619a825908964272b12d6251ec1589e2bd8edcac4b365c0808d4aac470d4420b562180360034068561f80360342b0ec733045a557ab0dc4230a7a303ab0cc42303de04a45355617878a0d7ab0ac32b020d4d062219340ac270c9ca57c41f295d0d861a083c306c12b0e0988ac2ac230894113828cabab04ccaea560f8476032c172560d807a0342847c447211d526e0ee80ad008a07bc0ac88290222526c43d560b88524d02b04d6051d3544d6240913497e305bc0da481990321182529c3d107a6294a587cbf1161d581e0728c32ac0b03641849244ac070ce42229340ac0319649a85519889e5462affc4432bfb0f7423a55fb8f121e3435455f18266576e3c78362ab8b1d6c2b75427a84e0faaabbc3cb173d55ce1e88458aadb1134abb54b186560e56a6e810681c32db40708b292ada0cc41ca8bfd087650cc60b508d84b242321cacb6d06620384594956d296255b45648b6d16520e545ca8339088a0f74ab9935508e556be12c8c8d062e563e20895aeaae70f74af854b1ab8a2f8a89ac067226a4a621cac331084a0a6407184412ae640c442e83952822))) (q (ReplayFast.packedGroup 6 0x1242595651883e07d27d3d6511f4e13647e0565584520b8ab29c4d71a6d594626d84dd1f29593ea899156ac9b1ccc01452758b1e49d253ed64d15020c9c53e564d865a0c8c546564b831a552ab24c6dd0dc20e12b23c6df096559163278bf6ac8740cc976500ba0163a32b20c42f29ce0e1c1c28225297158fe332855688030f9c0a78400ac7b10dc88e548d844a5232b1dc0bb14d958e633687ff041558d6196832712e55626ac488dcac5b0d1cafec44f076949d61a49274abdf10ec22f558d9d1a03fc68255518f2a0e12aa0ced31db21f0c75055258ca6194455e513b8f2644ea2d8c00b001203ba2d3c5b10b4d5416a1d845523fe4462a31c42d28c5537e2c687af0bf952ee329864f158952a65e793f117f55236113828aa90f3ecc7eb84db1a7d51de22787e4a8b3397c15f8ea6a87b1b942565427889e1ec4b16540d81fe03f466653fd883e107454453ad9b6635ec07d8d04a6ef19b43ff820c94eb02f405c8a74a5bf10eca54437386e650f2925c34724954aeea3590aca18b17b488c50b18dd21e5a83bc16f1c85402e6bd81011a09402681895049f631adc2c9411b869204ec08d4f9180e201ccaa54f8f81c626227c6c65116353cd63288bec9e2b10bc0f28f07a10e521c20b4e1d8d6e1aac3cb4deb844a08ac6f54ded847250326f5c6c50d6655026f3c44127d537661e58ace9baf19443278c0a9b8f19b421d93ac9b8b0e1c3bb8da5ab1a52ea6b0d4df08c1338e33485d49963004ca2c4caf8d861ae43dd4c9b802a00240b04bd98ce205ec1084bb7a30a41dc9764b53836a2084411887310560e7c1f7955a961f1e3c64d426182de564464840e1831209841dd405d80ba03841998bfc81c3017418f80e0960705b46d24af7885657f202ec05d1d35285e50b8b0281c30384529c42b21890a7621f942680bb1d5402e422388924d7a02ec05d25760bb422983350fbe0c14184822304ee0a141418a531d0e344473892df1de203ec293871d053a3112529d5251bda371c6e28de719c613543de86cf188a37ac4268de50f3622542da8595239a3762111c05d2576114c3f0867b0fbe0c145a9833506720bb41118b0f15ee0f447c88a532c5a2f8c3d58c1c94a7294c5db80e08447114c3ef875f06120c1419c8dd71bda2f343e083b71bce0d3c78a405d8eaa017495d8b5327fa088a14ec84d1b0e3b7444a854725223b02111c3350672038411183eb053a3c043e8814925be5104b1348ed8ebe1eea14ed5ef2c69088e5a9833908a603840f283a71b82508417f9385082e199c20c8bfd206a2ca202ed2bb06720cd40708a5300ba49a496f405d96a64aec19c833505da1e8c8058b0f291a462457b83d11c3a2f64a3b845b110a222443987f911ae017411187170f95088e1a083d10f46462422d888510e60e741248caf196221ec14e82231ac23e343b986f704a61c6c42689f111d938765a9900b06722c3c57b83d114a60cd417680e10f6209645dbcd6104f657647c78f070fa20d740a48e1c95ef2edc57b4d6194a606a40709627012e0a44027963721623cd46b090091f621bdcb1c500b86722d4c8058bcd1bae5084aa8937717c5464e8c59034a0172d4c19a833914a603843da87b104b23c54b1380970522013cb1b963b201642c685887d09e2b2d4c19a833914a6038413d82872bb23c5480587d102924b7ca2095250af650847f94f1594a60bb40708751270a18fc31b8f150fa205248c982d70b913c5652981a91e6a358478a86fd005a247426a857b1fe9402e6f59421201558ee52981a905da03843a893850c7e18dcb1d87d102921722b1dcf351ac240247d886fd2c7300bc38e891cac6f1bac3cc4a538eaa294a9bbcbc3183a4ddc59456358eee58ce3cc86ab21f91f463e88bc2abdf1e6c8b492c18cc64b02aeac08b0316073a623c02f188d519e3318202a5774aec5a99466ab770f741f18352983f316c60f86c6aa8701c40cf55258af6378a95dcb5301e949464308416a2a75864ab84a17ab76285a5c0c01b069a4aea5a9c4550cfe446492280e122a6494406c91c303ca54945c08b530eba0c3c2189023210e105c43081152a86318caf786b10e8d54968a98e9aa9b308eca925153ac66036422a867f238603840f291532baa491488c84312c6e421c4f990172bde52ce063814503f9454eb1991c301b21c2c22a867f01c258d42188335248a5514a6c94b322a60fac75754d98cfe115488c924503ca10c484391c30f620eb41d88417058a0294101866314a654cc1d294d92b4d294e5298eaeac6f10c40f28115021e0b140fe508989aa4222b1ad6332ba932ae1d683ea90c30ec44304a5394a632ac5d44f3b886e3ceab19c0e1085655541f191c30856555422a867f22320eb492280d903ca218420b833b0499454e11c9152ac5f35cc67e80fb1b55567e005959eac3b070488c561b8016002407856198036005407742d1a0de0b4260fcc1f003e03bab05c01d01e157d6288857aabdf523ca1655dd851a0a2c04b8722abab581419e52b78cf64e12430c1150581217e1f3823f01220a2a160c77f06a507de1a0842303ba0a6421e82fb256e217c43086291056215443a81f705820d5c1cf5325887e4c920ffc665028a07faae3c17f2be94d7e1f1935eab0f062c03481d6a94b19f4a525481886252021cdc16d0735548e0b291629587) (q (ReplayFast.packedGroup 6 0x1c040338a5aae9310ec20f907aae130ccc08456f5ae1240524d6d66d20664f9a4acd6f5135a05bc4ac574782de3902ba2c653083e45faba1c5791fc15d064a695eb1351250e329864f12855cfe26d8d2ea0ef41dc4eb973d81ca36d2b9dc8b111c55ce688d845cae6f4f144c25713a0925c4aab4c1e72ad15cd63a8856eae67194c488573188aa19fc00f945eae5f19444e94caf8cf632ba4b3c66b0cda259ab52c9dd126626d44d489e512e219ac09896a4ae5b0794332906eae5719842e4572987ae11dab93c1732d5d5c9609481b4ae47112420b498d841e511c071898cae43195cb8fc78f20c95c76af5971ba636167a9acc0e926b15c662bc8ed4ae2f047491a525f87ae497ab8ac76128755c4e35c86c30f765c4622a93beae0319fc325532586820f1c3d59324addb5bb4b8086610d7e1ac43a38ef713a6121cb88852b1d815c46008801f01a2361ab87c34707ae110c1da570d93a626148c2970b91761a2ab80c4872e023b02b84c9e5025624cab83c0db04155c06011801102b627942cc8e08addb322483756eb8716072c1c256e5a61242bc41456b59dca59e675183591ccd529e0b281ab043a036c082526381e64912321c6430d4144f639e8d808a6b03c429a492d8032004489e8cbc9247248c35c86b10912121c49686a50fce1c8c2868289012e3a844e089cb87aa24ca496c92d1395429622496b49397248c2bb85090022270c00f80d100324294b758d871396274a852d025185630824e5c0bb1299270e0f296ec92bf0cdc852492d8d72248c35885730e45248e65b89c912461224243850b138224b4b6e81e712e2257c4ee492d8666006400f8699125a491406c92631d35257e00c801f040e03940788c372db9248e49180110fce1a944af89c322e219e42239679228a1a8423b97010852274c4a6898501761cf46cc49c38fce24b600c801f01e225c449689dc92d31f9c9b54963939603944b1495f8fce1a9432e85730d42257c33c94a692bf32dc8b8895f196e270c496c0e51b81248e011801907d20f74491819d03ce5b94b6e492380321b0c00f96a72e0e03c48db8923125a26b44b489d72dea03946cf4923936a1eac725817302f6248ab83c489091a5c1633a85faae0719ec2fd52b1888e4ac2b80c6bf0d6215243a356f987ca400a209c4450825529e00c94a6adef19e4b74c65f0d4132de24396f9196e5ba4b7b4cb7add232dab7fc2bb00a93eae15d96ba996f121c2448cb72df213547d58edeadfb18dc2314fab89ae121c2bd96eb1f555bee37e927cadf3122438e96e91f8156be22795aeadef3e6426b8fd6adeb05b40b98968ade719ec325514980764522b78ceb51d8a136468356ef8cba0342b76c65f2db95bae245848d0d261a6432556e989aa1ae43588722aa9b1374aa656e787b6592ab6dd6db18da5b8476e56e59da21a6477456e388a2446296ec0bb25b95b8634b869120dd5b7e41683790b3911e62138478adbb19dc83756db8d363224347869520dd5b66322957cadaf166424d53fb8d564feab6ac39305e20942b69c0572da548ee589889b24760952b69c02d035e0222b68c6790d415b3e7478d0701fe36d2b66c42b1f0d5b2e2e193230b895ae636996b8ad93196c34f56c78cee15eab62c8010d4130fe1c785cd187d00ae02d802b0362022289ac22122695b0e110877507321aa442982568d9b1b3426e91cca107420c42242cf808e0b3c8ab56c18c1a46a2b5fc5eb25915af63768573254d5aee38081e1170a0152b5cc2bb22815ade0098524ad6b056c9b78160ad6710ac0fe56b18e061c3c147522b8cc248ac2e442fd88220bf2b57c12b18c2556ab56c4390652117c1f882faab1703a4ac556ab81ca371ab54c3cb2bd15a9e33c844722315a960b69121078a5642a4bc02f0da212628a4c6d92291418e2169063292d5a8e0348098908b1c0442246fb8df61fb2b50c3591f415a7e15f8d0aad3b1974350569b8cc2157ab4cc42b28cd5a5e322863b0b815a56213966708e95a4e33085c0a293452424d56919cca3fd41ac8f84ab9b0054ae652f388524bca853d0a709355a3e9078684a94b111ca52568d82da5a2e21f9376a077196c302903aa7bb10b411c93dca4034f6c9008746ad130cbc976568788a219fc922911902fa523ab42c76d1202238ab41d11b0d155a061e1845aacff1c1c26555f7883657dab3ec6690d0d55ee074957aacf7108c0f955798ce255e2aa9c6592aa54e3e331938e8e9f07943a75671883e59c25ecc43f17b1571e1f095c6aa230f9ca88567988565552a02c2ab2809438632d90e0986300dc61853d188464f42b3bc41500521ccc20482e6aceb00b4732417780ce05da91fc071247d16ce03885b2acdf107cb37562383d2588a628c6dd18a159ce00d815aace310945aa566faac607d293ac13b24e9595e36f96569bcf038c6f3566d88763242b35c07722c1534607194d0ac5f362407f80fd199d50360098009019d358e33693b899ab58bca068cd50202358ab29c5c50b861e5402484b0ab1b56346d942ad855a1cc27d3cfa71a62594c6a656698c8a18ec2e256678816100c1c256658d16446c23056638036003406956618a5635eab2fc11302b559561129654a007109c801565d814a105aa1cc42f2871596e2c581a6a2770d2c89d565989ba3e629fbc1e727ed42662129098acaf) (ReplayFast.packedGroup 6 0x27963cd91690b8527765d9873d1681275e36d8748899b00b462284cd05da442a4e9c03f00d606ec04c49cba6f62ec24e4c41f0ca6358c0fa49ad879e26b24e1c5870c0a17020f8c12b03e12706199911c936b004417382e3013e433a1d7c01108960a8c1a3906b299e07acb3b902d004a3e441d7498d889256ca4b8c411080e0e0a4a1c011186a32f2491c00d23351afe0089427286d0abe7ec8d950a563e62008c6bf12e2004421d892313e619b434588dd2062083c06d89b512860abc4c6845321ad26d649189f30d1623a4447848d0021265e08e90149327174c7624959883e5aa235fc6bf12b227cc491d6db1245004600889c0930b0ccc3b84959802227044ac868a92fb10ec988495991d2223c4e5956492ab0f544a6c3332cc924ce20d83cf08b91f7e33b87dc8a6b113c3f1401f8cf64c3a00cc67b0bf1004629a80110852006400f924501e6255471f453580220abc00c801f0a6a265c4f9899312e22774361c4412621008e22180228d730f5c88846b1888a0cdc84e46679d0a3bec1798dbe891710a484f4487823a07ca008c011132e27cc4a68985277a2772123c4252ab5008e1eb928a802300442458997048e1994b9680230032007cab4867b126603c430d819f20ee25c2123c9970af2121a008c42b00224c043ef401180221ac493f82470856198c231811d000a079483786670916265c4f982af0046006436187992ad219ec3ea9139033e1a2c46e88e12062209449986b9211a27aa35cc6b912b2598472483591c6d259eacc88de928703944be478b9af2398c15f8ec88d7f0abca1d867f2e25122e243899709161afcb9885792e5a19ec4cb89f30d16237481889ea8d7f122c4cb89f32e6225c4336894d0ca64ee4b9b448b890e0fa422283392e7a1e2c4cb89f30d7e1ac4245874912ce15e43198943136a237a4a1c99713e6250c34449b590565cdc4a647df855e11243f18caf08921f7a4b3c99713e619ac3348967247a275a3a5c1cd038217fa243c74b090e5cb4ba644878e961afc358848b090e18dc3a4855680071114001474b8d7e1ac43a589d2932f0abc88248cd919a41824aac44703ce008c36182a318c51ae64aa9121132d1866213925e8aab5c2c9e844898f564bda157c555196e004400f82af1386033c4e442af89120abc2aa89f30d1623a444789c112e22614246c43b2d1112262468489055e155433f86b913e626d4b9686191ded26d634588e9111e237c41595690cfe5c343308985129a270420e96f52d5241244da46b9aad2155465b8011003e270cb7789c8891b12241578555196e1f6424686970fd112368378c7b0c32079424644898aaa1afc3588748855f12241578555196e1e2c4e486b913e5272635f86b10e9219dc4e4865d0d2a274e30c8ed493931afc35887490916121c837855f0c3231ea35cc9e50d16237c41589851972253230cc9850e7a274a244c2af0aaa32dc35f86b90d62122400c8011090e1d243c586192e1a27cc32d86130c222724b6e80990e46308c63b46198916121cb4d448d8022122c243801f019e157a157c5550d7e1ac4245848714a60abc3a4963e855f270c21584490aaa32dc2448011091a007c15792230c42186433d80d303fa06fc0e586030fa611da911c9c303ca198c624906f0cf6187a186c3e92e790abe21581e50892155435f801f261a105c15796e1213e007c35f8555055e0c3c9228301061a270c4f9842b196e12240118019091a186c33d96a50fa6180c0ce83dd24455a96224912308ea0f8cb5256e1938627cc00f86bf0aaa0794224842b261a105c157830f248a259c1808cb70022034c3318c490c0e41bc10287d9023a2bdc23a83c12e5e1a144708825126659864ac81b4a61b4c3435f86b906721d82986c44900461b0cadd973c94a7270c529972d0af1294e35f86b90ec20ce45295277887e4c42529c7d914a515562aa92770862112435f86b90ec20794151841700461b0cadd8e3ea4ef1554986927693d727ac4b8530d93864ae68118578a4ef15544e18d978fd23b72631d5bb082d26a601492b918b1258e21c845e925b0cec9954555929a1afc35c87610d620044243801f0aaa03444d48747125a15e43f48fa51b2e3fbc29589d2925b24b42aa86bf0d621d1c35c8761003e00440688453196e006436186772dc25b7434a865b12c649dc805912b0f3e03c488c81c32dda3fd24b1c3092c0a121cb3089631b6524b62aa86bf0d721d8419a892c93530a8c35f86b108520cdc3a382e68aab1afc35c87610546114c65b89a908520cdc97889f30ca6277480c88df10564c3431e8661082e2794ba08c630aaa2b4a986c65313ba406446e90310032007cab480f112e2567464689b4935326a4b6d89f293531a0432989c10fd2277420f83332d561a2c335911d12e2238421b81e72ad2470c3fc89b50cc21e8c83589e5261a26a2b30ceb32cc23b52b42d6850d155d56198876cae1b5c344a65751823a02b40f84413882609c471f49eb93d650444c94c978e7a325aba7c33708255d3635f86b1090e1e2c3a4855aae7b10ac2394cb7996e272435f86b90ec25d34184924513ba5cf44b8574dae9e5d34768975100325b3c812906f0a965d4e6be8e8f0202341aba8c7d91dd15d3eba68ed10a1231cc7478edf0ed23b8477485490fb241baba6c9232e9715e47684a5b9cf6))))) (q (q (q (ReplayFast.packedGroup 6 0xf8449c801712f6112c07882251cda003c00e80cf04520794115841703f2381401b82ed044e3a0c0698dbd0626017c1428283049e3bb4686884d0d9e2254421892f03b61b324bdc2271d06316c6de897b067a3a5a4bdd63505de2622366c0ff1d2e3b6414285471dda1b3475e493fa2361182117c3d907c2003c00e838f01de0f7449c80cf01a626044d283e1125e1e140f283dd044a0e3c3c789bd13c20cb449f897b050a113c84381f9045e46046f88e6903561ef471b83ad1cdd08be2938227045e0d746728df31c02016404386f7138a095424e884d185237e24bdc1e5044a39741ae8df503f2113c843493f83ca08a4112828305123974748835d0f7a37d474c81f922cd24e64c086b30d8a1e646c1892f127e266c49c832d010a35cc1418ccc927f089c6b882251ade003c010835d1ace057c4de832d1ae60a141418d7f199a1bdc02c808704aa35f442685b7188635da49cc2271ae208946b7899b065a35cc14282831afe333436786f700b2508a49ad0f1063913de0f2974081df25ec27b80b901de02b4227897f210e24d449c842b131230ac922895108764e0c4429031288e262a49ac0ef12f613dc05c80bd064630ac922893507ba24fc4b2c0e312c3039c4b24935a48a113c0568227002e008411583b7076a36b43db80fb01c6067c67f89352eb62582615c017003a03ca4bfc1e718b6331c62f8c2b050630824bdc44b09ee1acc1138229044a25ec15c90a1062925ee27b80ef0d821acc112897b01f61d24a2c82832c1525ee07784f72c86112c00b8225003a51644a780f1061241724a7cda7057e36e24a2d2df08c113de07784f707b20f744ba89770836113c4a2897b129e10ec4bf888508b231ee18f915e92ff10ecb9b497b889e19fc9229119075a1f843f28309066659947468e8f0d3625fa4a2c0ef09ee0f744bb844f07b225d420d801d12e658d421c8459110a40c4951897712e610e44bd894e89ef03bc27b8973128a11344a78c5b01c636b24a2c4f712e603bc62f908706563a2419e846f1d5d13de11280ef1cbe089c73a86c10d6608ac1c782ed0896330c1db84f7109a210c11987491d4d13de8e28251049e3a7c37b80f723fe3a9427b8cfe81df03bc4c04925924a0f544bb40ef878203bc4a29643045208ac1128c7b2d3e105a15cc2bd1cd60ae474942bd857e0af472e4c7b98aa0afc63d569f81722524217842b125e26941e789bcac871b043598748ac175a7c67c4945815a089c0078017044a110c226844b18b60cf414596112256142404c493f867a36aa077c3c1044e5d5c077962d0172089c1158c67126a08940b2818d128a19c449f8383029e06ec4a0948d2c8603ec10588392156582c1db975d8f464182b21cc21210e582e221844b067924fe05c8427127e10ec1969643041903bebab80b9044a24ec077960b0376070c73383571bfd582e1e095fd844e08acafe40efaeae02e449d80ef044e0f041158c670d825d7415f960b1a1a2454685560b81f61b04359960b0e9236e2b05c0172c155d7600b8225003a5d72077c225044e0f041158c67002e00741ac835b19f237c407d8da701de330c0df8e66aeaf02b49b493972eae5d7e4d2878f13c15d7667c80fb01e2369abadc22704561994916820303765d6620183b4aeaf02b49b486b30d8a4e5c3cf86c1044a39b415f974d8e923bcaba0c4430856421ab9bd03112f7511c4bd5731880e1cc2b17c09104760a2a6c4d0772489359612c911099b73624b178cdb02023592b97c5790af613ec2af4877910621dab96c10927621a22a1ac6c7286a1c0c285571d80260024068505182f60f1c3d5843f20a15066a0c820ca16f196c24e90b70c2219142e1571b8cb202ecb3743798cb204ac0f88491105e20b445883790a5e18c42ce571388a24072b72d6e50a795c3633796f5897215c2b77c16f26ed5bb62bf85c8adc31144acc448f8a32205c45887fb020a14bc2b5807f091e12dc28851478642451ab6ec6dd21595b6e222833920555b569d88108ad0f10ac32f92cb2d0e118ab66d03d2a8a358ab52c669222d5a6e3d987af0d8d446e88d8686ad0f5a9ca499170acc305241f554b9a0ca52e464856418b021a14907859eac7f19dc3f384490fc156ce2e984e2a8031714a0085c0ab4f19e446a47dd8cf61f72accc679203a004488c5591ab220832ab4d71b03e5558e818911eaac3558caad536b8cbe4daaa75c65702665c72a73c16f2ac152e61bc8838a85700b402c942b04a9529616582db082d024e049808d0049524e04f80450021523e81e8403040551f6196946f2751518e09483cf28de07baa1bc07521dd50d6393870d0d8d4f3e22a907ea6f712840648558a61b039428c8c4aa55f19d491046f98df25b5292fd24b0f7540fe39480a30a490046008903ea4b30044b66522380225a1a8cdc011294944ce0089640a2170044a3150d78022539a783c0111e0d3c560088f14a19f0044a5c50cd8022569a175c01105d5432e0089436a11b0044a3e50778022523a837c011255d40b600892589f230044a494f87802250d26b1c0111f0d32d60088cb4996f00449e74caf8022432a63bc011219916ce00885b298c7004489946c780221b1a012c01100491bee24086fa986b43b435a8524984710e443194ea94a73b1c76587c31d3d27ce02184ae93d7043c0dd803f1885) (ReplayFast.packedGroup 6 0x1e2c216891f12da10ec4f38949083e08a400b802106662164497819f2cda05bc8188c53110a492c22c83c91361216648f896d13ce19c421d8c5f07820f6c66694188f1725244c0885918ce24bc19783d508c2221c415955d13c2279c20f94ad12da19dc36086bb0d66005c11287491ace02b486089d90f16463c25c89c49acf25244c0832f08c2221c415955d13c22224412888b102e216420f81ef023a115433b800f003a033c85b89c5294e55226b2c3d91ac92166197841f139e461405f8bb7105e0fe442c89a10585319e33b8c6719ca33b632e89e70d76005c34f90c113b257044004ce58d761acc30b869b138a1c8c38e8ed298cf19dc35d86b30d8a08ac1128ce50c261e5cb7584030fc21eec63383db037e0e22672c6772d3933360bd89b098bf08ac1128c5e98ff053c1c14c7b8cba452a1bfc00f00421274ada969706fe0562633c227045608941ed954b0806317e1c1814f1bd50af611286bb0d66089caee42b98572360415e8d6f057635ca62ac35d13b9310e3369120923f079c48f4c2b883e55821dfc44d044e08ac0cc83be92af10ec21b8956985302e40f749a38f924c64230499f8a1a0a2428549418d761acc113800f002e089404c892b8e460a3a48fc455210d0bd617a891f12550bd617a8941133d26762f6861e9313117498c87ca92ef0ccc198897692e726744b9832f13112676192832912ed266e33694d092eb11244ba498b934226024bac975131626744c08c29084e10ac61589a3133624ba615c3e9133930a64c08975045208ac20b822518aa0aec62c49a3801e00840e38158933b26044ce8472933708944d2899b1291268639e89ce933b262c4ba842b1339266e094899a933b584439986bb0d66003c00e873d139e1c8c2818509019e156a4c5c975131608944c08e9b057639c24cdcdf5057637c24c5c975045208ac4c58417044a315462c82bb1301262e236948c92eb00a4843842b084e262c007801d2c22033c4ba498b8856109c007802108da44c44d286b30d8a1e64112918292eb1b044eb86c5044a36047538e6b057257644ba83591de5249e114822b08525954b268416923f249c099891e930f1b043598229044a57444bdc74705d12596735835d1de52506094894092c319e400b801d240e446422880f292b710c406949538d821acc81184310e8e595249dc00f0042196c32f8160924b039408346cd8d76005c883435788a6457a17ac12b026224ea117cced1c46136470f41db8ae61a72082c6550a324a5a077c5730d4900de36086b3044e003c00b822b044a0074077803703b61e14117844f076a04141c291330712109c06781bb1ade35d43a48d81124a0aec6b982870f8635fa082c0370d9a113c1158227076e0ed4077822f00fe25d417a93c918ce003c00b809929ba26840b287a303b626743378331020a204440b88c911c641844cf83572c22142474643578f0a0a1c34589a30c22240a17ac22704560ed40b283b712a60bd463d835701ca26721abd585041619c43db89a085eb254c115898706ae0a64220832302060bd440846cd845e076c3c2803701de08941aa8965012e25ec4ad96b5044e003c010822b0c0e057c3668403076e17b41da495b801e007411280ef006e076c4bd80cf045e259404b8017004225840cf844d1316141c0f282251cca0d641ae895b210d262e11280372cf2076a4bfc573244d258601b81db044a089c11583b522c611344b0497b9ade0d646ba4965845e00dc113800f002e08ac00e809918ce03c401b822b044e076c117800f002e0264633898b250e2594225878504520c4c143890292cb089462d897b12a325944bf8950931700dc113822b045e003c00b809918ce076c112916312c3316c4bd896101c625fe072898a92c3089401b81db044e08ac8b18c5b12f625844a8497b9b5a0d646d344f7819e35d2117c225044e00dc14881db01de005c1c7822f1ade35c46ba8ccd0dae0d64016823510822c4c8e291d11af2361488a8d7c845f00dc0ed8785001e005c00e80cf2266269411282270516003c00e80cf12f613dc117497b83ca1aec35986c5045608942258339137a0f4472f902d06ba256e0fc8df69273039c6d941db889e076a366c00f003a033c93380d2845f089c112833d0515076e0ed803701de1acc113800f0d8a08ac112801d071e0edc1da822f019e35bc6b88d750f2e165436685b90b6a359c6bb8d690db2309c42088471626225c8e284991af213548ff46cd81de003c00e81db045e033c6be422f844e00dc11583b70d66003c1148017003a3c548b541db803a003c01b801701de360c067913309ee3aac0ed822f0896316c6de835707a23e3c4ad435792a6038c4c3422f803a003c00b9133044a39b47558c7f045208ac20b81f91c0a0d5c4d241db803a003c00b913309ee08947368eab18fe089c114822b089a319c20b81f91c0a0d5c4cd83d5124d00de07786b3044e003c362801d071e0f641ee83e11272034c11787991d06076c9e4844d006e0a141418eed1a1a1bdc02c8255109a2254772897b203a36f430d85950d9925ee36086b318560c243a48ef90ec63bca01bc2251cda003c00e80cf04520794115841703f2381401b8e97044e3a0c1128e6d0d821aec359801721823b2c8e2884d10865ae4ba641db8d661b141ec8799045e00741c780ef07ba)) (q (ReplayFast.packedGroup 6 0xade76d82b70202361215bc02d02ee4a6c75f86d9056e210444996b922824a4477a82b10a4e1d3215bc70100ce2c4c12981e105da36fc04f80f523b201c48de41779dde192415b8d0f020205dc76d42b79dde19243b38c81190a3b6c47892a91082211c3b48b131136225c77a90e31cfe21149fa866f1d7e0adc43f8c408c933bbc380831f045a092426a84db09ae343c76d8ebf1dce23c40218649255201a44208dbf16260782478ceef063e08b41248d8502ee135426d84d71a1e3afc773803d0a8e1924b8e8b2f255a198c21885b708c505de6c286cf0e02019c6408c8513d6343c0168c3f162623c46228dbf05da027c07980711c9648ec0bb8088987f00b43678841066245024f5c6cf13d6210444987691dea4fd475f803b00aa310411a82b10b2a1e3c8d88efe93d72c4c94190e31b7d17462e88e07184e21044238ee71136225c4228c410b9a16540e1861c8ba31c0403389eb109a227412a8c3f1089041676682891c961b646408c851d5a239c9188391109a420c44a88430b9e174462092912dfe4a040824e8b814614ec745503f83ca19ec2c38551258140b625884b31187150c29b88c2a037003400481a29f231a6c282861e9f1f4f4445d8ca29e77107c88e4e478cf6391a1b0c41b06c13bf6227958e9df319fc9e74ea58cca4dea4d6c41b135907c632b81f09d2304ccb904e8383ce549a740c0392dad0bf620582fc9cd30c94ac54e47831a58c271bc66d2589387e02c91b29c0318149574df98852575a35cc4430d71270e32d89c29be71b748b54df1881a3e422a0c541207d37ae3a1928c9b4f13c490d4d77887a414a110c22126892f7eaa28bde970307a45c04361886e0d826b9ccb12a3535c620d8f3a9adf0f349704d69879a52726b3c66f29a933b633f950498a31b6c6284af788862bda666c67b2d361f8263ec3d12cc9319e0a4948098bf0394ac4868a98af1fa489149e7a9864e5a4f0c58b0b85273e21c86230c4e15bc43388bd07e24fe24e2d7390d0d2626ab188dc924f26044938429063e261eb2a8733005225ce114822b2e45249e49389bd0652263a493c3331302249c4de496182f639322a9c5531dfa08942a9840304522584234897505c2254cb2a89870a9a3b5a4b0c553044e3a0420180170042115422787d71df625844d8839307323aa4723819d037a118c32f87e892c31fa42b2c2bd1379154e3ed896113123bc41128e7108061b0435d86b3045225cc15882e12caa1d1c2a985271d8247ec2b249739d3625d422989729313100c36086b312c23a6c4c487490ed23bda4c4c2250d821acc11482e12caa1d1c2a68edc92c31b0435d83070ec1255e1e18341293d24ee19a82e08fff1ffc4cd437798b608a4115866d01c6543461b8dab1b8210641bb8416924f111419b8926925f315c61b82f318f9216620e950c8fd70c8c07397328f2f108c29e478b837a2582366c6770fc5190e80d94fc8c7b192c2d28a4a8793107ca3143bf8e3a26221bfc60d2a050dde23487e886eb266c07187ea85eb27bc15ec00f00420f2415e83750c0a056c1bb82f50c0a5d7c35986c50f2e38121bbc2bd07920dd4302837f07820ddc4a4437f8d66003c01086c5044a056ca5b437586ea0af41e489490456089449783bf07aa18f41bf8383023a107c113822b08ba22144439031105607cc31189d9123e25b4890911f283226c4a91898e86ff25241e482bd06ea24bc1ea863d044e08ac201842d13020dfc4d887b7076d18f649786b3001e0084362879902b2269481d81292ebe386a1bfc409057a24bc1ea83c9077e0dd433a8949083e1aec00b95e9213230ac44489cf13c2209432e85870c960dfc87689c5261e17e40b287a3131206dc26d8f7486ef24bc1df8c2b13c10dd61ba83c1057a0f244a486b3001e0084362892f077e30ac1bb89e10f32056481d43bf887610dc4b683bf13610dde1ec8675078224bc61589e10b0e17f432d8229002e00840ce81e7123e1154325836906ee59a21bac3c1057a0f244a4841f001e0084497863d023a05641ba87b7123e26c44ab896d02da2564a0c88870c46577a31ec3c1125e18f44f086b30d8a40ec3cc8377125e107c3db891f1362255c4b6816d283219cc4ec463d985610dc3db89b0857b0f244a482bd07ce0f0435986c50f3213dc4f0841f134a57ac587882b07ee413a27bc60d0cea196c4e1903b037a4c3c36696c8857b13dc1e4860d0d661b143cc82bd0cea1aec00780210c7a1c8c14381d902c224ec4e1918d0f4118f630686b30d8a1e6448144f798be100c21682270792592c36086b30e92003c112801d136226041e5945909ed116631e86428793279c4a4841f0792269422c878b10b225ee1e889e70cee25ec4b6843b264a19c4a0c89b102ca0f84afe497b8c2633b4870478b88b20f244d286b30d8a1e644f38949001e0084497815902521e2c42c861127c521664d2975f13c21604a75478b8d761acc4e287230e3a380222cc9490f1625244f383c9134a21644b6845908060f4433b8829105a21cc412897b125e04a4a9081b492f726941e89305136246ec21b8341269121661e8841f0f1620ac44393e68f1753f44e74459939e0f4448f896d08764c944d8844f210e116484c898088b3107c3c5882b110e116418f964d2ca91e2e4e78659083e1b043598229044a07d4056897a8793) (q (ReplayFast.packedGroup 6 0x1e842c98b75003a5d7c2a885271e863c1478c92912182224c91f8f508acb1acc360803712a61d2434d857313163d922a9c6b30d821d2401b86a31ede262c2b9894086af0bd415b803706ae254c4bb4357806e0d5c62d89511b550d5e01b835689ef223c9f942f5806e0bd44de8565006e1fa4a4243778dfe00aa1b6c09703a10d863d5802a85eb25d42148986857b196c30e42b5a24240cc806400f801e00843d0861702bd08ae806816d296908a6216924a803b197c007801d08c6256c5ba4037863e0db44de822b006e252415e82f5083e194c8bf94e512d900de1b689bd0456114c18f86c10d66003c1148017044a00740f28f15210e269420c84310e92260415a8037136210dc1a083c308b6221c3f48376856b0db4115845303ca421c21884190452007400b800f1e2a26f44d283d10d661b143cc865f13021b043a4831f044a00dc23089b1110e10dc1a08377056a25947798ea71c065984baf42b5934a26c41a089bd086e0f4433b831f13420d8415f82b518ba1aec3598017050a0fac1418ce50d3e15cc40090ed2de21c7447c8d7e86c326c44de89a507a21acc3628799044a0d8472f975f07d613dc4bd4377990e39c464592e31ded08ae1b6831f002e0074115926313de263c4de837712d908ae1b6833d131e26f411582bd2042079416285530eb627621b6c6c10d761acc36284490c6a10a419b891f131e307c4b680e306d918d631a89ef063e1b043598017003a1d244c0864912da00dc4d8843f01e208944ec943301ca253a324c1e712e6491421580db2e66252231ac3390d821aec3b091048ba3292c32544cd88a61b321b6cc37210d0b763f48ef6856f10ac0f2897284d3161c30285fc82ef08f4aaf41058c16465a020c24321ad00be1498041051900ae0bb8eef188a3afc01584dd1a1e3b6c26b8ecd1b4e3bec0828e6f04f200ba082c1051d5a00ac26a8c451d7e05dc77784d71d9a0adc26e8d0f00de3b9c8d78e8523ce381c8968841162649f4827410582ee3bbc6228ebf005613746878edb09ae3b346d38efb050600be3b38e9880573b6c0828e9906da343c0bb8eef0c92224c44c8b130fee3c0c01584cd1d5900ae1b68d0f05ba3b3402d8c451d7e00bc31a8089035205dc77786f50c92224c44d93ff0b9a09a428885d10ae6186c01587c31c0e16e477f464982ee3bbc1b68d0f188a3afc0178c3b0a4e17461b682dd188a05dc13485d10a2118d60bb8eef05ba31141b682690a223afc687802f100a225461d85270ba34aac78142dd85ba09a2266c27704d611c473784cd1d09165eb7e9118820b041474281771dde1d9c77d870f0b2e3bd439385d106221d822e8c36d0ba2343a2cbc17711e10b762768ee6820b0414737836d1a1e05dc7778edb0ed23bd408080ff1b0a36fc02382dd0a9a455a1b6c2691db6141c77342b782ee3bbc37b8c2e82ef0adc687817720ba3a1215bc2b71d5a05dc742836d1cde04141428e9886db21fc15bc1771d0a01646228ebf005e320464286491cde0db415b884d10a22254403889f01123b9c0d481b1035e381c725810f09e643cc7668eff108a39fc36a866f2286473428c86550b2e23321b6c6491cde311475f84d90c6a3b3215bc1771d0a01646228ebf005e0db44498899113620240448ee7035206bc15b8e4b09e63b3442285cd247d0db61b68ecd0c9239bc31acedb04f64a242e88e9886db192473781771d0a01646228ebf005e320c4739299238a392c176838f0c6a2284404909901123b9c70381a90096043c8798eff0daa47342ca815f06da0df410982b78c9239bc6df80ff056d084e038821322a518d60bb8e85238a0e3c94c82ed11ce392c4228e7f0b9a18d477a924f0cce50ec8fe46358cde311475f802f1902321436894972286160432a85190c6a42ac2ec464982ee3a1402c8c451d7e19246238e07005e3b9c76d8c451d7e1b642828c3f046a4a3c1aa8eff208e16e43ce4c3f908e225c93592908c931354134cee7187e3b6a0bbcc451d7e09d41378d0f1d3205dc26c86491d9905de0bb8e0704d239bc13a8d0f04e63ab41378e99044e04046c29053100a210c8718edaa0a703fcb699052a1c7311475f82691cde09bc74c82751a1e04046c2802f2d72015477a82b12b7905de6228ebf04ea343c1398ead04de3a641348e6f184e211c40380ff1b7e05dc84cc4d90055417614382811d32041473750539c96524c6df504fad7e392a622cee71db613e461fd27b1e0530be8d78e84842703cc109965c93d7139c1c648f18ed23bba43fc27f1d590ade13d8e9882ef0adc7664105820a3b340bb8d0f00de3b6c6d38efb21f61d9c7774177820a3b340bb8eef0c933b6c94485d181fe36fa15bd2891db505de0828ecd0ed205dc3b38ef505da505477d4177988a2c4c61f410580ce05dc08282b71a1e136476d8ebf1dce4a6c6c293ef1df646cc3b2884d1dea210c61792951dfd0ade08284d502ee1c0403382b71d7e00ec36c8edb1dce0a2475685d1109a210c94096b900aa4a3c6c28ef505623bfc2a693fb208d174612981e124fa0bb46df8e4b00d2484c94342b79db605dc36f810509aa019c9fa929b1dea36141198841162646cc3bc8efa820b05dc3808067056e343c76d81051d7e4fd494d8ef51b0a08cc4208b130656094a082c177056e343c76d8509096e04142e882891d59) (ReplayFast.packedGroup 6 0x18342b6847f090a24a42ce85a10c4625bc4e389310f1e138445789a711460c7c8189285224226ca494c8bf215e0b5c40389db12de19cc4ea42d78a5a26e4296892912ba25cc2b689b708aa32148de85ed23861c7416b49298a5a25cc30689290ada26dc33a86730902120c51a88a3206242bc890856913561d44a8c497392e614b44df49738fce3ba2275c47f090213aa454c78f0b4114b6454852d13a122a64b9902313060cbc4d288a9111e2644650893093232694454888f12e6408c4c1832f083a4e040ff89a707a2243c22d899108761b1c4b749a5946a31024b9cc8102ca12142408c7b190626944b9860d12de27a421d867118b6083263dcc410e3a19dc2b68c7b08aa32146454c8398821c7433b856d08aa32146414c8b88fe12047e08f950dbe321ea04872285af19dc23f84810d363e4c16b8fb4990b49149598cec990711fc2408ec51d623b1c16bd40905ad32068de8c7a934b184c30289a498f725bc4fec43b13f931e633b8c778cba5b1434f4a3588fe120451a42698cea09a262ec357004a12ac2e14c5b82c6175a625c4cb21de1aac00484b093fb25bc4fe89da988f17ec388838c914310c481080c108c6031c45049fd81ca27f2622c78f1dc92ebe3d185d489c311fc240808709c1269649889e9134a25ba47ec1e508c6080c95285a8915f021c23f84810216138445288148a5b310423f84810e3a14b449883d509be22a444795648a5b310447e8baf0e3a10ec9c089a707a214b44f190d513061cf4197938329161dc2296c71d08fe120432a852d09be22944574c418ada271a4d2c671134a058cb364a358e3a137a47ec96f146a11fc4a588fd0a5a19544f18c4113061cf405e8530988319e4218845510a123f651a894b12de15b44e3889f13061cf419788ad11fa53ba44fc65f086240840608463018e115444f452d88fe120c296852f0e7a02b4810898289d7319463484eb18f12ebe51a894a95330ccca5749739296278c5d789308adb2a642b989d10ada0ccc4b98679153215cc23f8a351296115432f9119207a30fc4c19471017a1cf42178531134e22cc1e8888f10b6573c1fc841d08b530fe32f8431204223c4231497392e625ba54cc973153230fc4b79227129530fe4b9896f0ada2a6451a8c7b13a1307e0cc87b729fd2a6630886171532307c4984c2f8f1e53aa60fc56d13c62ebe23f84850cae04acb6f955c9533185c308856d12e62a644b74ab587de35ba54cc94b0cbe46f44f1893102ca0f541998461111220940da811d02624db44d345db868e0f6c967456d8ada26fc2ed91f90cbe252a52cd31b2ab5176eb1f87a30fce19dc4b9847f090a12044b796a723f21e8435281650c9a278c305861713d224c42ed812b119623042ce49378c221a822b6c9bf13b615cc4e891050ea225cc23f8481090624dc32c80bb0a5e22ac857856d01b645c44b749378fce25cc52c893726d611fc24084f909da3e5a52cc807129528d623f848329fa196496e49fd8902120c33990e9041d26c6447848c92e727f44b986a5146a27a44fe89b1090215cc4e889db261a05b489189b2946b26c4240848302de276c0728c4a93fb1f9c4df89b107aa276c33980e513df0ccc4a241db8cba076a4dac65d21b126c649889db0cee26c433981df090a120424180e50ad622dc45e881d107e0ff4a2349b18ce625cc4da89b113c527663db85fe93ab1204241935d0ad126c632d867712e6463c35089d10fce26fc199843b136252bc4a549bd8fce1a824dac64d0caa43644e849b1a70243548c4906713b525ce30b89310c1618444d889e90ce22694468883f2cda25cc4f1864d0caa26fc4e8857323f125ce33889a511a220fc0ef897307fa32424d8c60b136219cc33889d49363232c4f489a5890a12040b785d6934319f498745a3884e2f922d0c5a10c4a168a4c7c3992855262e3e9831c930f039c21c866b139e447480c83f1269a23724c0c64904390b26164838292f703949da820a92ef14dc8b7910e92eb22ec3cb49738906121440e496d88964e324b2c3cb079a0f1c519495bacce552a4a9c0452c3e056a4a8c3351919253e33c86bb223125262a2943c804300ec010494188960ce41ee938c925700940ac815f0182519a493c40b2115247e48f892713fa04cc52c4927825204c455a491f953228d40958bae91f300f40349145056e54f2177c2ef00be093a394c6e30e5200da007c00f199923c600794928127003c04948ef801e5a6a466c00f2869228600796e0913f003cacc487f801e3622428c00f2d99201e0079686875f003c1d7478b801e26d235fc00f0d7d004600780108d9b003c92c46c7801e488a362c00f23350b4600782d08d83003c86746bb801e4332175c00f05d51ace00790ca8ccf003c8464649801e41da31ac00f1f0d16ce0078d628acb003ca094553801e32da1abc00f195d0bd60078c76856f003c65a4227801e16ca112c00f11dd00de00786c6804b003c012402198821b64938401d80c6472200bc6372231003e17a800f002e0adc34080372a39003e00782f5002f0adc49382b112ed003e4f782f506ae19e432f80370d761acc1138225001e57743c58463003a100ca79961d12fe24aa007c6b30d8a0bd41ab865f0cf200dc4a98553123e10bc3cc91bd248a079435d8227002e0084112894109aa15949138105001e)))) (q (q (ReplayFast.packedGroup 6 0x344214930720360ea423b4f05885a299a781c1a31ae6043c5ba48a1a95653f22d6c65f114116a622a867903ce49148de945f2986029c3a79313245a463c2d485ad13a63214b788c769dff001c4204efb810e04224fec9fd09650b5e16b96c28fe30b5c3f84ef785ae57ea110c2d704411fd616b87f4800f0b5c003488185ae2202354c2d70d511fb616b87ec8fe70b5c3f947ef85ae1fba777c43118b53b9e90e819e9db70f74aff8405198513862b984e09d9b1c743e54ebf8ce65b92756c67301ca5b921bcc0bb06f13a6619a87332c1d3a16043871d2a5939fe27d85c09cdf54a40854e4b987a381e3a893089c070cec620450b8a161c4490f4dbf8db6321a6c4d2ad21222dd26c2cec11ac71a6c75a4c7b9db2169c3cd466798f6199c4be498786661d6c4c34d0f864e10e414c93b7270533b60d8901499cb533c83581a2999b18d4a1d4c7b8cce29a44aa8bfa8ccf199c60e4c138f363b92592c49d0c3e59a2496c3e31259299ea36925e8ccf299c534867f0cce5b6c5e08555158e22a45924bf9866e0f8c801466794ce29a433f844717260cac34588df11c620ac40b92452a8a036c083866717822c949e888a9158d199e223902b06762dac9e280bd158e199c6064bbf86764bca592cbc10f36306430d8c4494cf31ec6668a6717f22c943aa8bbf087624cc4429031288e304a666cc7b164e2fec21d9311182932de21d832d25da322e44290311393511c60a40fd93925d1407e8dc698f7307463d8b27196e29a419c8c8a996f32d419b866d158e29a4329968d20fa2f849428bc0996b2b1c5b58653191e039460a4cafa1523032646cac717262dac3f58c14990309646404c8b8cda111434588dd206244845f08af7190709641ee8c81ab5e036c79e4c7b964e2e4c63ad3b5133515b697292cd0cbe079433b91052c7e1f9c8fc936b1d1615b49b2864a98e3008cb3586b898d3025c9f04c6588a25c4c88c817d0c91316e32f92cb08c6011462d4151885e4b2c32f936d02a2316ca388d73240d316e226894f013e4072620c44307ba5cf251ac6730eb603a488f90e726110a7614e912093fb00342c949f18c363ba24f4c42924960f5c31a82452921278e1ea966493b70ca421c911c93ab1e149ee49d1865211824e3c0f51b81271638e900e93731624aec48cf8e1647ba275c4a1278d121638889c4890323bc240448381b6434a16bc8cf13720b5c467865303ba121424184eb24b9271686084d3137f01d491249b7883e05ec33894189367113c3d887e493570d041e38b0e88ff50ec2c3867f244a11fc2fe49a78872584a4d2c12907a641b24c1c0a3004925f63f4805c92df111c33e89ab2561257604895c70116009210ec67d0aa608724abd07912ad252e20d96a89263030c06480249243080420193be917f48944d08075014e1924079487d813e0744a7a803d0049117685488f124690fce331858713490b5e16b89f110fa252c22e83f2890319ec2c384550aa650ec10e94ff08ff180c30392b288bb193c32889d113c6276c22e8457117e257222ec9db137e11fc22e971112fa25ba22ec9bf05ae24c422e8c571365117621b9683126611744d3841d27d2260a1f9c87d07e6252a23fc3c107960f441ea89b3134e55d449843f3936e26fc23f8481138a25bc336892107e631d46328c6907960f441ea84e91366269c49891af089e5b9a4e2c9b7137e5c4449883d513720fca4dbc45708fe1204275892112de2574b8891bd138a17ac4db8eb0938b12142418c7124ba26e633589da936f0b5c24086210bd613e476144eb88fe120463a8c6518d213a4275871d138d26ae4789118934b181c2e2487d90fa27a245fc0e5117e1fec471868a877311543db83b893231fa43f04973a98642a2490c4850906077c336925c917f1204241866b0ad521f64a5887d117e0b5c23f848513a227c43348651124204740a489e32d1e1672490c2d713e21944334847f0906248434288df115a14bc05e8983086207f2490c2d713e21944334847f090602b44b948bf90fa248410388bf189227f44df4921917e25bc0ff8921272d22fe4678669132225bc4f192690c9e408c4d38983084226944d988bf137e0cb4b1e48bf83fe193c332847f090a12042419235000a047406189db0b3a0bac45f9233215e036c2b549a58c9e120424193c313b6036c8684991919e278c32781df0cd226441fe868511ba40c4a2389da9323193c33484850906497210ac4510c920852490c0c305d646f243ec92112610fee1e8894c87e71214241868707f623741fa83f310f92486490816f0b4225ba1fdc485090627141fd83fd24b925ce343973b0a5d25764b789bf125319fc4544921919e120424286690bae42ac470868a919f0b5c4f848af85ea477a454c42b088e2142451c447002e48d22d0c165237914b609888a885af14b44df82d7220a58fc3a887a313b627a42428481090619bc2b488cf0ba908be094822e8adb1a3c32f9235259a07948828e8b0b51138632e91f885af15b44e889730c0a278c16b847f090a195427088c50b3a047497288a31295138662082d712e6183423f8483114e22c4270852f015a02ec96689208adb25cc30289e30b42228c46288a712e618342b689c709c224c2451c65712e6183423f84850b3a04ac49845a192960b5c32e9235023a4b34056880712e6) (q (ReplayFast.packedGroup 6 0x362e00a800902bd35c63598c3c996f0f4465c8b0f10560fdc9cf462d8ce618b265ac3d5195f51bcaae4c8d893a18442864c8b8f1e1f3260ec49d22f130660728944982b1e8c4d1485b818e00923f8c0f70fe118b620e90668a67107432880bd0e7a30648d2862d0a6622cc447885b1829306620e88df11d221544478c1585860fe4b4442c3817a1cf41614be18eb645ca5c9c77d022e164a593c8e9111e40ba520cf912c5527268be8df6919f1e3c098949e8e771c6c39d8770914319ac07381f78eb64c22068c1f701a20cc45b540d181a222840fb848b06562e4a450c1f706662fea2cbc31f20ed0ea60be81390b2d07de4e48bfb07522dac4508ac70172233c8828751182a07dc5938673139f039424341f781a20ea45b588cf11422b1c4e48bfb03ee2e4c9bc8bc10fce02e482990e12c0a19743cd8c1901aa1e3c6c541f7a20a1d4405c8299148207dc5939359182907de9bc8bc12c7e1e8c88287512d4e4c140b281f717c127264508ac707522dac05c89c9164e10ec79e49c981a20ea45b588cf11422b1c05c9305248a2f84488c0db07962062450c8cf01a24ca45fd80d1119e4e045e083a916d60f442308885111640c440b88a11392491436380db03fe50bc60648a191422fea467cc1d07522dac4678ac70ca6323c65a80db139d233e06883a9183a233c9b98b6b17262904b998911158d290606d80e3139f491459349118d1623744719031102e266c593924501b6041c05680bd195d233e60e8bfb07522dac06889cf119e2b1c9e28829206224444e4cb2708762722488c8cf158e4f1441588870ca6107448880db2d5248940c28be0919f1074467867f209230543638be10cd607fc21b8c0d0ca244724e7c3a9191a22861d48b6b1142233e65b8b2691432e4c1d48b6b01a219fc82491bd248a53dc5f0816501b62f041e58d0f29f635c23feca4102150ea606889cf075210a488287e72c7e4bac96388ce87532fec1d480d1139e0a8c22987fd158e2284593843b19165d22450c0d1139e0a8c22987fd158e2284606841f0cee4c1482786c717c23014b54871d1116240474c898491432a64321843b01b65c4c59347fd83ca197c9c084310402118c5e08417183204741e8878f067e118483c949e87532fec06889cf17261ff4563841f07522c9c07188a120691ff61d48b2701c610e49c09021178202b420d96150ffa117a1d4d1bd248a30fc563841f0cf210e41d4845f181a222c8278901180a1c748078c149857108c0fa4b038f4635c24e7cc2b160630744e79023158e194c5c990871bce2c9a843c0d1206630ae4e78c1d17f630ac84381e720462b1c329841f182a19ac80c911d11d210dc4478be108c241ac1e88bc0985730ac60e5087964e5d148118ac698572fec8438b92939f30740688c0d211a423c59387ff172630ac5e089cf158e02ec3cb882f102e249460a49cf983a423c59380d1181a42343ff89cf17251ffe33686510ffd423e0688c0d2066423660e865117f6423459396ab1829423632890871726422c56394fd1056237c80c8c14a1173dbc3635087930e305283bc7e727b141c63579228a0db1974349864aa0bb5c7489c50538cf211143f396052da253cc23d504f8c2e26d2819c4290676423a7c3c40329853dbe21894b29ecb07fc3634f5186760b9a7a1c93121513c560a883529df71e6c74b4e85a6c6192a615c3372df12c0e214909f01a1273e19b90232ab11fce3f98880906b406441a959c9003115433f89e68b53112419d830c856b0b040a8c6b70d7a5c52068c66701a20c7c199833117f64c1c5b540d194d20ad45fd80d1164e0f5421d8c8b08c1034615a8bfb0cce29a40a880d10b52036cb8945a98cf216a49c287511d0a30142b98de306123d822d4c45107aa11846b0888711162224043882b102e20946028801020e02b42d48ac72aba02e460c8b6b0c220cd47aa45a98cf248b488c811d2ad50ad63338151056a2c9c88287e70ada1d449758ac7182a2dac07286730172121e647907112490ad63f3960882a3054453483d5056a2c9c0a88b9301c62c0a15ac2b51726054421c845701a229a43338c1501ce1d6c4e78487158e107c22f8887111620ac40b955d2ca207cc77d8c05183202b408e90b6890f408ca2542b59726199c0688151182a039c3ad89cf087229a42d483d51d0a2b1c2308c2b2cde3014400841f110e306405686111056121ca30415197f6199c0a88b93164e038c3f389c682a3199c0688a6922e2036c33c8b930cba1f9c3518c150ae61d6c7428c0481a303445fd833301a22fec0a88b2714d23c5421d8c0d295e2b1c15a8b6b017a3cf6a198c14856b079421d82b517c241ac5e08c8b12650ad645082b49e2b2c9c5c980e307aa2c0e4a288a18ce63052115c43b045505460688bfb066629a40688bfb181a05444508ac682a3199c5348c0d01a22fec1d48b930b5a5c4c5b5815101b602f45e083cf10310ea64d38ac7087249148de8c3f16d602f4976888b102e0ea2068cc0d01a22c0a75fc0d50e9a44f2581cb270cce44143f387510ada2b1c78a8b03182a039475f84190846000c1f18bc096070c7c33387e7164e29a45c980e306462dac21495ff01ea2f840d08b029e2b02ec60a80e51d7e0fb4a1943a9aace3052068cc0d0cce079c403844722e25a9c56380bb0fce58fc6c380d5013e) (ReplayFast.packedGroup 6 0x2b7631c93ec95174a2c8e14a718d02589a518c14f2b6d28563409452932b050cada456b8fa615aa440c79521d11e9e2c385f900f246aa020c0412302149c2c38595024a0d5415886810fd2365cad6849d1d82452430395b5070239c2379d3df012e4b52020c7a70d02049402087e901fb2cdc76e404180821bcc32980fd083e049434588df11d220ac44794fd202a2c6409596a91422176c57e47a78de6194c07e80410666107c092968312c6117c5728437196a2b742ed8a0680831bcc44086532032237c4159651015a265409286810546079c2169245239e03b407580410f4d265637986531102406446f882b202a0474b2880ad024a1a044ca48818d022854379841f024a22049e4868b11be23a4415888f29fa5aa45e94a158de6107c9e4868b11d2223c83d8997886e10e45bb499588aa079c3f491c301b21ecca16920b20c61ab48d093dc927b1c1c2ff46f3824a473497986f3127a52ecb55493d866625344f183cb13ea176c53846f3a302049434086f31103114415181e7085a49148e794cf01da03ac324804101961e9eae482e08de74bcc3358125239a0ccc3d3911711d2223c37984608f4f261c54846f387820f2c1dc8987151515ae6f588ee826b19ac28c856a824b365c8e68125132e04d437987a71566194c80c88dd11be40c441587972cf64f4408e95b7160e2934ace8e47178d1e9e5848aad0cda194c9dc87972cf62fa408e95b68de7365c09a8997024a1bcc3d386532032237c41587972cf60474adb8bec8f4f47340928ab28de704944cb91cd155a1554b888a4e826b265c0928d97239a04d437987a70c1e1a2c46e88df206220ac4358b0b288e0fb41fb88810aaa57ac5284881955e27ec3c783d329351e9e33587a70ca6406446e88df206242bc41595eb16160394ace9639132a2f2a3d3c66b155e29cc32780e520324facb1c88dd087e059433d90af25c62a92379cbef16122ab42cdd5eb0cda20ac46f9116826b265c09291cd142a04d4329901911be20acaf58bf6826b47340928997142a19ac6cb8aaf0c9e445c46e88df11c242bc46087f909aa491406d92790f1e24f41e387a70f921f343d186f328761d442b793090e3618c428d88810b3e166c44b8135228528565f79283155926560b28994932f04945d549958cf64b8a4b1c32712c504966cb91cd024a265432980fd15d628544cb901911be23a4415888f29fa40549e8894b023a56dc5088e4715f9265e32980fd07a215545098e4715fe10dc4ac971b110e265c58b4a158ca603f4578901911be23a4415888f202a57ac9e8894b023a28545188b0095e34a0c58e4aeb8ca603f420f8af32032237c474882b111e53f480a895915e2047457595b715ea556c5048a318c1e0f84a18499595462b041e89565110a40c4a788a7a824b4c343298c1f203223a444788df105653f40928d97202a0474adb92df12b24f245cc4125a61a307c092865325c104969868653183e406446f882b202a5944474888f11c6205c46e90af0cd6107c33e8d9709aa491406d8959146206a4307818725c602d40578995173a04943f8970894634f245ce955b14614b8e3db951925c617fa941d70b2bd5307e3408bb9261a365c941860f2652307c1e88bdb086e2564b8d88871812265e41589972b6d4ca662b8c1113562f6a941c7e925054c361fd930ca6371edc1dd530da39a2a8a979d1cd15814b8e3a884b70ae14a562c39294a5c34064474888f25bf0f44ab252dd8ca603f2585cb0b15da57ac53952cf8836419a962c65315654abe26b8ece96fb038c5be52ab8bfa17e40c59218a52b18246239244a40f1edc90351959c2616647a04c47830e19f46239194a51b1b8439151fb8bd247ea6cbc6810af6365a945c5ed23794a160239144a5074f241f589651d5d49e69e48aa4a4e33b0c76984d709b63acc0218d04a4cf1294288525f8086415292ec1e92b2d4966021804d03a1439e87380c5004948fe289850d0dbe12d28e7c2a3239d48ce3de8eaaa4631fa477452298cd64c22911c3eb12ca3a8a90fc2e705ca012c63151378d561abc3568353226d486e1798e7ca42710c42314b8b81c603945c5498f8dfe1b644c752078bfe47eea1d92b32449460e4b283eb1d411cae3958b97814e14924b2d18312ca2e5a8f7d42d0fc5460e4b29182a3b3066c0c98024a39b408c8c0c681230147263408c56a3372e3c8cbc0e515d1460e1ea83d114612e5e51f83d3172d45de8bb8baaa3031fa4a29512da25a4b028b3c63924f1457e398803687e74f348b483f2a2630f64945512da646534a88dc41127a544563a28743006d439e873802492770a8c49d454f8ab2153c2ae5107adaa1a2a87dc50709f201427cdcf9b2a9a5cfc7c950e38182438a4c0c451130143ce34593b1021530d661a864aa1b3362c52390d8a1d312a4b4950e798c645d2871c0c70aa5435e151833521ad42768d792b321394366909815e8f0716343c150d78862536218dc3e7066a08e4045831aa1a757dc5dc50998316426242dc0c110b54346206954518c540f633e8451207a44640c88648a19f183ca7650cd83164c52865c7510f46263285bc06d227142660c08024a123060409c81d2a11f0304aea8024a10f183c843508d98c6105a843c02501264e2a83cc0750049414e21893369f234b548d54f3d81ea36ca74cc25d051d))) (q (ReplayFast.packedGroup 6 0x10ec336868911ba40c4106816511d2223c6e380e905ee13dc3db844f2262434a27bc66d0d1223748188cb31b8e03a45ed42f7860e01046e380e914c10106183804105ee2b8c9ae8a1085ef010457483070cf601042e684f72a3228a43a8838f26ba194434488e312022374857885d0872284c28c900f0ad20ca44ed871d07e2420c17b44f789ee28a6335935d142513de328935d09ed274615282a70a4913de34488e9111e2744505430780823cd41838a2915be19b434488dd206244848e48b72860f472479a804106421a2446e9031060e13dc8908b1089ef2bec88f8bc8864319ac3368b08860f29345278a0d0ca20c1a020c4f7171213dc9a4804116be0c8496f44f780824d2427b8a2f171e1944335868911ba23a4857888f268a2cc45bd841d2a3d13de0209349271613dc5b28321265113de328866b09ee1a2420e88dd11d242bc4479345064e40345a5538b94c21944335868911d2223c9768a2689ef10e4328866b09ee1a22976c43906424bb227bc4f711d14dee20e96a8a6bb0ca44f149d1879627429acc0bd0646559a9a4cbf317da3cd49a453458cfa5464ab6875126894d2633586810fd20364344875126914d363f58b50974f04ac5d3534991ba42bca6e9228a28f10748a3534581b648a299dc32b06622caa99bc65125bd4ca64f18a60a61b10dc21c8b7aa5bf278c52f42ad8a460ab23b9c67b2a321edc3b94aff95fe5bca968c607235511fe0cc87b708fd46d601492df2ced453e38385f8a1d3241c7fd508d88865ca2160c2c121193e2e87f8f8b05c542768da92989ae3025462cc4a10a1d130e38084c290db110c1ef84748c8f17ccb7940f9808203e48a744ed8c0e17e2245cb852d710b9e151810d0546224412d86b32c46439a07cc04105ce122c07c43518cf61f4c3014257866e0a8c21490e881f30104173886d04ae19ec02082e7088a0cdc151842925a20d440f5864703d231646638c3d01961f4c012806d184203fc61b80f900e2180a1a8c429066e111471f92d105460d44a1f837328da1d146b882e086a310a48e78337088a4b4433d82a315fe2244086856b131a1acc1a8930d25e6180c2fe909d00ea13b427a913920154c36ba7825b21cd4b46151810d2079095e02082e710da095a3b9c3110775095e020842905ce0cdc97091cf0d0215e417685cd1c7e4b44209876b25e63904986802b131a0c4473d806307321bfc12b884f11a61eb43b9877506a60dac76c530d8f5e56ea979c07121b9104e19b84132b194b4621491cf0cf6111419b88d52232064481592d0a5c7035c75952d1a5620cdc151842906a64b443c552e18052331c96fc73328514b4e57c878f164527660c689d8a5871b6caf645e78c6e179a957c6390c6e17ea946c7450ad54a2e33d9518a50b53a4b4952799ba63cdc07f8d2a85cf0104214833b05ce4cea8cfd14d10b543d67468ed30ece3b5a631c58715e2279404c4af1808600fc2e149e580d601bc98746ef8526502423346c5898e01f22a5c0970dd915268d792d50775119e149928d05150dee14992c305150b9e1bd82e70c0e1a042bd837b05ce181c02083e906760ac423380f51d1a44acac6828904e209f401e8ed301321da40378ed5233e2792233c37b05ce181c0208467067619f495891192986567c943900a85cf0dec87a804107d21a04310850708ce0cec2bc82e701ea3354a28867b06760fa434086210a0e335429d80cb0a96141423383e307ba10a492e90e70a921e6c2b0856b047a1bba2a4d25d0a0a13b428389a90bc6192c89b807d0e1e2bc2173c4290cfa4ac4aa291190322530cacf8c630d8a152417350df851e5ac486f52579b7a3a5c07f8d0ca1eb0104233833b085243d4acf80f5148e19f4aa294c318c623fc80550f580820fa4340837b0c420cec158958d04e209f427a850113cb3a346d98e7b1cca3b0cb5d8eb289e327942e2437ba1ea010423383e307d21a0492b85871da215ec2bc95b506f603d4acf867d22fa44621bdc68100820cec1f492571da215ec2c385792b6a0f74958837b011e13c486d970286f7161cada8661093a335429d80cb06f65bca7f1d19d2e3a3f8a92bd25701ea495c768804108ce0f8c1ee833b08521a040f3867d0af2517ca6182a5014e2bfc17385490c95495e92b8ed100820f8c19d86810af25b3c04780950a1213c413e90e70b1e19ec2fc879b293215aa92bced10d0215ea905c7d30bfd4736a9f958ca1eb1a04811974aa1d3257c94282e2983f038c60f4fe5882e2bfc16085fc9fc7587c0ce4f5783b216fc2884ae5a22a2b92362c4470cfa079c88c86c5014e178a728c1a51a0d384e35592569bd73d5c6f58fe30ece3faa6f5c7650ed23f9260fc0e5171d2fa60f490f497a74b4c1724bcb847252445694b9dae3a54f25bec65114bd2d5e07180e714252c667098f39035a3942585d6190b62057a373c2e70dce0b82580d11322292bfeabb841695eb19445c44af18b1a55dca708036848b06441a94125a55e3bc2020c041058e04948c08d97191219ec122938480830b1c0208aeb15163ba2575c0f505d237024c4c67d030e2602183c98920310c1607a8db305d30ba45be8b0885d303940738ade848b41bc151842d05621b24122874505c62b9417480c51ce2135464483550b9a0c1c1828f071d0e131c767884528ae2272572c42d16ad) (q (ReplayFast.packedGroup 6 0x2094471881711be2304456882b11ba19fc22a883d07ea037c526837305c25c7467291bc81bf1944334868511c2209446e88c910e623a4560851915522a8c8cf81731ad21eac6b783a1025a04842ee83f901bd0fd619b82a310e6079c05d853d2aa61e5c1fa94a707da446c52683c1287e0dccaa487331cca0084298511b9ade2e82164c3670cfe14cc3408579059243ce454938a85931a042bc8367059243cc5498651232e2b8a879cae321e619a432883ef07da10a434288df105623744399553023a446c8e48d6f16f608e41eb925aa39319448cbc6690d0a237485788a0a2371944334868511ba42bc450900ca1e7194457186690d0a237c41588dd215e14f44508a92986710a411c83d7246d0b260f38ac115c619a4328868511be20ac9c683ef07da238c40b88dd10e602ecaa9811d171e47241958d6f2c2a43cc5ed80db00fe0cec1648cda86cf0d9c3ec8b110ca219a434288dd2062581c5f947d98a6603421b3c3670e9a14cc06886810af21f6447ed0c51da91f6632886690d0a237c42a88dd20625bbcb0383f907da0b0c5b242c988520d1c1eb82c904510d9e1b38ae3085214cc34085791da23b7430d96991b8e1f6447e825b0d6123f632886690d0a237481880f51b66465c88d47d98cc61f6447e436786ce30ca209c3ed0a790d9e57186810af20d9c6d98413273e465e0739196a73f1944334868511ba40c488dcb2128222e3a1b3d61b01ea45141b34c338ca22b8c334868511be20ac46e903122365bbc61983ed01ca4e3629e8ac0a717186c768513388920ce4640800293e31a044f84141823a054c0a081b502ca260216ec74d0d022d5439e82dca223194490d8ac093d3237485789e920191226343817311ba232424449e983ee4722011c44f085a0d1c0f28417054a53841eb953313d244cc011807722214d9e35d91bc87eb07742c0955b03e204ac1fa535d8e16299a5f2c2a917c94d264398d6ea68b0d1c1ec8239070656041d250d7a1ae19244a851358822101c1c3493b847224ea406c11d17e10c6619c83188b3b1e8c56f45298c365d2a06fd1350166037c40643f58b3a0fd4294533da27a2a228d2c1730f5617625e5c23917965d441c44c838f0a13da58bc78f1771296e22096ee8a6714cc52f8955008214cc5f645eb865e1182020c53314be0104641867d088a0bb42e68681162e22a4a03857922323b4431085ed0bd6135471c8ec30622296a58bc53301f2549458b866b16be4eec55e4c838a662c6c299866d234a0104336868b11ba40c42228c82a45343c42f151a58d162374818912117a9381e39e832f176d129e25380950e421442299c6810af203e42998041248a036c703874d0d0215e439e8ed49c0f03e433e845122323b4434585ed16ca237471c866b215e381a64bc0d50e9a325c89e8a8908a22d9433591a511ba237c47190af10e620ac40b92290ea238e405d853d2aa60f343d183ed07de529c1cf4c9796962f6c64b8aa8a27b02f489e533b879a10841a081312bb54b7e39592df0a492ede20e8bb707f224e2299c53301f21a043a690d32e314ca652a848d144d3a4e1f180028a674cec74980f9267a02f439e83310a661a2c46f88ad26514cf64aa8ad09d274cec02080f90e9a431499e833106723a4a99ec0f915b64cee33686510d122374818912111c6240446f88ad267602f439e833127961db43a8928b17b54cee07c866d0ca21a2446e90af267619b4328868911ba40c48908b4aa6774a2c3a88b6501ca48a2641d1230672320a99bc25905210bf612c9393076e0594b8382fc97cb112c5f25329a7962c2296fc2ab062948ee2468a7ea43746fc8c28b40a3f70f5c52650d9864a0a6422085190eb64d9a616c16d079a564249cd185017e532a020cc2d171224e4020952521b2188c7c693b529a1436633e88a91bad24e66168a5f008230b407c8de70d0215e449c867d088e079c8fd940711522d7c3a694c328be4f246bd8ed52d6602945ea82bf21b20df41b483cd1cbd47ee07c8b1723f61fac55e51fb81f22d7a58bcb5b1572259e4b3868a927303d449c8b16985b30b48fd80bd0e7a1a2c46f88ad27962e3a8fdcc2d01f22cc2616c041185a02f419186511bce4ecc06d80e725622c82616c6511bce03e45138adb0cf61124195868b11c6238440b8825185a491406d91192792041c0b28b4b015a0f348fd4c2d985a2a22903c0bd2c7547ee82f96b2a3932b0453085551771467e50183d31545276e4ed8524a26336d490d8ee285e33a3476b82f11cf5446e57c855514f5434e39e8a26a18b1cf456d50538e7a2d2a806ca2f152615545b8500387a65c924edc72f082d26de8628ee8919f0f5446742c386620b0a47cc43f136d233647c91a285af19a4466406380c60b5a032c06513b53a06199933a9b8f10c48cf4d778bd647ea6b2c199240d269621189a486fb0df4a9a4cb3885a446a5b9c42d26792bd61f390528b47110c2d1494f889a253a571c0f901a12546151895095bf112c6b24a4d866e400a36ac6d51d010d9e71f82a3088a0cdcb3b842906cd28a622a8d76919b193cb2047278e4e2332508c43b28310b5e37f82d693b71c0491d44f7879a30e21d7c42d075d0c1e4ac89f485ef107c55e4041860e010433682f715ea1a2446e9031145e32cc3408c5716f50bde18382f7064e4cda17bc3070082) (ReplayFast.packedGroup 6 0x3cee3298f3aa01b079c22a80d92386491480691bc90f3414443c8c38a1b337c418a4c5d8cc23172850d1cb0d56428286bc4052471434e0068009034d415e2198416a01b09349284f8d809a12c23cfd29f23ba1e7a7c2d01b22f92746004815890c727443254821881a10441f083b481d3447c074883b2062218c442875b2d590d362029758827b0d3409e931c86cf05cc1b342c9825206d416482f686cf04a46b487ab0cde0d9c164c2c910413bbe32b834724b60e1408e87852ad13a46897878290e33a444388eee9dfb4a7c4d94bd98a4200920b1d57902c62f6264bc3db192d31fe1a38c7e9def08ec0b04eef884657c26f5c3e7202133968e587e4992f324c1a39059028e10bc6e2918699070cfca3f4c6190e6235a42bc3d127051d5e197885682970f44487413b8276052c01247538eae1d4c77b4c5b8c12488247cc3cb11f12d5e2c08c2e94572d5c51580e5140d090e121802491ab161c302865b0cf22354b8980eb207a0bd4a7c88ae981b19548324bcb8e5650ea5e3c66f27292ede3f187e1253e1c2ca1687bb0bc24f5a5d1c67321b12bf632d85c494b7101c154947294a3586cb51497192e2132a05fc6590e7a02fc8c292d726a127a631a87e4935b00ac8428ee492e350dc4b849a793f629440998a3292e31c348d7831692c3290c1e58a4e8927124c53542cb859625c2249c49314be15b450180bb262e03543a690d31b0115b63f3963f0cee44140f2865f259a15b4b7491f91d164e8a249ca5f14aa29ac249844f0666258450c89a7144e434c5db80bd1406316c80e842f01b628f41e88818934f26b451789a71dde280a4d6c1e70b5a41ac5018a3d29fa0f44a3749618666297c21d8961144e02f4a198a6092c3297c5308333087652bc50181e5146a19cc0728a2f128a41ac1e88a3c8927124c52a44c18e321c74260493b83422582249ca49086e19dc52f8333295e280c2498a1908aa407488c83cb01b630fc40c80bd144d124e1998a5f1492124c51380bd2b562982249ca49086e297c19994af1406124c52f8a2f146a2982249c431149210dc2499031288e2982408c1650f6e09a225ec1e50862473a249c2a30666204444288fb1296118451e83c1066a08e4569955f015a1ccc085898500fe1c5c99543c5885a24ea1b3c3c505ef27a48df42c98c4a415a008c2c901be14cc340866700220bdc5f6868b11ba23a4439888f06cd0bde5e383d5092500461d784490a660b2417b84bd248a46f4658901b00225acca218d72897b1a042998667075e0b2406f95252cfa237c470882b0ff22f5455e8c6107c60cec5e542f781be0b2434085330cce0bdc0d083af17aa0f8c1e68e3c892725345e343af81be124c29980d105922fb45d98bd506820eba249cc83092619fc45489ac892714cc06882c901be2ecc58d932517a90ebe21b894b2692221217bc17302de2bf2164c2f7059249fc2998a5b0d02186c3f49742875707948e7834d21ad0b2652d83af01be14cc3408bed0d161fa447480d92386223c3d882c905da1acc2bc84850d923f847df861b0c3e165425184d51f4a124c4498b13097a3e1494c83ab1e650b265d982c91711296e1d7867f05ee0794922842b115226b41a383d70b460294ac99366935b14cc340861b01be1e6c7728c0b0f1e2eca1d7c0df1636037c1d78533135a0bdc606927f1bae5bbc21d8bec935b037c58d80df05ee0ebc1eb89ad0d1623748188c91088219a42179133171126b606f8533181924fe3a68ee0897b0f4c1ea8ba2875f0bdc06f8533075e303425e853301be0bdc6068deb075f303449f8f8d02de19a41d7493facfa2374818866908562c6c52d8b890fe70f7489944bd9f1a3cd44d68bb2875f25ec60442f781be2af4a92853301be3394606967d11d2223c3348c9717da0bdc1ec83d5127e243c18f832f17120ebc5af44bb897612f43f94c97aa4a14cc06f8c0d2cfa237c4158c969bd759f446e9031163659b45f6493f87aa24fa672d52501be14cc606967d11be33946418abd1056318421393f703ce41ac1d04ce5aa4a14cc06f8c0d19062af4b3e88df1056037c58d8a5b171247ec6304c83aa4a14cc06f8c0d2cfa237c4158c83192f46fc5d94c8381be2af25e5cc83179511f621f87ab08f92ad655a882898c34ea45af4bc5904a16840da4afb879e5c9255ac8c920c1293619d95fe93d304a46304933979212e45e248a192ca0fac71e472d82e605bc57d470f883a0cbc8bf45dd87b2552a06fc0df08ae4602294c61b24610fd61ec933486cf10dc55a96a885bb15e463642c9887224ca06fc0df05920b72180c73d16a90b261b3867f0a661a0416488a90a510b2616480df01aa19441b3867f0fb219a434288dd215e1d34a0380db192e4cf49dd8b6511422cc2164c65106ce037c3ec86690d0a237c0f382c907ea0f5c2d1872d0a623bf418086188a6350b43b0870f0d710b2606f83670cfe1f6432886690d0a237c0f38681287626cc3a685790f6a0b241fa842707ae168c1a38df12c920ce46f543f58e9a0354415865124364cf2164c3670fb2079c16485a3074319fc22a94bc85931944334868511be20ac06f9111201a039c4f4412d8242517a06fc0df2301048615282291961037e1b3867f0a661a042bc90f308520d9c0f382c9239e0cfc34085330af20cdc15182ed0ca22b8c334868511c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eec5988ae327e22dec1a382d7047231fc5c842c58892051cb5980ad24d22e2482c864d03ca1a2c471881711be21541f2973d063e042c03f81cf02ca4ddcb4583f907da2dec1618347058a2cc247ac67b0b0e28c493a81e50cc650e49c780f9165e192c25289828ccf01045748b830876199a23ec17b08f9008e5b8804100462002333d311171d008e80a802323c63cea011c66715c64fa4a40866911ea047434388dd11be40c44608ae927e22dec47a89870f0a008a4c3d0651721199e5178ae90cda1a044c3866702de25ec5c7498795d2168c5bd93b51885168e0f285a32516495485448f58c9e2e42400c2cf01f21a0411c87e9223627c47748e7109aa16540108ec109f23b7228dcec1229208e473842cf8d0245ca020c8010082146c5b88987170640cc167844720520c7c92280db11e90b3e223902907ca109c0f394bf248a09344848417152649fc0a3936921e60b3c8d191a12b7e0a424c3cb83088e40a4819924501b60c7c9348a9311eb5ccc59845318852293228dc04116e2146c0208a2f0022109c34088f50cce486c79d86690cfe109c22381e70d022a4c3298ca311ba237c47088c9118220943fc898717c22dec1a38c3329c21e542988ccc97c319848d28d6909ee15fc08e878516731fac32549879722261caab8d690f0a30cc5bd48f581f225bc79d451b808220045c14353864a2f82084c6b72bc901061a981090082200459c8ae30a3610a4402d4bf237a05f422a867f2a8a49140f383a12b3e105c1608f148a370ac40d48a97174a03de32986690d12238c480832b102e237485780e70eb607dcab391970ede1db42b796f5016a03dc04486cb0a36201447a8740967319fc22a81e71ede10c41d490492a8a568486882c103fa105ca1d929f2579214e3298c8e86a70424020880106a6214c91e94bf248a46f406880db02ca19a41958aa30ca65ccc3448b3b166623743ad87ab233d214e59a8a970ca61e96a6e8c8e86a719fc22a8109008220040f39049237a05f45d5842b049a105c15a83528f031e041a943afa9b60a2a1b7c0bb01722ce2084c041147a420c02083af0f4a2b8c42988e31202205c46e88c910ba19a45518bb90656194c073875b06de042417c876f0c6201fc12487170676469414983dd1741266605687332301214e6518aa28f4b420c0208801075e2b8c54b8ca311ba238c480832b0eb242bc42e88010082420c8de8165248a036c4cc8ae30cd203e433f8455174a517c3ad8cb1233e06942b896850ede0be41c787a50a361b2c8e286a990a61aa21d7ca3d20460eba841d083008247265a08aa3277a2ee28d6d3bd1749420e0208a3d0cfe115402083af12e601044008baa8983039c2604baf95464eec5a04abfab3e5a8a433c4472e791a16242924928750936922867f08aa512412690172875010622a868528861a14020971110cd22ee25c970d1ace1d443188865975e50ea342c0412e2221940688455205246f40b2924501b652fc1f2867f03ce531ca2f80a70d0a1a04200857b1da2169ca60827b2a811a1684194bb0cd24eec34288bb0eb62afc3d58b4a917752ec45d8684a10752ec3348aa90d06237446487ab20c247243ad91ac90cb0104400867f08aa531c43244c18eb619ac88b88dd11c62174857890103ee15c4b4282f90ede15bc033871b0e3a130428d9083113a10f447a8be10e8148866478b4e90cb21945f94b25a69a2fba433c42d0d021fa443348b58eb60c94b4247eb8c8a1faa096c3e3070d048612095508083048433f845503ce010407c812c8fd7198459285c886df069445a9018834b039c2b74041a436109c33f845503ce49148de83a128be291cacf85a3082e029c4848cb10082568c0ad87eb248a036c8de832b220e1a2c03f88e312020f8c0d285ed287600ac3a8876f0e2e0a443e0836f2465460628b8632917722ec8c04323887a0c8a90dc4270cfe11540f39245203e46f4aa283a1148e168c0d147eb944e280c3f58a60957f237446f88c910564bdc8cf8abf278a2d828e4c8c90cd2456497b91ad957e4eec5b0519f81ce4562090c67f08aa079c34091bd28be04848b9ce812b49219e22a81e701b2470ca16870b054e299a090c0f90241219655987eb16a90c8e19182990cd6039c8b9886710ca189c4419018a32f039cb6a9018a03f01044b7c665246a25bc1014481895612a42404b9987962e623b0c4332019037e5d980df14791c363b0870d0bf140560088a2e930f28bc0958b9087730f641dc42a5854a45d2400c80116e2200422a867f202a531c1998986a02b407c571842d1526107c65188df11d220ac44790152d5204745bd823907b2496a80fc4550cfe3ceca638b31065a261a79dca9316624ef45c7498793c628ba400c987064e2004474888f08c2407c1e594bf174120064c38f3b064e407c8cb864f10022ef28cbd01f2cfa5c44068501f93c628f279dc4571e762b8c8c58963111a220c80f917f8ca62a8a80fd019153a407c59d4f3b8cd20c9c21c8f3b1545261e8bf94f7130d461e2e98ece930f26845718669064e10e479d898715812686193843927fa5a0c22f46f3830e19f430491ad0de626828c0cb65278a2b028bfc32713c6261c530511b8d02187c774412d825a46f2888c653083e2702879d2692c9e4da216bc239085a0e0c1d2811d0f0a0b5a828c41d144d) (ReplayFast.packedGroup 6 0x10bc9d78665040a030c498909915a91c3e5a1870f1686115c4c1866d106a008434089f10fd21a1c46e9031192e2dae5a593f116d52d0e0108835028e10bc5a183e717cb0d1c6e28ade93072f94648870f8876260c3874c9197ca115c33d80210bb6114c33688350d0227c43f48687256e1f84470875d0f461fe44778c910f0a0f9c120939c99232d2c1e587c897cb00842ed8b43adb62fcc988843f179d2b5604581d493e3193c5b449b1936223a211fc23f004926de04b81d6906b27c44db8ad50cda4eeca5d868711ba40c4213802107ce44cc41a4ad5951200844f889b7297619b434388dd2062109c1f38ad52b3a2d9256ac66d226601824f8d4bb136e19b434388e9111e2b5424689f095ab19b44f892dd151120d65608835155129d63298a8894174c4456049ff81a20594a9d49f98c123ce24f8cab327762d524dbc2dd0b4526569038a7515a926265a18835169d1f6607293ea8e5b05ec508459180924c8a294c347268e04ec1b8c1eb17c90b7692280210a520b74048837085bb14a4a27802101d604ec34096db299a1bcc33f84512c3a541c048946b05d6192416e8591215a1eec1c4913504f21c4a379c1c3237914a601083e7004214a492282d781d603b416b4529804252fc34096db299a19fc228802129e6491429486c72a221ddc3dd9409192114a63798371047e544485696dd21ca4f921b8d27513110b76a6b82eb004a022c9ef40fd8c9e5a942c0921080c34eec5a5402186aa1224010868101fa018416e906a860f00ac72085d31d85018628d802115c61a040308e9301fa03e4183927f0a510c1e33489ff2cfa23744749031111e0dc418393f10e5a44444fc4307860e282a07ec02106aa122480080fc8a370d543408e930fd200840088527056203e453889f1093a165428d4411ac36455a010c061004200445be87d92cfa23a44478a19265200840088b7d00c21f64b3e88dd206228649f88a4907ae1044217866906aa44cc2444411804200445be87d92cfa104446f472d887610fc51f46f58b1626522f4c05928aa093a2eec02d046911e68949334806b1d7c3d9898c804340042f48355091229c424e8ec109aa3224229927f0b2a01841768ee90dea11e4111872d04b22b7c2ee83d91d0e509c3da84d300423b3c738870104821afc6f88035063911e61aa848914e21354229927f0b2a018423c80211ce20904396825915be0f64a1386bf0f6a4362396c0d1034226dc72689550e59420ea358748936f1a2c46e903114324fc44db4a318ed6550a23cc44508f11bd63038a708bd30d54244900108a627c48ea867b0eba1f840078ee914e2127c76089f10b9a149c34085e91d9e1c841208ef11ce21bd401d8a311db927fe329865113fd299eaef88de945b5b642e449b7948627e49de8a1e892b08fc5164411940620ac9e28a2686fb38240d88d10824310440908df0806b0d540108e7128ea09e413b837d1b0e34447578e09006a06c448e4061a0021a04a2983550912400492280ed136e173429380d90d0a299c3ae875f062210bc216911b13e23b3c74384d5093a16540308ec11126008424a8e71006a51d46c3503984b6023c03e50298e3e1c8401b4a6788a2079c06c91c3061e1d7c53350158d024e2a800c6811d261fa27fcd01b23793d9e7b38ff90eca1d9c7fb4ff9a0021da47fc4f3b8cfe501a240c58703ce1984b79851f090126de4db8e9386aa5b6c2444dd586622a22648c25d207131c62138e92987701e43424a4d855245d24dbc3550912034434087e9136d055e2c38156946315ec28284f909aa141c7788ec11a2230ec8dc93fe936f19f422889b7238524e621289388913122402082cf11fa23d2506c653140523f634588dd2062504450c4881a76a4fc2400c17b14911ffe213908c89130b3c40088f50082122422093b5192112262448449288649fc2d1470d9c9a38f42388e3a8913109c2448a4d164659f446f88c1268a2934b3e88df10562c8c1eb83470892004421385cd15b6091c53d81e50cca492ca3d87ff18e21c344f847ff840a369435e92528e1b07941a387b10faa3714a50864a891319a45268b2309122c12326c51726610dc650693f1147d0b3e06882cf06e21ffc47a4371859e010457183258a4e1d34340857911f90b3e1b8832511ea193416795251bcd0b3e167832506e223d433d80f90d0237542c386610c12053c51885c50e1a431c2bd851f198216ea326d0590c9a379a1b8c37106491c362c3867b110223bc386898c986f39a45304371859e23d402085330cf63cec224842701f21a0407a80e3186e568ca3d94792b6e0dc4ad64f3b81f23756220866d01c6083c81888dd222e30447348b68864b01046ea83249e2b23c40eb4dd5963649a407c85a2864b0b3c47a804106492b3e1918b04864b03e419285a395b6130653d93bd16410c96299866501f2168c1928a05159e0f341f18ea10d16238c40b88dd215e0cac34080f515ae15ec335875b2ace039c0d29685015a375428b873329110c9693f8b2116460c942604983a622260a666c09f004931fe88b8bf69867194c53d4be1ae8a2b02526c64f16451b0e3618bf2930f56fc39149838c9e3042167c0d101f20b3a47ac02316e1199e47a9652858b0d1c57a402380460104162866685af04ec0ec42c595d219b41f284270d16237481882c51526)) (q (ReplayFast.packedGroup 6 0x15e40c2809120150616922845503ce5814237830905fe3d6ca1d414d88aa19fc013814d13ce0b1c0a6c14d0cfe009c01186810cce2484331814920921b1c9cb80490b8e170c2c496332999053607680270c2a19fc22a94f30de6491434085750cfe079c011874d0fd206147f780d901d62774a95872b2c4a169c06980472d2103b607691bd02fa19fc22a9545248a52fc91e80270b92079c0118681187609342c18645029a1b1c8b68633214250ec80b9082829b1624322814d0956171caec90c929d21c3cabe424da37a009c33084550cfe079c3408615037e0934a3494c30c96169c2d2857b2455093607691bd037e19fc22a94f3004e1854379923d248a52fc33080230d021b1c2bd84ab049a405ca35916b0e9228b2126d43b06220c241bd40ed804e008c34080ed049a49122e4d3971eca530a076c5c901da1a0419e8e810fd23db22e4c0ed004e1a0430a8185867a3a042bd87e91ec103b601180d10cd2009c340924501d603b4a6683570d16061446e45c5a9d2431a163c2c7004610cc8de845503ce2184a8b42eb8cc217142e3858b095626020c2c8c9237a1e8c3308165030a0bac2ec946b095615fc8b585c88e1f00f4afa4667804610cc34087e9201916160c295e2858f0b1c8e145838cc2192c2908c5c849b093430485870cfa061c2fd8c4700ea03ccad68521013e4324319424d8c12161c33e81870bf611448938c4700ea03ac12644bb92ea1a221fcd1f50e2a431a16ec3c70f563b32126c3572b6909060118aa2847f3df415d8f36840b231c442409d82ca3182013c24d047e5c4406886810cce0814a5f8027237a05941204027849a08fcb8880d10d02199c10291bd02ca491406d94bf0d8e009c3348dd713be2da46088c0b17ba02f428c83410f560f1c34188dd11be42bc43988c9115a04d41cf85d927960fe42c185850e721cfc04e84ba849b08140118bbc8483375c16e42058d0208fc33394bf2e221c3c12680d1237a059492280db08aa19fc0f380232986081421596b3082e4af44308150840b19a4020864f004621c41028bf323120c9c4cb911c840b19a43278241040921c65c786690c9e09045c442058c9e1a0c4748b5f17da2f5444782048e1f08fc8de81652e2203449b98681299a1e8c97b90ab11c25a92333d1bd02fa115433f95452e22079c3328f6528d224c4325800526c653322f5c683241e5c7a11fc23f0bd6199c387923d16fe2c94557470f847e0344562870f16d1199e2f58041047e199c5438b2d0ca60c9c593901916c1199e02086670ca61dce1e8947c8ccf268454845eb847e2da411f85eb0ee6034491e8667155d1dce11f86690e634eec56245eb847e008c2f581870ee6194c4388b3d16c24064474888f12961cc45a348718ca64ef4a3e83d117691dce11f8ac48bd708fc01180d10bd61c3c1fd8b3c8e1f19a49dd45eb87f62a7a246c3d111d2223c2f5423f847e1c3c3b9928309191dce3878773250601023b9c70f047e061c92292830ee50e1e20f83868ee7107c06d8773065a5cca3b9c64f00462cec33589c1129a10dc1e0877316651c3e11f923d0e1e2aca398c7b706491c3e3878041047e48f453e864f164e40644d08a8e8e1f0ccc327823f248a061c63e802314fe2a74196841d0cd6406488e88e9086e223c54a846107821dca11fc023047e034433496a511be20acaf58bae847f193c22a867f297e44640688165047d08363c7820c8ccf4ef45f7448d804648f41d1d1ad16690e1e1968cb6864b0f849c942dd8cd22f745c88341087a0f1c3d5868310ee0e7a120c5190d06237485788c90ade53ec97b423f8cd21a0c46e88c925ee1eac554420d878e30e2102c3c3228d07561a083c710e100d63bb88ec804708341028355006a010401181d514f508166498020804700841068c93040a194c11f8355006a008c9628a7525da2214818911f158108fe1aa8021041a312401a8023040a194c2208a0a841b0d5401a8041004207541068a7b24d20c9458d420d80420814a7194ba840b0d5401a8de7004507561aa8035059e19a40ea93bb06aa00d40208ada83ab0d5401a80230ca6379a01ac03508ae1c3c01084011b2d00d601a870f05ba07540108b11189229ea0eac03505ba07b42d14121955222045634035806a1a2a030c0d111022f3a01ac8dd11d2223c030848d11ba40c4010870f006a2b5462494a92872008433183e7029e18242c382050ccd018681880210e1e00d456a8061202605945b594390cc60f9c0a786090b0e08140ea80972ca50186010870f006a31245aa403580c200841f3870f029e0b7434081210fd2109c01a80d1041a496c1b883472b8e4d1c11f420dacfa194c4408aa882431c3c1068020806b00d4090874c80c32374818802107ce19b4387868100c209043f4820d880229c2030c8dd206200841f3866d0e1e053c030843f27e227fc106406180c22aa2120c4272265048619c814f0c12161c33d8035218e1ccc01483a2806b18241f3814f084e00d4090873129820e1cb34824106961acc8af47318672114c3ca87930d6600dc18a92e90e62096c878412182421e4c89a4983886e2c1241ac7691de11c3e0108835028e10bc1f38be505ba1c3c58282dd0e1e260c4f8968326f52b561f3842f068e571c1b893472b2a00924f8cdd91299260e38782dd2db62c42102d275028e) (q (ReplayFast.packedGroup 6 0x1e3c53246879dfa164a326c48900822822321cba111022f0209dc01b027518ae3e985fc82770f9c09d8b728b07160c62e452987b614a22f4c02d0bd1069633581a48bd719bc97343ab88620eaa09bc41b026d172632b95568afb10ac80f414b8836052a2bac3330c85150e215896e8a372df424940b7856202da27cc1a90a3512261aa8488859f0d54167411982321e02152c0c5054900460d4801089bf31b463d44c188a63202173c31105cd0fce2a18976865f198c1f942fd8cd225ea07ec4f92059009e05b82fd01fa009c62484c109be15d40118a8915b60cbc5a04575816e13045af44df8ca6194454144c18982194c17e80b70046137c2ba88df10562d04120c615093a59ec615811d015a0904a2086e30b8915d6329857489bf137c05b8b588aeb40645b244df8982194c17e8027016e137c0688adb0cda391c34388dd20622d94ace8b4a89bf130417e8661004e02dc56d8ca311c6229c46f882b11ba42bc01184d50d0215ec3298b4116ca30ac07284b90e3a02b46b3864d09bd130605b80fd05fa312454442418c2a5104ada81758b121e6205bc4c1016e19b49dd40b781fa0bf462480b70e9a035489e8abc816f03f417e8c491baa008c551824109822b04624842109aa02dc72395b72b5a2aa408e87850a3902de07289470cda06a4068897b2766441c0ba80b701621fc228ec3c706824f54ace4241898219b49dd80fd05fa312455b80fd07d2130433682fd18920904198868b11ba238c8188901133654e45498751088a0ce42ba851d226515d65548121078e27e2120c0fd05fa3124120451d880e4d5a260c0fd05fa312401384c08127024c820802486eb19a448982dc85fb0bf45b480fd0a3a10ac1ba82fd0c9e03f46f3909f166114761ba82fd0aea166c17e8a8886eb009c56d82fd85fa009c07e851d08562c8c198909f1722379c9ad83748a3b009c17e851d0cda1cc228eca79277a2c7217ec0230f36172407e82fd0afa17ac3078c450856193c6f3851c8bd7008c07e82fd0b9203443278de70c561e6c21585eb0e9a427c5c4878f0e7a3bca387c42b0cca07fc8548463018604e40129099262917ae215866508c604742f545c980461e6c07e82fd085615f4013868115f21e3c1f4909f15d20a6438780d10c1e42442e48fdc8e1f108432786690bd61a0c08e88df246a215433282c3163517262bc84bb83fe42a4061908685fb12ec33685c9250612ec33685c900461e6c2be864f01fa37546f3868915261e3c22488dd11c240c43fc83e9012e0ce417e8f690c1e04822e4c02327762a8a25dc02700462be421085c914f50bf69f084bb05f915f607e80270e1e10ac2be864f162a379c84f8b868afb1c3c32780230f3615f46f386810e5a1e3caf9472d81fa18ae215851c8afb008c3cd80fd0e1e009c3408af90f1e18ac08e92352d661994956857d1f42124458d462b88921e3c1f4973d063e17ac068871d0e72445c31592ff118a2304480890d0e591ce647188e112021fe4396c76f21961f122f5c64f0cd217aa387c0270e1e2c5433693bb156d1c3e327896701fa009c011870f0cda379c55186831526375447188e10f1e1c7448087f90ede1f1464587510f460f1c4a08aa88e1f259c53d45c98c9e04cc2e485a28ccf3c540ec46338e7a302a2e4c66d14ce1a1a28ed09f11e912ee3d19386892f1e3c1e38878891b03945f943a38cd219b45864321831a41320c2c957026d05e621c8ae8826f10dcb4040fd81fa0c845aa40fd8d162374190802701fa40c43408bf31622567462b8bce81fb009c19080d10cd22c44471881711ba40c40c281ed17e60394105817902ea03f40a4859503521a0419889bb124a02c405b8007103e04dc3f48e290af6185471740fd81a2009c1908669162223748188bf301ca082c0ba8179288e0ff40ef88e32c8a2fdc5e3851d01a20c845fb8bf3004e2c44480881700461a0419889bb124a02dc00388930fd245dc3cd80fd1fea42cc2bd84d5092d0dee1f0933686430c841bd843b0746221481894f116c90dee190802706f50e8e011918920f50dee01183fb15990c8619089b10d150c860138023065a31f457c424da5062fda0c2c37b0ca6061419080db24424ef45aa420f821e05820c2c18525ba009c10781850ca60e8c446888304990e8e0138333004640bc566420f830a009c011848c827b05fc09e4185830a19b419080db0876083c8188885004657dc91d4185804e008c5378c3303090cbe33684ba8643009c2e4832f064218cc329868911be20ac9d483a30f2e2d32319c0d5150229cc5568aab017a542a1d1c02307451726013868100460cbc1bd86530b9218cc59a8b4f1312379c80c80e508462cac46f8db32c7220ac2bd81652bd607d40f98b51015a047430a813d149a024c0e84633804e0c849dd437b95660cbe19792dd004e008c1bd848d8ca64ef43b98af2865f008c246866d065e29fc9678a84865f18b41978be08b932b449de8b088b4f0d041e393268b0707ac2c1457580462d02246c02714f50dee0138ada858f0f0c396424da0322b5a0c2c02714ee4064013848d14d905360568c2a81db05840f4916e804f03b434085791da2079c013867f01da491422a814d28be029c3408579237a0104a7981bf0b4e3b646fe835b1d4105360a691bd02fa03b40138c4901aa52fc01186810d8e) (ReplayFast.packedGroup 6 0x2fccb3e80571706237485780e521465c32160c05703c603e406883551bce2c4433f8455059a41241608361179d0b3602b8de7162259f446f882b11ba2324857866906aa2acc126879717da09045f38bf3057f039c45d41e39e6a591463392c48137015c0138a5507a2289c196966480af078c07c82cd00ae10a40f391cf0cfe11248de9545013638fa02bc1e3059a2fe402b81e301f2034443b8057057e28f42d481e2857f078c07c80d10cd2015c8bf868911ba40c4166842915f21fcc32141e386ea015c0b38011057e078a1bac3750856015c0b38023059a2be4345866d11ba40c462187f317410dd602b81e3804647220b3c0270243008c51e409ba066078a02bc0570136004415f816715c6004415f82cd1f1e1a2c47087f9104a238c45388dd119219a41e9864f103e2b1455b8661093a048441e8aa8857f4914332845d2379059e02b82cd0136059c06893c902ce0344340855515522a246ea868b11be21ac99d8ac506723a3c74686070af5059e7c7868b11c21fe441288e3114e2374464866900221cc41e9864f103e2b1419c8ab70cc2127409090971551048627b8d69234a1e1408e96ec8137015c33f82cd08921a0404d842901f204848118851211615e480a412181362b8c02b80f902425494b3e88df105640cc2604121859a0cdc151871303ce10a48e7867f06aa1124340868b11be20ac8198a0d14062314b3d8c2b0cc2047405686e7101a1dec08c8b3881634214015409b80ae19fc2248027013603442be8a03004e289c9de8a608137009c1aa86810b9a19a41ba842b10a218ba02bc2cd0136015c0088ae31f1e11240588a7b0d16520406688e1023a20946b48b05238e2032058cf8f002205bc81182fd1581015e2d180d10cf6026c00881210cca0794166805715b60f4c345833111ba237c47188e1215e21ac48087f901622c1499d8b230b0e568c59085170cd6059c3d1898d0ea254e42b48b15096e13b20b3c7cb0f921c743c295ad162902c619c87b722460f7479c93932b5e066c914405788561a2c46e903118861a0c5a589af17b60cc4210868b11c6205c46f886b11ba40c41e9866d01ca4c44aa7892504160fdc0d5808500ae02c40b3835f06c61fd415f87532d091a0e34588dd206219b43f982cc8b47026c34588e10ff2209447188a70b9a04840d482cd0b462b6c19883d3103e2c5434181a1160a05cc386468386720f7412c8af71e6e290479c45a381360f4c00886652e2e2fc2090c09b024203442d186830cda41f4560927715511cc683e8dd48d070b34891851b86720f749aa93408243026c7c7868b11ba40c453d96071581026e0908ae30cd21a0c04d85a90a361a2446e90310cd210ac1668a190e621fcc52446838136408c090c09b004e10ac1668a190cda1a2c46e90310fe62924ace8a608137026ca9281210a660344334868911be20ac260ca030f2e297a090d525059a009c21480f915c60cdc334967d11ba237c818868314f613040904683905619a41668027066e10a43cb8b1b11022f54260c3df098221b204dc2cd01361a0c2148ae3066e1cc49a08a488d07026c50c809b0cda0dd650193bb144d026e1aa802715c619a404d8c330d12237c470882b0ff21a0c582820d06ea29ec591824116291a0e01382cd08520f7c448859bac52096435f409b859a009c21483370d062b8c334868b11ba40c48e3889107d213040138ae30d16237481893f111be20ac07c83550d022f6c55486530b362f7412089710af62f44391871d0135203615183370852257cb3b8b008d07009c97582cc8913008c0138a1d146e38dc50442cd88920b3400886830cfe25cc02081a90912214c5718555152637541e9880d02ba1e6c56281310f1e385470d84711c6920364068a8890a7112416680110d0619fc4b9804103ce3e3c54983d30c9e1a2c56288dd11c6238433090af102e229c48088250ff2207c55b849d15820696195875b2ace06943b680ad0a2e1ccca74864a901b1a2c471881711ba42bc195868115821d6cab388b513320692341c68311ea0b340d4848918ea2be2341c853059a03e40688f8f00221a2c46e88e1206220944068a7b15d252041e9811d1ad22c141ee8682901b3e3c4cd8a9307a62034a404853859a0f4c34588dd2062214c5748c4316f60f7407a919b1b59214e166868b11ba40c41e9899b15b62c84341875b07ba2b3a40fc0872a921c74ad98ecc8d0703d440f8dac859b214c43c80410cfe0b3407c80d10cd2223481188a90a361a0c47087f914ca08347018a48911b0b3407c8853056203445178a0301ee298243cc853145e0b3407c80d111fa214e85f82cc8e5b230448687c4859b21e4020867f004e008c34082cd0afa22a4317c61b0f361cb477242cd804e21e40208a27145e280c0ee82990842214c9dd93c501b618bc3348829244a29a41668199149121e644688c7004e21e2463c027145d2316501928314c922360138a18910728ac4e34879986e289a43bcbb918be2be2438d19b103f039c0718b20891f123c41d47f18e120eea1d4d40d2a790b060f384312a8a3dbc1d482c0872f0394083839704150a7652a829d179d0c8e5f98bcf06462d523c0c72b0c951dce84c93750049083e869820e8e93269c5d3873f825204c45574739a1a64962327c669222e193c3c7920f28b91cc64408a188e5b)))) (q (q (ReplayFast.packedGroup 6 0x79421882a3056e408481190d5222600542c981f70c95090e0a8824326d632ec309861723222fcc3cd917717ce0a6625c8fd48487054402b82430292184c09e8201272e093620284070499090e0a88243080a101c33b805708964c1432f85cd03ca571c12c83e1284e0edc9a385930fa624d4325424382a245dc3cd8057048619dc32f85cd2596118c0a2813904b20f84a13859303f6028c73980d3004a459482780e123222f9c74a8bf2848719dc121424d889609641f09043076e40440ec89310fa6233418e4211880e101421d83e126aa084418f945a8423112c12c83e1076a0edc0b287d315c20842121c44b0cbe17340f2843105460adc810902321aa118c88980150b2607ec0fbd2a52c51054602b93730305015e02b81f702a24e045b8415183ee15b40fb85cd02a207dc9c0805717562be433880e3282220ec40b82432046464a121d3811766090c5a093591771090e9c08af901c640840569614848300445fe41f780ae078e0088bc3034b00443aa41678cbe19e45ba8f8708c5015e02b81a5100e4c140b38b7b17061eac20d83c3013b10dc199845b110a02748de41a58022059c5ca4189a04615da0b3c05702ce17340a8d1bd02fa1154922865f0cf20794a61945f272e029c325936302a2164a0b3c05702ce004420d845706aa52fc8de8be3179a05943d588d710ea22244874183802225f20b3c057002252fc8de924517fa2f8c0b281830d9a10f41a083c70f560e7c60d8873121608320b1c01101ca038c5c641358caa4d4202bc13500ae2ba4338841b183e40d209ac057083604d4194806102c619dc0a58885110e222c444885d215e215448087f902ce2c8c86a861315b60a641618b1b18ee27145904167841a03e4590416380ae106c1948061282240c44429572826b004459481218ce2543207cc66f0eb6039c1a981f70eda0be43b782a10ae21d64365874100ce23dc12a405780ae048400890a90cca48d409c893103fe408c624842b0b9a07942b680f9172a0f7c963818904be509c1dd85930fa61f5432580f5182e39cc8ae41218022015c1aa8bfd16222e0c07190231d020cf4090861301ea3732090d1770f36373a07cc011189215b45948b9518362f8c071816280af0d5402b80f90022312407a856d165215e43e8879b183e378207ccb1117062fb460f801117fa197c3378ba303ee2d5445b843121aa23042318bf722ee0474606405780222fcc2b68c16808301dcba740278c3637fa011c0e517ad0086425849a80230104008802308a6533c010802700ae03e4151842d0d0204d40f3946d024104d602b86810fd20044010804100460a8c216845306360cd45698c3d22722854173831282431fa4a6688ed01b103dea3680b7885a08e48e391152abd009e21683db06e214a41a3925b268e090a008c027016e03dc008802722fe02dc57186690d12237c471882b102e048409a924501b62a8c4a68ced2e1104d60908011004e45fc5718669008202dc34488e31202237c41582ed00ae1a0455183332ca202d465292450ea2036c18483110fd21dbca9c972d1e361c6448e41218242004457c41218022009c05b92dd1545037e5d994fd1545009e06f8027002202dc4aa812081bf0104008813520462be484580de826b408c05b843b00222ecc32887d9177103de0138011066604d407b93bd13c6287209ac9e313ed03de4f18a38816f004402b8baa808302dc4aa801111ea02dc21c804101ee193409a8333004e2b8c33481a52cca0f2c1628b04826b010457c40f7802202dc34588f501ee2b8c46e9031282103de3368023004e216450e40b7802223d40208057016e13e463a8aec816f059c09a801111ea010402b81e30c9a02dc07b8b0883c704d432980111bce23d20b3c01100ae0b3c5718027146504d609a8057156600448118166826b004402088f50912015c09a83a315c61a2c46e9031215e50441748b0903ee2c1a0d2d11114f505e62039174828352a458841358a6603e4013409b8876260a030c43b02f100461fd806107a6026c0f2801100ae1a0409a867b034a2c440f194cd18ae1e8c5e780f916aa1a2c46f88e110d620943fc933b0f922fdc3c285872b46050429084812e55078e0308057026a06945888b8303c62fdc09883d317e619ac63f8bc511c1078e02b847f01f22fcc3ad8322834b19ec03081a900ae1a0433681a51706114c62b829d0f4626420d2c0570d8504d603083d30022026c33281e50352015c3408bfb0cd2193c5fb81350cfe2fcc0d28b830d16533446e88e10f46232441287f902821f24a4087850fd6192c2bf858b0bb217540b284b905d626045f380c91d4a522487d957f1949069602b80110cfe2fec334866503ca2fcc34588dd11c642bc464881712020afc5f3849d034904d602b806117f62c440b7805716220bf45f9409b80c2026c1e7894c8137018402b85551565018604d806100ae0fec52a406187f6015c07c80d106aa1a040f1967d11ba237c464882b05822e0c030908b299a2fcc55987a3049a1e5c5f6824117ce12e42f58ce302ca18c4241922480c3015c07c80d103c659f446f88c111ba42bc5888061059a2fb45f981df0cd203943ec82fd0a3204d41fe85cf10390b36a408c67023a5c7c5fb406180ae03e45888061058203440f1967d11be20ac1aa8ab3049a1e5c5f6824117ce) (q (ReplayFast.packedGroup 6 0x30c20287728273060c02b80d10cbe0b0409ac097006501f63e982ad11dd00ce02b80d1030600cc15b807d0c1a19d432f937d026a31dc07a8453027245dc19981450f36240c1e08461110a40c40a48af908c2221481894f1177105263c78b2329e2304209cc18300ae034401982b70f3604e20a2d28928124634b78413980ae03443068ee4826b015c0688183048600ce0c1807d00ae034433a904f0cbe03d422981e5006608440c590f12de616342f987e50eba40a2019c18300fa0234b0d805701a219d4827915716ea183432f937d02921e6c0f28033031606f4878864704c500ce0c1807d011a586c02b80d10cea413c8ab865f28e21064306937d02921e6c26a81a903ae0f0409a803325a64f9c442903129e22c5c60840338e9a0a7413b8d0d1cda360c0198ef2826b1e6c046874d22ee07dc77940b18ce6306203ec05701a2060c306813503fe04e40bc818b03ae01f414296ce80fb015c06881830c1a04d40ff813902f2062c0eb8675209e0adc3cd865f0d424df404696cf04d60cf403e8ee50162114c32f81e50fa617bc18e8e73040104f63068320826b060c02b80d10cbe4df42bb81830cbe015c068937d0c1a19d409e81490f3608440c68145078209cc0de8b7508c60a140568403080e0c4c0a8813524ad051602b80d1027a08440c681830c1a19d432f937d09de023435081d9028a42640fc92cb080e02ac29191db0e4223ba0fcc74d03ca07e473980a12de62bfc2c687db055a40a2108c1830cbe015c068937d09de023430686750d421d342fd85ff0c8a16343e987d70f6e08449659731205104f60c1813d00ae0344121c65f0581084602b80d10cea183404681d1028a07940fc8242827b060c02b80d10c1a19d432f937d027a05243cd821116ea06f44814263858643a20a4c1490b0e4b0419784e70bf108460f2805701a202340c1860d0cbe4df433a86a1027a08440c6879b04c6114c52d82c503b24dfc3e98ee5057e1d347158ff718aa3c42162c65f00ae03449be808d03ca05140fc8e7315fd098e0f2805701a202340c1860d0cbe4df433a813d042206340c5833d052a06f423190df051e100c13187e48423013c02385111ce617c4b79413d8306015c068860d0cea197c3508139011a07440eb8145058a4b2c2018407058e08449bf8025027a191405542c7867a3352162c05701a2060c30681d1028a19d409c808d03ca07e406980a1058a3f94229833d2d9d0b160c1805701a2183482642c38f0a236c4838ffc858315dc9be42bf8f7a00aa15bc14929a64e5c30492c10b2207fc0e8922d018642620bcc665126200940bc82028543028c069429d9a1a3a5c0808d828533151c956424d9a7e59647eb4243acc6034c0508fe4827b19ec3154139827206040e8408d8b520234151818300ae034433a865f0c1a0adc811937d0862015c068818b002a0794229813d1fc908460c584c7207106163e18f38811b10c40c1865f00ae034430682b7031600540098f6f20464df4402857701ea023484386c504d65b3a09ac13508361e3c5c88b231822026ca0d41518f3645dc1748dbc827b1edc8678576813b106c0c2405d8022017202bc01100ae4e043aa405782a215b404e813d204608448c5805681df185c077405780ae3d9404e8af90ce2419c5dc4211813a2eaa09ec211027a02743a689dd0aee3b52108c151204202b402b85ad013a04d45d5413d827a054430b8210826b2ee457c83330269084604e89dd127d04f60a886170cbe015c2e691650cbe10c4231902103ca19dc8e7813d02324d843258e8b1c7104f60f28431239e114c33b82b7002a435481082a30c2e197c09e9113074e164c9d0420d8cf23192100c407259507de5aa873d17d904f615b90211ede030400a8092826b10eca1940e181ca169a04ec09d0ada054204ec15101c204d404e865f0c2645940fb809b272e02b4100841902920f4409e8b0506660d043d58137110a222443987f9073e0b740b2836d162907de0a8939721aa184c0a480570b9a3d94b8995a70d8e15dc8d186850092499c2e389b9271d04f61e8867127ce284444581650666205c3fe413582a2197c04e861322ca4e5c86a814901c2015c2e68bcf16aa1eac09a8b111eca5c4cad386c70e9a2fb42bb91a30d0a012439e92670b8e37cc77a4135878e0d042469326813b0544070879b026a106c1e8813d03ee2f7459187ab013907de3c7858100ae0ccc0fb820d160a2d2c7b28bd50e9a2f6c82980bd0caa19bc28c8ccb19924a5a106c20d263204da0fbc41b0cbe16b42188b0508c604740c2413d883619c409e82c717b904f633883d1092e0ccc60c8bda826b015c5e78bf7041a125c4868b11115a422c7b28b5517da2fcc05e873d026903860a8805701c20524309813d04024e5c126936a81c3173402b815104860f440fb841b260a1e6c150832d01c24dac65d86170f4646441088b2316422c543c78298842319c421d8c19077e3002070c0e10486054498283d10f36084414e8b228423090c02b83d1083619c410840e182a24c1412185cd00ae0f440fb879b054219dc32f92cb08c602b408e8139057e2c8c3c78757218a2c6c1f0904f1262038458a9303164212e47bb42bf8486015c1e8841b0ce240d450880db02ca112c12c83251042262a150c3d116d20a763c783e11d5507de33b844b0cbe) (ReplayFast.packedGroup 6 0x1afc12890d70f621aca128c72b075a0b0451885790cea094434c8e910d650b0607586ba84a315e43058ee883ef58a412c8335029a07da0a3d62904b20cd40a6814703ef4b0ca0782e504fe1afa0a3c9512c520cd40a6814104b201b415f8099028e10c41518ad318d2067e3b58158828f03ac4a78578813358a40a6833504b201b415f8951013203ac9b34099829a0cd412c82ed071e02640a3828904fa3b4c6bd8e651d1a39ec95486f7170a09420a3c09907c20964b148335029a050421482a315a625440a3823d080a1d74359876b0c6a435c038819f18ae46640fb42bf847602540a3409984b20534b14833501324b0c35f424386fa3aba04cc259066a58a4146823d0d7d01b619a814d2c520afc0a69629066a0504160895104b201b416d8cc5051e0a341f0809880db0534b14833504b20b9411e8243066a05342bb82c10546112c805806d01310b062bb89512c52053419a823b05ca09642fa86db0dca1b8c959828f007e37f49388e6525c63b620a3c14705c90afe38192c30e450af68be8e50856f03ac4a7424387c21afa119c611254d08be68881ab1c1107de3cd8782829b053422584310546079488983352c52254435983ab227208f40bb86db198905e633b86a5057a1a8a0a6c2b112a258a40a68429085a0b7c16c833504b20624147828b02f20f0405680db066620620bccab304824514022804907c20624204872b04b205e41c786770eba1acc31a81f70cb6570a0fbc74922ee1e6c1218e0f1c6233cc7058e330da21bfca15417980224514022804907c2124c0c48721256615dc0bc4189813e58320bccbab045e2f9a0a6c3352c52254412c82a3013e5c74b1091452c1a1e2c11d81478bea1b6c1474141854632b457740c197e600440a38be701822fec5888bfd0972039433b81412e1a1d443ad8b83046638e434d93031d89050658880c117f6051c5f380e5097219c445b88b9117a20ac85587f9107e581ca0894470416050452a8b8307da059402b8ab30e3a0f8412c83252c5a1e8c5d58ecd0baa1f14312835b03e5051e0088b1101822fec3388bfd0ae62fb45f98a3501ca2e0c0a3930904661a6c0c48a5502de390c5188db4828f22dc45e882b107e581ca238a5507da015c29e8ab2818300445888bfd029a2f9c2b98bed17e628d4072867317060304119912326122f3c45e883f2b3903060088b1117fa2fcc072857317da182c34c818914aa051c55980c116aa1d340fb80bd1b7210446c040c180222c445f98a351706114c5fe860b054610c48108463018e03045f48025098e05e421f8bcf0f6e47642ff4179815a19cc0729447286620ec18f87fb1c95051e0088bfd17e619cc072857317da182c32c80bb02f207d40a383ed09f6123ca23418980222ff416181890cb22aca0c4c01117fa0b0c55980bb02f21e5caa98bab023a37aa0a6c4d50aee00445fe8b11057e0624160814d058a1a6c52a80870546135433a8bf301ca0adc18f82cf08a61c7476f82dd1a0e36d43bc90b725850b160088a5515662ff496c8bf706f204ac5f68e09166e05720a6c14d09aa15da0a6c01105822c440c48ab3057e2ff433a8bf301ca19cc10882cd22464adc0448233179e1d743d788ef058a567488a831f106e20ec41587fb166e08f42b78bab05ca189c0a642cd80222c445fe82c117e61c74306818915660afc26a8675059a0c7c59b8bab059e0b743e992ab0afe161c6178bf685bb114c1518e391dd630f4961856a859f00445fe86750ea21d9471c928d1dc10b360088bfd0cea08441628751251638e45e787af0ad656ac88a80ad058f0cd45bc42c5802219cc0728bfd0c1a54e447d9031215e56742b88bcf096e2762160cb1117060cac5f9911f0eb61a9c41d4189857e13540c442bf80222ff41608bf7058a2acc16182bf14a90b160088bfd16aa02e41988bf30ce656ac1cb8811179d0b060088bfd057e295416182c115650b0e32f905900650b065aa8657091a323a15fcb5506622fcc15bc087193a553c5e7881b251624144f6429d9f664b2472c424382ba45dc3cd8e20846700445fe8751099908463d994828403182c33a89b483ff19c40b794e729721efcac841f98f363b620e3cc3f237905e641788b1102e20a4857851926a2039433989250eca15ba0a3c01101762ff40f8955317ee047432d85870c0a170a044c45325690196046805707ce2bd40a380d106924da47b7908e80b733fc72f8e750522016c74e8ea109f644040bc405b8e02016c01684d9038e36b40fc929111262264589889b1012094c8e2884501120bb41c785cd0352019452392031c7907e62938ea10aee141475141c789b21b6402d802d03f212648a18527038e200c420808901f6015411a81a91aea0ac409896631bee011490b41c78e02016c0e341f98e02016c44981c79626226c12980e725dd05e672f8ea70da6087c94d8d75046621040bc8eab0dbe1c8c9f787051d5200ac39287750df505e675190470b6a38720a8c65f26d905260088ac8828b01d49244139932600aa09ad409231900ce02b80d12e2204d4019818300ae034409c865f0c1a161c9cb8af1207e44b209cc05701a2060c306865f006619d4350813903fe051484881490b960a1c13a808b126205e40128b75259603d405281bb0806482c18a41498f36240a0a2c1ff0cbe071c5ba84630116))) (q (ReplayFast.packedGroup 6 0x59ca3494c30a9d065e0cb82050c5a30021e4c5f117fd065e58a82510666114c33b8457032e2adc1ff80332e26446482d80db02ca11844458889102e209452e8107015a417c5ba419784a2081419984530cee107470380b917fe0f3c52e8ca107aa32d41e48885110e222ca3e881918062ec4464882b102e188c31280db03de4894a53815701a246942ec859d17a1055e0f386770c0a568c0c8819702ae2f621e7c251260a2f444889712840b08141e78ab7087b2c5422b825105860ccc52e83d520ea11821e7c205162a41d4ba4420583ce18dc55b8b59040a0f3c8358bb0879f2adc102825108a219e45e88437079625644428873079e4efc88c80d102ca1eac1cf833f1d062ec21e7cab7040a2f4421b83cb2e362564442887304a2114433c83cf01a208445d894cf087a192410e82a517fd10f65d88bff06970a8c741834b15c90f3e5d88e83067e35bc52e436788a2533c741944d1301081622882510cf20d9c98293bf17a24464068894b02ca08121b3c333087a034452e833308a20a8c09483cf194237241e488851112189c31190af104a30041b38bd1037203ec19a973526ad10f612884510cf2084452e8dc9196a19646018bff0c0a161c23f843d0bf617e45e88165160518de12885ad16b118d63b18ed28c5f40147ff87bd200d18ae39e97548c37178430e4353823a4b9448f4325817a2a6a191c0bd157602e45ae431b89120e8a166c6410d410046008831b064a04cc1a9401180220c8c16645f188ae060c21d8a99156e0ccc22b82c307460f542308885206241ca08cc11920ad17ae3f392da8a5f19dc216845506ea46f42978cb10346533ca2f45cf888e19e40f3865d0fce54045db40f7854610b407b45cb8c0a31da2d4c4532695168e6dd86e9044a16ec28f84b089ef13dc6418d6e8b2306b423d421b8cbe2dd4231953d00d2086a1bad1bd00e24912160c16306ea039c16040a98152105a2c7c7850b1b23cc4d2457d835207b409489c883bf10fc0ef887b052e0e6a2b8c1830ad3146c02e452f889a4fdc88c818f21a1146628c852e8ab30a548fb828a8aab1e3c562454382ba1e6c0088e048a671bf490645298e921cfc54b438387c60e0a283c32b06662dfa281d53d24d9016e02d8e9e89f30ccc6b042459ee23dcc26c8d2a8333066412244f58c0a3804430930e864704ac19140bd817602f454444ed87b24ce2074ca0f01d2295a260c745093e45e224cc4f52351125e31c92728927466408284b2891f113c4f4448d88065422119c23321fd12266ff8d070356390a243d19123da1f7a20ac41510c509861e982608907161c33a845511aa4074aa2931301e5117633b840d05460a9c8f792b485930b2431182f685af0834b89809105ad116e2c3858f02bd112e3f3912287ff10bc9658151248a23c48de43efa51248948ff8079243250ea17dc3ff07de308c17d443d871a43b426582a500120872212cfd10ed23f3a210d10523d658fa208cec50d363b3a1edc65b126d06b619c8371035a0ce45748679088e530c0d6833915d2111c19d8411084251a432e86792d4e079c21283db0aba1564838863c87b71a6c2239469220a511485086ad07b5109619c833b082206b457484210cba19e44de4421802e10820d6c33908220cec18f91050ada1d440d68a93171e307c3398486884306b475f8b8888230cec19c8b3087b7197433b844903ce45c4a61959f23f21a8407e855e85c7342c6c080fb1b71086635595a8842b197432541ad952602e45984195832a38640d58d2c832b06bc0d68cee827f431458d4041989e30840d58c52805332f44a18415081200a439982e3283d005e22380170cfa4464020842b027e438c0fe8191247a5514958959f288624aa020c447002e19f488c813f21c6150c403903d066e15e4020900a827f005c4038543018f0de43a69718808300fc01e96b2802f111c0688057032a005c8de8cb12545005e0ca8447085604fc71f82a3002e031c10c821510b61924020413f827e06540688057248a46f403882ff0432068a09fc195088e10ac433813f002f080c00b86372a8904fe208804507b604fc43f43db87b610460ca80d100ae48d445186651ae50f6e0688057008a24a48ad91bc832b46f492280d100ae063c0ca8f430746201c36683db2d66216c8d1861b1ca20f5c1fe43db832a1b340688057100e10ac1fe83db0d81005e0fe82032212005a1fec61b06fa304a10cc4470856079410c8447085618dc5f4923487f70d04094961687b702949fb43c38a06010c25943bf889e1acc9ab43b58f4658fa1d5c80705850e9e20f94ac8023004456143a38022124a1cbc011142d0df600887d086f30044607437580222b9a1b8c01117290db60088b9e86b700445f143538022298a197c01117e90cb60088c1a8653004459f4325802228ea191c01117750c760088ba88637004450042fd802229aa175c01116910b7e0088b6c85bb004456c42db80222d8a16cc01116cd0b3e0088ab0859b004455042c58022305a160c011163d0afe0088b2884a3004460341f7884a30a20a6ce1d208d051e55980bb17d9035e30885c68133143c34d851080db0964b148335029a01b426a8099028e07dc12882e5051e17d4371850709fa3b947338eb501ae37fa128c33500da07dc63489512c52026412c814d057e05042029677047a) (q (ReplayFast.packedGroup 6 0x90485f82de801b0c7c22893bf001a0a8c248820d20665c4c07595a7009e185c25382d702321e6c0178ee48233185c32d8357094a170c0ba85c6809f0c7c22893bf001a0a8c248820d0476024433c9119260a471c027946b21361eec2ac828f0efa1ddca7981bd0cd62bf428985771292583a027c00d08a20c7c106823b2066024433c91192e264c14a1d92612c5e217c14794f3037a36fc84a922f0b8e583c2bb8fdd005f0ccc8bb400d863e41dc1068091001a11449df97132b4e4c1433c83ab03ce0c7c342804f10be00bc30b904f094e18a406a84332016403434c864b02320c3c155943b05a24d8c38f9266805f013cad38451277e1a1410686790b0a00ba027c451277e0834b89930503ce0974188830b287643f43dd95110efe415a017c091051e00bc42f804f29e619022c2c4510cf244649df820d2e264c140f394090e461abca3586dd2876544418785848d831b0475b84d91d8d1b0626d84dd1d611afe6bc84db1afd16162c290568d7714ec29246a7813e44e481e80f28d1719d4ad146898d56133a038c0f501e601c4b5343bb80f60eea341c00909651a0614a8c510ab119b638c87a90f9519ae1388273048d19a6491940d1dcd194e3cd8d0c89a3134411646518c4e188cae2464f848e3f843278f551fae1da47ec87d31fbe1ef40008fdc8c9f1f4c141910c8c9b15cc8924225a48e2bf438582248c9310a49634647a37a03648e192450c6e1e02321d35d0fc5124e06a84928c833b7c76284d71d6918ee31c916725aa5c12304c43d1b61104e209944689c7196cb6544d58a1e3f9a166c63b059909a633a8269261d12fe26a84be81d3138c07444e589ca03a226ec4dd01d1020e04180e889b7136c07444d989b203a226bc4d701d10b9e19a82e68be318242f84491a1d6124231ec017057d0b5e1f382d68bb3005c0c145338546296a1dac3b5134d13fe27f85d8800b4eac002445787c6115a1c1c42707050fee21183fa856f0adcb8943ef80be14ca09dc4ef07dd005600a813a8c6f17cc5c943c38dbe0f0a108c67b04210b9e22982e689d700242754629814e4b7a30cd1a92cfe09322fdc01513a1168e491917c84d3196c33a82690b0e40ec38885c321da00242d145f18b0e1e9c8d581810b0517ae038939a827304e472145d98746184c18145cb854610a422284168abb197417296bd0ab916fe39e93708b3b276c325454f8a22091c2b985be810f021c07445438a76568a249c74d132a04fc6c0436fa2a2124a164cf37059234aa192c36f064914be0ec8e51074514a67d885128a2b5bc4074451381d21c8c2658fa68637074418d450f8e3a03a2122c24501d10936126851501d113d676a8ed30ed23a32092c0e9024a3b0225cc6e505a9124685d9205062510f625c80e8879f0b14734837087930df42a143b5835214a21afc12902562cf21a9c67929e6452a170c3cd15490b260808d8e84a33be401242478a26521c074422d8a1e3e6c074422b9f4e03a2102c49101d1059e0539078800b001401940e981d2059c5f341dfab3e14ba0e3cab52ab505e6a12878882cf09440bc81c702ce15dc8cc41c784a2077c06896a702ca08ac0e38ab714ba08145d883d3076a0b22102c25103be111c3f3935e82f308140ef844702f208ac0e38ab714ba300c123944316b10816128822b038e1e6c1a9815d0791077e2a78205162a05e412881c7156e0f3c21191bf2bd604a41e986290cb2300c0f78bff015a07dc5ac84290b3a2e1c22283370546257c66382e1045a529419f835f10d221bc0ef882717a210f4406867521d613d22cec54f02f2071c55b83cf237e188c3138b1501c6534441d87fb2b8a30021e7cbb1040b081458a81790456071c55b8a5d1806556c095824707e20fb45ac83cf17a230b43398c00879f09443f391fb170e186418f957b180108161e782050ffd0f3e12887e717a22c5411592d9127603420bcc1790a9e20a48188b151802094433991212c0e2f442258c0482f30f3c41482512d4e1f9cb1f859d02f217b42bb86a482f31f9c115857702f1167688287512c7e1e8c3f3917101b65a9c0b2867918ee17b40689159175a109c3ff85ce8a9f08ac52e4457867608e4b4a43cf879e20b4412843d84a208ac0e38ab714ba3014801816502de5a9c58a43cf84a21f9c1aa83cf0456071c0ae825106a638221e7d2d904a10f264e58e0485f702ecb00422b84564de411582050bd61e6c4e58f0084570174102c7e704a1071e0e3856d04a1071e0748be6832f161c9004121906a3a6a074c333040a10e4074906908be2214445885d215e21cc480812114ba065c0688c0107aa10e43ad80f901ce0bec6b74197866603a455b812114ba32d46018205087241a422f8887105614f45ff825102cf19dc2e54121840a10e40748ab720d20ccc22f8887105614f4128812118f22ffa090c20508720ccc074906908be2214439885d04a21834068816702422c520b3c2510cee115498294f317a20f2c514869b1d4103a612880e9087a5bdc9c8922681d3115c12882c3040a065c19981c702ce03a422b8251032e0ccc0e38167040a0f5423088852062408c58a966d16b203440718d0f04561d449458bd082cf408c0b3833d079d071e22b8251032e0ccc1e48b15248a071c19e8e9b0d363a321e7c69b1d3508160cb8b8682cf079433b865d08aa) (ReplayFast.packedGroup 6 0x4f6c48a80e10eee1e4ca1d8a3d0bf6492494f83d1133e0cd479b40e18cfe115439487272812142ca1d40c9893a18443998573083e197433f81e70c9619342c480ad03de04742e386e30e4e50ec242850b191a1c5c03f8e6f1309028617e80d10192321453080a1087a1042064c3a305fa197433f845503ce03448c780c928d22f7c83f86870c95032633f82fd0746463c53285810ae646f40b2924508aa55143428a610cde31bc6358e8d1d860c24a1d8ed70f46158c83088cb11a220744478657237a0594922867f08aa551400783a30306280c61f83ff144e462451e868514c2215c1e8814b026e19bc1fb8a2f14920adc07580c9245a22bc08e803f14ca16043c7836310d221ac464890d0bae1f3421e87170ae63162007ca6105fa003c068866f02b25a9c14e400f85fa0564b5387e7220a03440078a0501ca5194b53800f140a03941638c711db628740708a1e858f03d450d832b1ba10a76198856d220a280c50c87510172273a0acc0d102b22982132c1a11962111c33c945e82b30bf40ac84e1074508f632e96d082b310f40b28159047a1f9c30f423d853a1f9c2bd4159887a4b2476740b7866e111415184290d6230f4132400f8746197433b86a30ae6003c2a685390e8a1d0c4418677099a02243af82d1066a59da007c8830746197433b86a10112464405b86a31d9e322400780d1034210f41858e4c801f5014229800f0bc25bcc29d82c6816f19dc1d1865d0d461a848918535197618743d880b70a8e230c25496770d6650845158c4c816f32ec3d886770a6a448c8f680d1016e1acc51580f50c12298205bccbb0f621ed41d186770a6a448c8f680d1071e408c36491dd05da02dc4a88259047a1dac53083352c1e5a8c0ac843d0052411c6fd8d031d9639e4731835d0bd10c3e29b85bc8617290c0bd8a1285b3100c8eb42cf86fa3bea155d59f0af90a9607a82c11b3d09fea0195d284bb0ccc1988a20848316ec85841218242074a10ace1d04c508365118ee482cf00ac75187c11dbd048681d965b15f9005600a8617024206940b383330639059e00a86170c2a183c02b812101a20ccc1678b57065d048600a860f00ae185430b90bf01a20cc416c8a89034a2d5c1944015802a048485f833105bd015e02b80d08243165c00a41199f463ef426c8d4880e7028c35d40359da6137475940298d82059a00ac029063e00d41f38015041a3a0411c8680802b060c3068119023600d41f382c30c2600a418f81210d36402cac6814d2a26027c8b680151bda01cc0124121a56a02243ef840b1d021c0c82383a4823751ac84d4119806a0f9c0c182c30c1a184c014800d063e4cac08c8e80806b060c30680d10586184c014800d063e048410680350236046608c900b2b1a0854a3a8e9882331a6c044946b2322090414c8119096509063608d10842b402cac6940d2946134208dc31f0052060c30982c30c1a0344090820d0236060c30982c30c1a0344090867708a65022106c3e104b24f8423387050e0625b2090c333024100d619981830c1a03441618613006a0486195850716de2d5c0ba4035830618343098035238e046e823872328d600bc044869b1db100d60c182c30c1a184c014800d063e08344d481210cee471c9c2811b011200d43ae86950aee51ac01782d10a723bca106c69b2b1a341476990f509b6051476141d186fa194a0e4cdb109b636da0b3cd011a12135c681411b8cee402cac686a30cba417201ac089006a133208cd61b19a9040675e8ecb09ae3bb2014c183023200a434d860d01a2184c0e681c3001a5b047678dc1063e0ccc21e82e917de2c246c6858108fa24ca050c43d1d8500a618f81192256184c0e681c900523a040e880a1054a0c7c0b3811b020218048134167850208e40b341d19d0202440458025002a046c14081678f36550208dc79b020100a6045831f005244ac161860d0c2602440e681c30392363422981d10626099c080879b02ce1914051811b0049074615482a3019d059e22986770f364aec04486970c9644bc2c994cf243904061c4810082331834309808b039a0724006831f01ea059c01480f121e244e43b582a9063e19dc08c8ad303a2192c2c986af0d6e41c439184f483a31a5c32e84cd0e9a1d7c4c384f482cf003404586130c1a03d434a869b0d1e114c95a90f1204a1dac74241198f3604060178ed8801b013c9828679001a0c7c22a91bd1212530c0b38119037604020b3c4550cf2185c37994f30ddd0466006804f08aa19e4a6181192c3a040668381011af904660068119063e013c740816703ce491433c845528be029c32d864b0b120e84a618ad3260a24240ec9011041a0a04b1b890282cf0034027867902320c7c740845529864c1448481d12022059c106c28d1b7e0b920b3c00d0232013c18f8e810756059c0e8901103b246f461d82810a9619020e8d2450cf21154a2f80a70756059c8de8c3b298605f40f3961d2016074411e827f2d7a144429482150aed074622a86792c3a4c14484828f05ca1b6c6df924f209e50ecadc874682cf19e40f3860d277e061c9e0959f148e100c206820d07ce059c0b081d110fa23fa0b3c65b0b0e4c3c0b3864a841b4efc20693c1030e183433c958706fe075c01286a7012e029c569863b252a03b20bac32b151904662cb804e801b0034027c3310666))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c2b044398e4203e410291dd23221f74b3f4205840a15ea07cc28505121b7c39083530d3603e2219c03b0936224c44c8b130fee093c11a8f1906ba38321a9c7210af5081634d9191011105de16c81768027149c139828505121b8436d87210aee399410282b1236a4b0c02a8841162610cc21c8013081a4774229817700da10a4216843105b20facb8e83532271004e35686ab2cfe43b433a80130a4a177c34f44398d5a1aac7aa8d2709b23d1cb3f90ed2d6e177a219c72105120a1410292c30a4e15dc355865f0cb65c74876847d0e42149c2bb86dd0dbe0a24355828525865c7487683670dc23994158805510822c4c13986db081a47740bb842d05b2095c017440d881a34d468f926f1a89103626c838b1c3e3c92102c6e10a4e15dc73286df0db61b7435584330a56149c2bb82050872103406a8467057611f669384d91e8d119e293857716ca2da44e180d100ae10f41d180871a6910e61c690ed165e336a219cf591a8610441c680ff1bb910467db84d91a85103666784d91b25100e68284d91d850c2e1858d4e87f31f7c04491dc87ef3c3c26c8d1a8777038434d86408773143c76f42b58d560ad400990ec87573dc469584dd1ef50e962878ed2873f3a841428ed2871713647dc437fa01259b21b3cfbb1a8e13647d04363877a0eea1afcb650e7a30221a5d1ed26061f92197c55515450c9e6888ec1063b136476740a98152192a185c4d91f850b4624c80e085973994b3a803b1a5d0b1e83882190f76339215ac6ad0952149214eca890e7a2af2134c6430fc108762878ef0806b00d46824213825604c453741f7958a04a40facbbd02562a8a0efc35f151105e6b8791ff0d71056609481e282af021c0db40cb87d23a22000c67f08aa0004a6181832db65c4405081e3000219fc22a9545248a1a9c01e80cb0092530c10891bd11e2027c2ec81e70792161c0bc95b7190a411c01440018002060a0a5c57b1d410006b8885d9237a19fc22a954500ba079c0d2815902961984ad1852128d212040ab93a70af6402c8f28c63216a2674000943a82b346f40c893c92e22491402e81e7035a11bc1768213056a06620abd7110bb219fc22a81e705da060c0d681572b4640ac0a541578a3e0bb4b888455035a40ac17681ad207a12849e485d903ce052cad695b70c0e0fe402585cb122a0ae416f414b8f3600440ae837d1c0904ee61d89bf0d0904de94288f10b8d04d61d689ac81f33d147a984d91a5103867618eb309ae3b4a064cd4b09b23efa050c0c9147a0e8c17e865d0142038428780f914ca1e6c3c78135026e47e47f38a5506663d741e882851f0104de34d8a8a826b032451e867f08aa35947fd8fdd149204ec09a83c71f8e3ea47c484d90512354a07cc0a101c2143c0648a3d05fa19fc0f383a30c0a161cad1848308fe14845018a490902108c1a083c71386431c3c28109023a17ec87683630bf221ac3d1890d0f8d038617e82010745032606480a1801e295419980a08193032451382fd07fe280c0f383a3077229240708a550796372c443882b197207dc532811d0c0a161c0ab95b504d103863f3823d084e173a064c2fd01920ee452483a3085a038452a83cb07fe280c20f845503ce0ccc09b95e90c1615cc445890101f250ec3a8876f02961c5c3de910d0c9e3f74262836b20c5052e17e83a30ae6182c7ef40f981f203241dc8a4907460bf421680e114aa0f2c1ff8a03083e57a4443882b110a21cc85781370ae610dc32e867f08aa1e8c3d987af0ad64454260849f015a0314065855714c207d410e83670a2e188c06d95c5145d04de06483b914920e8c17e842d01c229541e583ff1406107caf4888b120222144398333086e19fc287876f0ea250ec3d187b314c2403c517834b06cd03e606483b914920e8c17e842d01c229541e583ff140619fc8e180d90f461d444ac83331116222448087f901f2076c287876e81f3182c28787ca81c31f9c2e7823c8193079c0648a4920d628bc11c82fd07fe280c07c8a690b02003c52a841f085a0c9c77783c1026e2982064c2fd07fe280c07c865714d216040078a55083e11540f383cb0f5625644428887119220ac0f980e1023a28bc1938a610cde052c2ea80c9087903e653282fd07fe280c0078a55083e29a422a81e7074603dc5178439064e258c442888b14c22174857890101f229a43d5800f14aa0e8c22a81e701ee28bc1938a610cde0bf41ff8a03083e258c443882b110a23240ac811d03e607bc31280ad0baa10f40648c1c82b329a43d5800f14aa0f2c1d1845503ce03dc517843904720bf41ff8a03083e10b41938963134622143c2887307160cfc1cf816503be48920a5c2fd07fe280c23088890ff2221c415841f0cae07d4056813713aa30e209bc1e708aa11840708a2f0872222c4808885215e217407c40e181ee0e8a064c00f14aa107c530866f08aa079c1d187330192299432b8b57147a038465c81f3144e047409b8461111624043b6875b01ee28ba09bc3c107960b2c1148a4881c320a441588c9110e258cb548461145e29241e08adf068e330c3d1934e81931ccc0f68a610cde0e8c17e865d001e295433f81e701c2192c32680c90afe02b4414882f1056232440b8901110e041c4c2876d08c2159c3e085d481c30e8c17e8611093a15cc32e800f14aa191428f96972b6a) (ReplayFast.packedGroup 6 0x1b7c36e86ad002a1a6c106802b1a0e361463980fb09b235f476280730bde59fa00ac6dd0db61c842bd8039248a21c40e5869b000609242bb80130dc21b7c14383171e7205dc3ed95af0626524415489650586024406792850af6259416187d30d3600541c98f6a83971c842bd87e7007103e6053809f0abd00e60018039050e3a6a062c1c312464a1a01cc7210af60fe436f857b0aee1974b6386a12322008e688831d1b0900767d48fc709b2354a00acb0501ca008c5538b4517360e1c5e440038492004c18f8003003a11ec39096c70af61b6c36e801d00261b8418f828b0aee197435080151b8201a4b518a5128061254281821b0ec10076390857b0d3636d400986e1063e0a2c390857b0aee197436f86db00d200b40068abf0e42004c370831f051601a436d86df0aee15ec32e802d001a4794a9e922d0d261a6c36e801d12d2114c88c825d2b3604dc15c8495005e077c716402da27243c42af401d8e4215ec2bb865d0db61ab4961960f018a01cc12891388007092400e833101b61aac39080130dc20c7c14584cf0db600b401c91dd02ee0b64001833316a900e637086df0eca3f4c7d78fab1e2500b612480130dc20c7c14587210af61b7434d820d0056036c18f87d70fce49143e9903706660ba200ec6ab0e42092400986e1063e0a2c26786df0db60cc475c8ec92d7639aa009c6db05120074009802d01fe342a016c013005a00e400e827305121b840e580f919f233ecb7f8b850d561abc0f082ef0dfe0e3c424802a8397004c016801d04e61b840e58e671cfa5bfc420876516260d4c77141cb81f20a246aa40f9802603fc00e4013802600e49448db5002600e40e59289003a09cc07c8da883974a2436d8db881f31d9401c8721252603e40168013251200743709191040a47746e18da31bd20aec4c740f9805a004c01c9289003a09cc14486e10db61b7439086ab19b2335c66f8ce12dfe21044238b13112e43b407c80530daa46cc669821f040a3372016c01300724a2436f8daf0616072c00e82730dc21b7c36d8eb91cc239dc01696b90eca210475d8b1306a71f4c1bb81e086170a2436f8d0083971b7c760403983961b7c01c8eb083971b7c144803903960c2c390801324f634c20e5c1cb00721b7c36d8eb883970074390830b0dbe1b84009803903960d4c93d8f0886a700b4b5c884116260cac94c430b80720a2436f8d331f2e1b6c36f80391f5a00e437086df1e161c8436f801d002600e40e5802d2d72210458992991c3e0bb48ee8fae839709cc791827324f63c8201cc03903961c8426c801324f63b3a0e5c7210072136400e827305121b8436d830b1e4e3c34b7f805910822c4c70f8fc51f9647743e982ed2bf23f2201cc289007234dc14480390026072c34d8d3c83970d4c0094039802609cc144872100720d74690857b051209cc009869b1a4900e644988410072004c00e82890dc21b6c39086ad0d9203e41fb803b2dfe08d4940849b1a9e0d5466885950396362c0ae9343008a01cc30e86210cbe0094347925c87ef0a2468b857b0d3634721aec6e105120074033803916264a648d982ed23ba346410fc03b0026007414486db0e421b248ee8d511ab2072cb7f8847112e03e424d85950c421a6c6af4039803a09cc14486e10db61b74390835d0072087c1fb8d3b1a46356cb5c879110822c4c94c91b305da47746ae435d99d633a46738cef00ce00ecb5c884116264a648d982ed23ba33c210fc21f0b32004c00e82890dc21b6c3908d151a720d7415d926b2291087e2cc8039003a09cc14486e10d9203e424d889311322c4c3fb8c311a26019c94c91b305da477468c40f98e4249ac009402180ce130a009c01d04e60a2437086df0db61c8473282cb01f21044b5c88411626103439086df051209cc00e86e11cca10e401080f90dba0d9c16586db08225ae44208b13043e211c44b84d91c46166436a80130a4e013c04383a2843f34bc78f8f931c3e4a6410f8f9e88731b8414486df0596399400e82730db61c8469f80831e523f64b5c88411626387c7ed92b31bb6078437f8fdf0fa63f82041cf991a7e13647d94021839603e4010808280271b84732801d05121b7c16587210db61044b5c8847112e1b24009849a81071b84732801d05121b7c16587210db61044b5c88411626020c1d1441188223e72041c01d04e60a2436f8721081a1c8414486df003a09cc04184671c3e0e2c8ee82ed04a61bfc21c8118804303e40e586e105121b7c1658e65003a09cc36d87210d92156c02280210c42187424092410bda043c8ad80a3023200948f8835507c6014c11a8e8110820bb4589840d2bf2119a010c5270d92165401084670916213470f838b23ba0bb494c8fb71f26429cb5c448b912a210c24d96b91f3900863648d2f00421032240c27301f20a2436d86df15ba179c0e586e10596399400e87210c3a180c2408d4309161032240ceb3082213643b28fb90fa63efa233cf1f09b23c9221cce1f071647743e982ed25323efa1c5c38b1f3d10366978d351a3e103494c821f85da477207cc289050a1c84355838d2b190076139828505121b8436f86db0dba1c843648e5d01f23cfc7ae8f551e2e349c23e84f31c9e3d6479f821f23223d7c3ba86ff131e007439b86a881f303e41428e8e81f31c8407c967f2322179410291dd0872)) (q (ReplayFast.packedGroup 6 0x38140d58e49233a454c97985cb22ad03c62b681a5002e4d0c6c580f0832710ac46c856d034a493400b81930ed6057a0c9d24d00ee15b403f86070d9a16e42db8075049e15ec1b340c38856580c10240778ada01fc215801700ee030c0c981a92c060f742d88e510462066c11381a50b664d0a0c9c0770ada01fc10f82fc818701dc2b6807f0856064c10f83a32152236406191d9188205e402e419380ee15b400b8c41047e08c40c9819b1e860944063c3790e9a07a46dc40778ada005c03b81df217e031a0efc07f0746021c2bc81df04a21dac07a957125d60cdc71f80b7201644e4263920a84a315e403f958d0af20cdc1608db283bf15e40ef81e906723cf20efc07f20162cbc89c825c80ef15b403f842b002e408c854924d11b21c3c12990db00ee01e4139845b03be08fc1289399051e37cc00c41df8856094c811870f249a005c13990db00ee42a405688d90ada01fc9c4831f035a0afc22081de84e715b40d242538e1e09cc1f1825284e715b411882fc84bf1124b9e42538e1e10ac46c924d215215b400b823f04a5097603f96ce84a7030c128879b05ea094c263824884a7007c3cd425188b601fc12792570ed6057cb4985471db1093e1be95ad0493021c17e423f88e20172118cea3035e390a10fc05707be474a102c01701e907a60d680e3057d0786854924d11b2030c087915b004a062c02b410180ae19ec8de81a50f360df46de9619032a42a425d8f43019201d498a8ed924ca04020cac74d06f23bca0bcc33b0c7a05e417e81ad08820c7c0ca90a9015a077ea1982ed079e0b6a0cac74d06f239141ad4179835a18f4071833b237a11c4176846f08d20bf40d281cb02de03440bc931b2516097c5c08f430e9a0de40ca8db90b662c2a0e5c1ad05da0a9202fc05f05a505de30789b6800b00143078097064104f60f581e9004903b6963847b04da0d32002c0050af605da002d12302ee063433a860d0d3204f41f0854928624c3cb82803f0bb619140768005053219040acc3e1000605620bcc26d263505de1d2801d2515056609b87f10e4504de001909a81f357348f340c98006321a054c0bd16b602e455c408d815a02e4854814880f706841cb861f1c85009e9c0808c8023060c1ee8571002e0524008847f297e003c0f1867f280e46f41e981a50556078a008c183297e069400b815d00224f2401340738836208c412886b11124d4a033c59909c9018e21e8fc080b301ec0bc405581521672029c42707c6510c11c96670c02004a01cc1590291008e32e9214803b1c0c00ac0030e45004e19d92f48007000c36f8721003a46bc13a86db082209bc0398015002604643e98765004500b62018eb280470e2c6a2401380061b7436f8721003a46bc13a836700261efc122401d802a1b840018e6500261b7c36d86dd0e421aac00e8f7d1f3a3fb4795803b251e21045898023099e0e346a18ddd23a205dc3e98ef48047004c00186db003a3df436e8fed0dc2399436f8f9d00764a3c4208b131e561c842088fb7050e019c94c81cb2366015200ec0150006004c37086df0dba1c84064802d23ba1f4c1768053003a008c01c401d9e6e3dc47b982870039008e02c8063050e008c08c884107261bfca4a40638f7e3d7a02ccf5d050e0d9a029c02d23ba0bb400a87d30dc2000c73280130dbe1b7439086ab0d92133cb3f90ed25260b2c2e68053026e018c426884f1086234c11a80591f02394c7c186ff0eea0e643d64063849e094c37f8f830722396a016c0c90dc2000c73280130dbe1b7439086ab0d9200b4267838d25260b2c03180f902ee374c6ef96fb1b4103e678e8f2f1e52464407c417787de35147bf91d11fe246447ed4063909a210c11a80591f023c747bf8dd31ca61c9417980631ef246447c1405986b23b62016c6e11cca004c36f86db0dba1c8402c884d1086008c143802d1e7d016600986df0e42072c143817700b209120bbc4671a3d016604181df1a6a3ee402c91d10dfa095408c927d071e05dc72b41df8106019c47391c5217a0e3c08c946b0bda33dc26c8e5483973cdc78b8f4700ce239c8e28f55217a393c1c78f5f02ef17b4a3541379e3a3cbc07cc7bf1e61032636486dd0db61b7c00980030dc2399418f82bb0192210458986ab0e420a2c267801501f20bc43b28fb925323cb207cd1dd0fa60bb473d92991f7a3dcc3df8fba819300b411896a11ee1015617691dd1fd5005600186df0e42017400a8275235e0152039c47d1e7d01560648fa4802b000c0098721002900e678b8467050e347a016c03b00aa08fc9478f5d05763fb2011ce6505960d9c9478244803b136469540158dc2399436f86dd0d923e947999691007608d44208b1307f200548ee82ed25323efc8c88fe0802b133406c8ff301ea0fbc6f140038dbe1c840018015003a15ec74391af0045007600a800304ea3a1a00ac0030e4215ec36f869b002a09d473e40158d3639f434d91af00e5000e390857b00261b7c36e86ab000600e434d81cb002a0e34016801d050e3da2016c6db0dbe15dc2bd865d01f21aac1c686930d36092429386e10dba1b240bb82871cba01a479c802d01e60bb4228911913a604dc1c4917707963d047a4919500ce10ca0bbc6df0af61a6c355838d00e7341c6c284d91d89005639080390af61a6c6da8721007215ec2bb865d0026) (q (ReplayFast.packedGroup 6 0x413c00042cf9ac60002165c7df00010b264da8000820b041400042c7ac7e0002162d36b00010b067008000857f25fc00042bbadee000215cc9c300010aae9838000855340ec00042a5a5ca0002149d6a700010a3e8708000851732ec0004273a83a0002130d3810001097e9be800084bb4de4000425ba3f2000212cd2cb0001095e96c800084a745940004251a5e20002127cb75000109269138000847f4664000422ba36e0002113d18f0001087e8a88000841345e40004205a2960002101c7a1000107f68bd800083f3441400041e98cea00020f1c69100010786347800083bf181400041d58c2600020e8c6110001072e3068000835b182c00041ab8cb600020d2c6170001067e33c800083371f9c00041998ae600020cac6a50001064e351800083071a8400041798d3e00020bbc69d0001058e34d800082971a6400041498d2e0002088c6950001043634980008207197c00041018cba000207fc677000103c62d4800081c7000433b84530191034e09b801d2875032e26d8d48816f576473f4027800210c432f8463000202dc0f28431239e114c33b802704b60cd412c82a317d24d8442d81411c7102de00081e50862473c33b802704b20b9ca4093611c71009e0008027018601741f58965016e3a8a063d321000102de00080cb004e408c1d180c7018601744b283eb19fe021c28280b681970004218865f08c6000401380c300ba0fac4b28335018e16b406586111b160b2489c92788197000401380c300ba0fac4b28335018e10c415190231f160eac00e91e0818f0cd40008431054616b432f82032b624c7a05bc33505250236288822a80f708c46834077a042000202ec56d0001013e1c482b312b500460058009007a22ba002c8af007a371c069400180020bf40c1804f297e00440d68339057e07a400280f5192a01dc06840118306013c22183df217e0174239801105be4d541e74011809e0e3c008404f80ba078c0c1808d0292013c1ad834108e20f1ca87814b00f62c3c307867b02ee0cb486685f1030217cc2c1407b830642fc027805d08e202340a4835b03c60f1c0a580972a1e0ce423480d10f5601ec992802b0cc2127430a82bf0faa1214286851128d2530c163972e809f060c1ad804f03c60f1c065408d8306031c224830c80f7075419640778ce2060c85f804f0882038c16f808d101d012ea6484f88073021c085401180f60afa000c1830002012c01c8331065606a415f837103ce004416f85cb1ff221fc08a91bc8073012c03b8039034a00040d480b71bea0afc0088f85237902de02581a500ee078c0a48001035208fc15f8011237a03c480d857c80f700441ad404b809606a403b8207000203440b781a503c600e403d80b7035a110413040b79c76168c6fa407b80ba0cac28d8370809706a403b820700ba0004068816f034a00e40d08c531bde03c4224870d1c7a0c7c198832b08da0b7c1b891cf054602dc4728111226e0434025804517a501de0d2800101a206a400b80c700ee04041cb81a10c7a19c471d8331002e06a41cb81a119ea10ac1fe80f100f6198c8a69699246a047404794b110b610fc1754001800203fc15f4101818e3102000c0110306005c0f1835501e200e433e810106e20cac081823f0002543a081c1a9002e111c92291191bea567c8be41018306017400b81e306aa19f422381e705da06b400085791d1a0cc416f8429239e491488c8e3f04ae066443085610d5e17d207fc18301fe081c9458101035a08fca1081e301c60f4c6d64101840e040407a816311d60dc2080c56901ff06a410381a50cf603fc0a4803903c60f24162842301ca0404081857b2b5a1e1428e835a820731b46fe8db32b4617ec87841018af232546fe961b033d03fe0d280ff0cca198c2bc837d03f103fe0d481a5040e060c22480c72e7a01dc21581e500ba19ec1018463008a116c32580a30a8203fc080837d0f36074477982890ed23bb2080c1a500ba06a41038183018e10ac03b84492e7a118c101804508b619ec0f2864b0146150407f832b06e20844198914d05ea096c08187d31d1604042f591cc82071ac416f41018cf61f4c74583510bd64b44267958c81ff0b3c67e914d05ea0a24a9f806f06a2329a063c56d0676031c62481ad0c7a110400b81e900ba11a4176823f063e03fc1048165020103fe03b8c98818f005c19d81e9035a0bb418f8077034a03fc41d8817020602b4b4c90a92d662c2c06340ff8c7a06b4220801703d20174104816502f1030e811806c80ef15b403b805705fa034400b80c302de0afa061c193002e01dc02b8195124603fc1c780c30ada0bf4043831f035a0ce431e81e9088206940cd80ad286606ac92694c5018d06ae8b088f12a6201e46d490891b61066eb59969922b506562b680170396064e62080ff8ada005c03b80c3034a064c07f80d106620ca417585a705b9064e00b856d00ee015c0d281a1072e0bf4078870c818715b403b8057002e030c1ee839703424ae472040f187a60f341b640c38676097a03bc56d034a01dc2b680c31892181c12440c3818615b403f837d0f36495c3cd856d06fa030c0d6863d01c636f2061c0db0ada10ac0d280c31892013c85f909f07d20b3c1be879b00ba065423481e10201030e2b681a5018601dc215801703ca064c1d180870c0e0df43cd80f103fa) (ReplayFast.packedGroup 6 0x174852414f812e0c6a090ce1322161d32035c40108060b641fe8393095612a40ea814f03560ffc1f381d300d615941fc810d0a6e151c2a2864b0b7616242c594c1226a4f74012827922ea103409086c71d023d8c0c28f688243075409083bf01e91036b6d956f01e90cb61968ede8807075477442d983aa06ac1f382d9077703fc0c142d987260ff40a781d5035641140e9828100d60e242b285ab05b2094a1c9c14f03aa0d642e383bb072618fc3ca83ff07ce074c0358403003a1c8c09b86b52876123c0d3440387fe053c0ea8393235206ac1ac863f06da060a1ffc1d520950ff62bb83f98356075412942c987aa0f4c5d2406980d21a9a10dc0ff059100fe10d803f13a65a8c91240bd87f202f405c8abc87f302f45af432983be0ca2004c24d0012091a1e4c587072e0f221fbc3d505d10d6e1ad823287b7079c323431787b600aa13ac28704ea294418b421384262c8a1f7c12b14dd0f6e8c38e4c87a3085c88c84512b3d07de024804d049d07d60fa8355026207da1e4c1df049a06640ef8232877706ac0a189e082ef07a40d68176872334ac7b984db1ef50b6e08182db049e012429f84b3282e1abc2e8411382263412065c0cb1fd10e2e5e5924485435afc1164269835607948ef92130c96012415041b181fe09a2089cdfd03623a8207ec11103c24a7402685b70a8e14dc07e864b0d5e0e2c08981cb0b250e2e0268113122e597a139c1cb03aa09cc87786ab0d05032e0658fbc86ef0f541e68bc885e7161cb2f42b583d206ac88142339a0e3b7c26e8eb482933bc468884dd1d8101be07f85bc8083010415a96bf00de010415a928720aa058c97e822c80df010415a96bf056a058c020806f24be4bf4070406f9d8601bc682840309b63acc7698233287a16d497d80150e1239940ef8ed905621bc473d86d720360e3ca15406f83aa070ca1e80351d6613cc201404180de0ad40f1814902c60bcc97e8041045a0e8c0ea943c85e7497c03792fd06d90106116929d287a415402085a500160e42037c06f1c26132a037c2b502c6077ca1e82f300de132400a803485e7384c87642b5a5fa0bcc3008377071615dc12692d505690bce1bb857705e50dde1c5857706ed0e2e2bb943d0356094a1b8c923227d0d6e2678640859f341c76f84dd059d0cb668384db1d890ad626a8fdf0f7a3f5a004c3031896161c0f481ab1982192c15a84b11f1a00241ad4303860612b44f984af0d563094123432983d206ac63142f3847e312c30c420f8e061c1435a86ab0622083c143828504f60ca417980d105820cb428a42f383ae076408782c30aee1734165810d28760324247840f2cce434c0b0830f0a29083e38282f30032083a196d647078601340ec420f80ae1c0c38286b50d56094c142828704f603fca1d80c9091e06ac0eb81d90652599c1074329a12a411470e43118e0a0b1a12fc28d096e072c0f4810105a602442c38af1003e0dc416041878396142416e4091830e066c048418783960ca40ca40918396097c13a838b072e00540358181030e0bcc3818091050e15dc7478311042203d212fc1cb04be0a3425b86408623439c18b8e8084bf0a3425b81e90396010c1e189f3265e040412f8183053214dc18883bb0e9609c414187d3065a1f5cb8883c7a06e3a0465343bb8396010c6dd83c312050dc60f490990be607aa188c9f30202072c1a8428d83d2072c18881010306066c14643118776025c04881cb096212bc3448370851b022c1dd8565012e02440e58257078636ec146828312050a360f481cb2e22024404583bb012e159412b83c313e64cbc25986ab099e040412f82990a6e49741e880f503061bb41e387d306221d2c14643c787920f1a1e8c02521ce293419e8e8123ba0f1a12bc23f04ae161c2bb82d98a6e0b621e4c4250ece1d947e643c79e9e3d2c3b18f4c87770eec04b83c725aa072c1e48097099e059c4d683e70f390f3e04b85768793025c0e581e90b0e0d640dd8f90878f0eec04b81cb0c810eee001809703961c8c3838f95012e000c3918707026e1c0c0e5838b037609d41448281050e3d247938f751e1a38947e28fc9184e2e1437c432985d604042bb40a3819e0354051832887570f445cc43998e0e0052185c6df06150ab69eb82ac86b706ac1ad8cc1001630d20f5c10103d625e217dc2fb115622cc81888330825065e0f48196872f07a400a8137229d0e4e2c3835887234e94325438d83d2537a1c5c015026e24f20cbc1ab032d0e1e0e582dc86fb03fc1a5437981fe1f9210ac71104290dde7cc8fb309ae3f5a1b8c01f0b0e06ec1ad4001913e0002011c02300010dbe781800086db0eec0004225844a00021aed6c100010d6e271800086b3491c00043538d160002132c26500010d464b48000847b08f4000407180e20002090c12100010d362a7800085870b0c000434189fe0002100c20100010cb62ae800086534904000432195fa0002166c2cd00010c7e22c800083b7076c000421b84360002119c23300010c7624380008627120c000430d88960002185c36f00010bf6260800085eb117400042f3892e0002177c3db00010bae985800085cf108400042df87fe000216bc2d7000103be077800082a3054400042b7856e000204cc0990001035e06b800085bb455400040898112000216dcd8900010b66836800085a7)))) (q (q (ReplayFast.packedGroup 6 0x3a0479c8dcd07ee28aa09cc1e50a8e0964127842f061e0fca099d12f0dd2192c2dd89fc824b477c0f2855104d10386070864082371ddc11540e181c2058c0924119826204cc4fa410f823a0542086d29f01fe26ca084c0ff28ed03f620f8aa8808f06641048047014503be238818281db19c40729607217220ec31893328197004c02e815d065e04a40cd8e088107143404140bf86760aaa05bc0b718162da432c83310e7a461449c8c8f105e0a5c06d89011e7618ac5918b8b0ea2111418c40b7816e2fac5a880bf17dd02de9fe8333064602dc417882b102e221c08395ef08be036c5918435248502de29e8c0a81571b3c2ee4091a876491406c8637014e052cb8040538382014a03cc0351d1d015e0dd8052806b01e40d281d5039600d402b80ab003a04dcb23943b21a5015e03c81a50122058c02b81c503aa02dc09b8399029a046412287bf06cd02de03c81a50122058c02b82a0806b02440b181e300ae069422780c9006a004c0ea8079038a069404881e3089e032402b8163037e1bb4b5f837b05220a541c883b3067a032c27687bf0f361352048c0b700ae069404881a5005102de03c81a52d7d01e605581a5073204dc014816300f102ae02b81a50156058c05b8149034a09ca05bc0ab02c6015c0d2809181223442055c1a50749015e0e1805681233bc426d8ece811303fc1694053812e014c25b828d2351014e0298057237a004c044810d029615dc12f80d1015604e41b687d327ea151c639809103a609f4138828305ca1f5c1e340ab811215dc12f80d100ae024e09b8138812314dc325830f26c902267688057834a072c8d4805302c6015c070813700f3072c18380d080af072c0d2805302c607340ea91a7097239048d483c301a23b5402b802b0fa618d476b40578ba6294a029c0971dba014c02b8079011202440ea81e101560b54049946a8157015c09b91a90249024e4ae95c726c607aa048c079011704041dd40898112014a03cc5771db9014e029805783960a3417584b7255d014e04b805707c20d8c02b809702b2014c1f081d30c8247a4481405780a60344045809701fe060c0d5810113e6015c08d83bd0c81015e16592190271014e04b835d01a20c5c04b802903aa015ca35805280af025c76e802903c2075429a812523ba0b52029c2d5024900a609b801d0595006607f81928027004c00c81a500ae066c23d8053005200b414382d08053014c02b819b08f600640d28029050e04940148da703f100a600c8053033606940098079063a00a203cc01900a6066c0d280150e0e0c9a029c057033611ec0298019034a07540d48093022207840558091002a00741a09647238209bc35b80790a6e073cacf8a4b125e192a048c01300a6024400c81d5034a024c02b819b01560a6402980ed081203f40e796bf01ea02da076c01903aa06940498057033602ac14c8053002611dc963840f01fa073c8fe96bf016f344435f80fb039102ae00c819b00ae014c00981c301da0b9a049c019034a06a40388092805b00b41cc803481270d041d24091a97e0b9a02bc05307be004c17340538026015c176801900a6058c03cc3e90b21014e02980718202096a029c053066e0aaa029c0d500a602f46bd4053803206942bb401985ba00641a88101079d0066029801900e211c403c8194803301c400c801303ae4b2412380798aee04041a840718336006403c824703320234038806b07ca4dbc9538f572ccd01c618f8091297e0a4c79d8447051e05f403880932c0a567a049c01900f2091c0cc808d0026015c25a81610d5e0764af092a081230b3400c8079048e0664046801300ae02441ef8649258e07640eb80d5080e01340bf809301560ce407a4091803201e40468013058e51ac1a88739043d01e600980570122065407784e7016e01e40a782c707ca004c86180ff05de326a052c6bd106101e6232846b07be0f9418f8013003206f403c84d321821adcaf0841700e23cec0d3811706b21e743174071814a0bfc03840b78122004c85d801903b2075c087807909a6430405b81a7051e085205bc443076e10149634091802642ec02b801908e207640eb810f00f2134c04881010332081412684eb034e127435c81608123004c23881d700f2430435a86b709a60764087846f08d242ec00c8091049a04340a580b7034e079c79d8b970c96164c0358357257a597205bc0190d720424131409188e2075c269801909ce443200cc019058d0196107801480330064029c19b27b1006600c83df297e0b7409b819906720cec13d874d0026015c06a80f501fe066c0fc825d05de1e7c0c2401980260ce417340138122004c1888014802702440e58013035601ac11f858709de13ec05b80190eee0ae2009c3e9039602440c381d7030206340c581d90402004c3a6806500a638fc19d816129b658ba009c1cb0122061c0eb818103b208040fd80650852014c77b801283f7072c0fd863906a107ee1c381cb0122061c0eb818103b208040f482e301aa0114739826103f50b8e04881cb070e13bc00c96dd0122072c0c38201247a066c0fc825d08f6508413d818585c65ad44ee4091830a024414684b7039607a40d5806b0b0e316c00f81bb09e102460c28097012206161f481cb03ae061404685f7058d06160e581d703b2043c0c282d983560d420c2c04d0336) (q (ReplayFast.packedGroup 6 0x545400d81eb26c60c1a00cc0f103da035400a8199040e08043348223281a44e400c803d0146033c00d81eb20e2164a00cc0d5044601141008199281a563419e802123620064ac6833d045a502c142826f04f6249c1c4805b22c62592010c0d50332563419e8201281a028c02381d70032083c142826f2052016c10a834f19850066924818c802b03c40f680190aee0054a068547004a54f40108232804b15dc2a380350466097c0494015802a00d46be80b901e22d9200ac0190aee03c40f68021002a14dc01282731afa31cc1a980b905822d841998066804b006407880210081005600c857701e2008400a94e90a1e0094020ca25017235f2012c273072e3b7a010c1630309006600a80f103da081c0108035004a01040808019018a08fc1d2830b2cae0f0cb0d93ac80830354016c0a91af5009601683a90ab602a407c4021802a03c40f680210082156ca0680a3007a0092020c0d501523652010c253020206ac181401581e2008410b825301e2008411380410a8a086400a835a844f0eec10bc1010e9900860c280f102c603142e6823f2362143c1d28ed90732007409b80151d8600ac38487bf1cf60e7c1788020818b058c01a80d1018a107ca568a6081f3361c07c8d7a82db3a3c74681631d3503e61d1808702c635f45ce8d0681e303c407c83a302da0f5421d971b181105b60788bf303da066c0a0820701e203e41d181ed05ea2bac21482c7051a1c2c8e5819317b605b47268fe31ea1064e1d1912301a205bc726828b075a4cfa0a0c28d058e10a46fc833702824b84b108217239d03e607880f9021310ec54c8c0881f3004c5f940f181e2086c01a8a6101e206b406881d1032605341d38bee81e30b3c0c981ed01e200d40b1810901a2077c113808704ae2fbc0958d0501f237f212bc3d50a1e0ccc1cf8e8c844f00d45304109859e03c40b1803503260b4c062c5cd006a081c52780872e8e031468240f181e20ee202bc10104a60b0c1a982570a7217141198057044d03c600e81370732005438481931d8a39f410380f1021203d46da913105d22ddc47c802085a719c420f950d11f252b416880db1492254451742d1883e40d2167c101059a061212ec2390705061e0c3825c859b066400c4175866605d2160caad01722d3a156c76b2ae10936415853c804b020c87c824c80130b042c381ab0012131c01b82ad004904e6291817881ff03fc09c413381fe04ca077c0ff01dd07ae07f81ea855b03fc15642cb81fe0f6a120c0ff048109fe07f827e819303fc06442c381fe150a02ac0ff00a90aa607f8414854303fc177429981fe279214bc0ff09bd0a5607f9408852303fc5ef428f81fe4f5a0fec0ff03f90a3607f90f684fb03fc2fe42178efe56ea03bc0ff0206085ca4788af00ee03ac19e423b81fe0cd411d848d28bd09ce13980d0840703fc92284550716405c5cb408d81fe00d404682d3069a080c052879b172e16ea13ac0ff08aa00d41698c8501920cb2119c515038a08ca139c087040e05bc68383711c850026262870706520022049c0ff23520384064845308aa3a0419e80790125076e07f8455006a1d3ca2f800106ea46f49e4818f056e06fc09d893103b607dc107851f13ae0822138c1ad04d303fc28780c91de2058c769406381fe143c064834b00c5099607f81d10a1e03241a5843d01c232fc4618fb4830f03fc16387b5061a066c221810106a2096c0cc84cb01924c040708409030d064e07f8101033609840cc819284c3066c0c2425d858e066c009810103ce0a4c11e825b09a617b41328199030e038c0704245829e0612117c0ff03ce178c5ef422b83be0b62113c3290791088e07f8226812302448de421f859e093210ec1ab2801085e081891a832f077c0cb40f788a603da10ac37712c1083e0cc8d70840b00d43334203806a37aa0ffc035202107ee0098bf683d3015cac141e3806a0b5a0f0c1d10de9076e0cc8ea483b3066c11141d782021a320eac01317d9007e0ef801e83a700d4102403384c2004c01941cf835617020e6c15d076a1e6c8bb8e04824b03fc2d285b70249072e0958b5283170aa415c81df094a139c8be818a8197032c1aa81f50f36004c0ae878f1c09032e1aa81f50f36004c0ae8c0b158a0f4c32c80cb0b1a386c1ee8bdc81970d5406541c99c9a05cc0b78b04838f10f407441c589de0e620d9c16f1ad5012e02581b28387170406b858b0383015caf3412d884e04b20dfc0350c39067e0cf81a92dc6085c1e88489148e056a0bdc035034239340c281d1164605bc0bd8a44823304641f741bd8206245a024c049199900262bb8008837702540478024834f161c0ef81a9010e143c19483971a9905660d6815880cf0f54230888b1112229c41287f9010e143c0dc80670f990536338816f0256195c0ff83ed029a5abc3df81c6834b03fc101418da18603c20c5c2f32e05008684e802080630f5401841878a6e04440f080351186186c325418583061c5c10e418380523bc20c0c22f1c99003e009800e82ff03fc29a4045808a59cc067417981fe192a0acca8b006a00fc0b181df03d200d422a80c91aee0dd48de82df045a0b6c0c8910e8087010cacd414f83d206b40ed414d94b21722049c0e106e2024c0684149829203fc081857702f1052602e90230586145401f80e114a20a2400e828704ea) (ReplayFast.packedGroup 6 0xe52027c021009e004c15183a11621013e068805b009e2fda02dc0131622079c0108b57175608a45e783cd2e4e05cc3d583ed0395013e018822300262c4402780d108aa079c01081a917da016c5d5842d0452105c5e7834902e601ecaa381a280b719641e985a105ed013e00980d11622115401881e7004203648e1870b05ea3c145d58b5705422fda018c01300622c42004c45503a210b40f381ab0b0e11fc0cb82b505520154a368349009e016c25284a300ae002202dc58706b21c5415c405783ce0ad40e884a5094622fc03e8552809f079c22a842d0356015406c91c3254a0a3c6598224807350ec591403181a600f2010c03100422d54027822300422d5419880b90062143c0438039034e205406888a5038e2fca027c74d03da035405c8bed06023602018c013006200845888bf70cae1e92018cb550043004c1ea8333195e008459195650062222c40b80b9072900861ea956500620ccc4458817017200e40f681d104460082018d67107aa5594443882b0a7a0ccc6578b6916be088c012c3d52aca22243fc88251116229c287808702ae069c07487cb0ba6034200ac1010599004e00a80130352039410380250062013c00a8013035203941038087014602da027c199040236cc0688a312e8d00c6012819b0026024c0188bec804b004c0498207004a030476e402580260b1c0fc87a30ea2009402d8184804b07e43a882c70f4600c400981a9004a07b400a80e5009e064c0a08bd517120cac64f404f806200940f68b5f017a0cc400a802501ca19cc407892507da32a2009c025002a039433982d10025011e05b8de4802700c4023804f002600c402381d5020200d400a820704a6015c07a845300c6032412f8211043e27ac1964057802a039405b4047801e2952009c013059e0e8a009c03100260752018c025002a02ec17d80310eca2494a19881307da0932018c025002a03943398ead26120fb445e883f288d004e01a808a801f004c00783a30336053c1304025804a015c023803100ea09844fd4075804a00c403a406380c60342034c0c906fa0382012c0570a1e005401880e50ce653c4199883b12021dbc3a8802500d1015e018801501ca19cc04f80570c5a10ec1999035151250cc20d80ad078a2a8a02bc047006201d402b409f808e00c40348057006201a403ac013156501a6018801501ca19cc199903507e255ec5494057874627ec100800e809f02240ea4047840e005402780f501ca011c28780b70305011e1038015009e03d402380e5035a015c034819b1bc901a6049804f006200545468a351555015e1008046809f011c027819b048a066c0188141151203543a685bf1579013e04980311565011e06881a902de01a400a816f01ca06a41038e4d14623702018c03300ae034403a803102de011c0278069802a0394103807b146202da023c05701a201d4018816f0066081c0d0809e8063034402e8033002a0394339804700d2082c41c8a65006242acbae404781a200542278047037e018a023c03300ba011c52a407580ae0344019801500ea113c05880a9074502c60198207016228c400a80e5009e02de6da81631b6502c6068816f013f393403dce4302c6390203ac05701a201740198207034201a4019927f114100c600a80e50ce6082c818888500620d8451f403180625592034c16f1001015e02b8068808f00cc1d1801501ca19cc1999035008e02c41f880cd05fa0f04018957b0b3628ba034c01500ba00cc072867300d20e8c811804714a901a602e8103040e024c034810504a60c14229826880d3005407280691b82058c6da406980ba027c01981e50206081c07a876b2c36114c0af81bd0d4e01a4478807504e201ec05b83690a9a14ca05bc8f10422114c0f282c500f60e342ff83690fa60bfc6f880031ecd027e00a803301ca19cc10380c7049e054420c879b206a45dc76c8dbd1e02058c52a961b013e01a4840848880af0174019820700ae0e8c04980c1047d015e10081df03ca015a054c22304ca018a051ca510081024e00a80e50ce60f544f7405b802a053c07680d0809f0054891828b02fe03443d1875101d9011e8289034808334140b18d06807b143c778850f1dbe058c1d240258666251481a83cb27fa58a407e40198542061200ac015040e2b040198a6100322fcc02080d1004a06b401e80f5183e36d201ec01917e60054560803314c20f54ab28885007a2d9415180c3097a114c5ed833f066a0e6a020c3d506660dfa01ec01917e6107400a8ac100662984a5680d1004a06b4158803d1dc2086c3a6403d802a2b040198a6100322fcc20e94ad01a200940d682b104360d7a012c33300ce069c6084019802a01745604015802a00640d58025005b07441a8402584c2005200cc015002603c40f68c1116ca32e405c801914c205340688201035a008606a8d7c803320bc40b8a6116ca021c05c83310215005600a8019011204245f94019802a03c40f6801900420664054802501a206b46be4025802a00840cc83a303da03c40548019029a35f40e880b68043006407881ed005a00540d2801901e2081c10d8201004244ac9d6826d050609e42808ea1041208548d8804f05922982010c0d10ce2006407881ed040e036c51882d1058206cc5274019802a03c40f6820701aa086c0cc820104460344334801909d2))) (q (ReplayFast.packedGroup 6 0x1060e881ab0386070401dc7990b120d6201cc00b000e002423f813b0062009c011845503ce06a404c8295237a00e4010806d0742567c0868229007600da010c031000e008c0e88021053a3b8201dd17d014a035a01cc00b237a00c40048007004607440f381a90e9a1d1c2fa806d054e50ecacf8229075a0af2018c0070446008a004c0070046088c003800b035606a40048455248a0a445cb95b9071500260038023001606a400481a503ce0ad40c59245005f02945cb40098016079c0038197005e008c01081a900120a7475381a9000e008c0058027001203540f38197056a11541c59245237a2e5c05381910e5e154c0dd805706e60da4028402f80420f541704027800e0a84011c00b08aa06a404380c9004600942878d4d1a82058c6ab402588aa0324021944f01c2424c1de943a8047069c003400b80262c44009802114f6001c93f8333000e008c0e8800b00262ba407a802501ce011a012c0131641002e0098333000e008c0e880270016066409f893e80170ccc00381a50045001e010800b000e00940098a7b021e004c199816d085e0f54ab28889104a008c1aa81b50372059401783d9050a09ac13b8b0502e603440d68edf16421c6412c8e7d1cce02b4055881910822c4c02f402f9d4208c40b18eae800f004c0058b2325a62c4400983d5000e195457c83332aca04c401189a3110e01cc0da87a311820594b8f859f01a215fc0d6827c800f004c1ea83332aca008c443888910aa21ac46088250ff21f344b58af90e321c6c098852d119e106c1b281b906860d14a97803b0102224c44c80070fda1fdc8a08737053500960098b110017009416f80250206002c3cd802f006200e47728ed902c60b2a01cc9dd0f1e18cc5b4402f8f3646f4017803100161d34779402f801606a4017917707aa5594445890100621dc43a687bd1d4e32ac0154031804a06a40188039049203fc6428148807305640df4031804a06a415f819905be076c8c1402580620f54010800b151255944458817004a0cc40b6833d08a200e4921821b01b602f4083403980160084544833100622b140b683d52aca22144648025035a034419e84512376490c0b2952b158250ec337975c804b0cc40108ab30047021c1ea803d00460a241438e88801700941ea800b007216840ab4039904a2224ab2400b804a0f54ab288890ff2209419984550016066408082b1035246ec10d820102ca03440db81b50cda01fc08e81131d1a09dc1cf826b066a399438d8e7b28d250ac1c7822e80630084559400b80160084000802507aa2b14199956500ce22240d68825006204740da81b902ca01fc0cf40318042000401283d506662af4562800b00ce06b474795651116240439d8887115a19540188787279237fc7518aa9158216640978123066a09ac28c932d152639f40598735044100c60108001004a0f541998ac50016019cab288890ff206a44d187a30f9a1c5c0d681e72792488c77281671c3a18041b5953708aa418a012c02100022aca005c025089a4afcaa3818f00621e6c300842d09da00040d4895302b6487c005823a80634afc00081a9006210b41ec83472b9611e2018c021000206a4197806d02ea073401883d5182900c6010832f1e023b940b1838b052d009600081a9237a0dd40d18115004a3a0c3cd802103520cbc1f589651d5500960d491bd19620dd4931402380823442010c0250046088c009804f01a200c420f83d52aca221c415803903e6188c31381ef016a008c01294fd111220944358885215e0ccc01082b103522c6c4e6847f001230245ea8bb3009602741fd878d01f645042b787f70ea5013e0098031083e0f54ab28887105600e40f986250c4607bc05a80af00460094a7e88890ff2209444288c9215e217419980210cda35a40da81b902e205ac07d8223163627345ea87ef00da213444e8b8904aa194417c84bf0ea2219201cc0250046088c0098129023a008c012803107aa5594443882b29fa22243fc888510e600840f681a91636037c00480d1085a13b411c8bd5086e13da011c01300620ccc1ea8caf16460094ab288890ff22094443882b110a21cc20f8021056207b40d480230f46268c3e5871b009e06644ef8039009606d40f78081010a02bc02d8e6522822104003816902d62f743db80d080b708e40ae8e1104ee385a01cc01313be1e1459181e707aa107c15881ed03ba04740948127023e07d4276823901ee2f7473291f317224c3411a8237067e0e7442087cf1016092c14f80068047004c01883d52aca222c4808333195e2c8ca1d87510ede1c6c3b68733238611540f380251112209440b802103da00e40b28afb036e06d40408085023e013c0cc8023020e277c0fa823901ee39945c8823501ba3bfa011c0ad01f6008c05b8e8d06124a8a027c03107aa5594443882b29fa0ccc6578c0a8073004c01883d5066632bc8de8b22804b004c018833307aa32bc01e8025003a04dc01c403180262c448de803117e6016c11180131622013c010803117e6016c23f8bcf0b0e06b40f681a917da002432c8bab0b1e087202dc05b00262fdc09586570062013c0d68b1103ce00840f681a906562e0c031814717da01b40f88bcf105e26ac4588bab26a210b411c891880c7066407b815d1c4d016e018804f17ee08040098b1103da051c0f8882f102e) (q (ReplayFast.packedGroup 6 0x640078009002600540009245040a3a8c15783aa8033002c004800f00020062011c00f00260fe427d81ce800b0004007800501a22fb40fd91770caa1cb483240218026005400095b928d61d1c00d87d32a6d007e0098001001600241ba92450276567c0798091247d0076007800d00f1006e00a8009001a470cadc9609288900660a5820302f1005e00a800900260004007806b002e052c0018007012e4aec09d9511247d005e004800f0002004c006800b000a01ac8de817d248a1154101817926c6164c1bc8f6b0d5e4a7c837952a802b003ca5f8008801b003c0068008802700d400740118066003a000c01100160024000819908aa5c4403481010a6e04cc064803504ea014c4814011801200040cc8455190a0614064836d02c6010c19640018012000408081d30141003e00480010141002e0f38009800a004c5888001002600240198a188013004c53d800b001e02240048453019200f2004c00f01ea0ccc01a80030a1e21c46d580091b6d003e00080131431002e0098b1b1c0e15d454c8adb01b601844a8809a8013071403240078006074c04b8089035649148de8375287605140be8247010648fc024804d20160a140ff40039da200f40008013006a04dc00e80e32876284c07a8002800b00040074003a2ba281a000c0150002002c15281a90022001479d8293001206b480d8007000601c48a24003800e004400481d10002001400582a5002e040400140078002001414980150352111caa38011001206b40d18115022e32c40e881e700160a940b181110332032cb1092a300aa4bac2138006802f096c0004005802200140d68008800b00540058005000206a40d0819b0301004600980150002002c15280050352122400c80111fc6005c00d833b0001006e00082ab0026000400582a50032124c008c019000a002c24480150352040400882ad2d9d006600280190436021c68340198002002c15280190196006c213842901aa001a00dc01b00020cec002800b1ca200041528019019603541f1800680370944000401980023cec0f380050016122472881ab077611b400c801b064200bc0bc401b835600042238015035219142c38290803306ac00084472a8e079c00a81a90456406c1488cb125f23c1a00ac00b000a00041ee8021048500460058005000203bc728400b8002066c00581a9002200640ae401180ba0002005c00100ba002c00882a100160054068800107ae06a4ae691090526072200ac00b00220a8400f83810002109caaa800b035257348b08023008a006c00580150021008e0008c71000a24b4298833b075d007e00084272aaa002c00881a908ae0a84ae6804522c2005400dc013000a265409f874d1ada33440d78d90802300440df85b701a200a4000842707c655540df859501c201640bd400b80160612008c087000a3552005c1ad1dd10016009800103520014004800b0036007c0d68011004600840a782c508ae254c00b40238022007c00d8009012a023c0d4915b02ba116c081827f020900860cd80008023004c004801f035a001400d808f0002002c0d48011084e04b41fa83e3071244d420590dd047209e41408267163211d4131833106561f4c18a8aca803f004c002801b0012023c04a813d0002002c00f802125a638140098001000a002c004808f012a04f400f802100ba006c1094021884e04b41f191350816066c0d8401f8002017400d800b0352007c0ae81e9084e0d241c2819b089209e423a401f803600040d483e300ba057200dc00903a20b6400040118026000415280051646002c0d492d3023238b2005c0130042002400881ad00161ddc00280010352008c3ca8025003e006c0a1834903c2583412e80178e9a005a00fc5870356023c04a813d0376007c09c8036803f13143dc819d003d00960aa82a48047000401083e30022002c0048005215a4824375819b002606b40a782c5177e265406a8d9a80430004008800b0f3606ac2c38009035a0a6404a916906b2066c00481ad035205dc162917d04fd00460048001002206ac0164017932a04fc6cc40118002002c08d84430f36109c008970f07ae066c136847480230004005879b084e046c3bb800507620acc1d68da480170b1c000400984c20002003c001002e1d344ee83251b01001600082931e76005c0d4819b058e00142f68007037e07f408081890007032c05f81d90005001e15080248007066c00b818700050016000819b1e76005c11e8351031206ac06580bf03b2000e3a689dd064a3672000c1a9000e002c0048001237a49141ba8021000600fc008822322ae001403b80eb1d023a3a010c45503a204940648c8501c1000e1ba9245237a00041248003190a052407f81f70041000e15d8375248a46f4000831324fe088c1b7813b031e008c04c80030042054c01d80d68043455c0104023894a0124010c0772ea500260059245000e008c010800909fa0692004c0070046008425280310012074400581e7034a46f415b936709f60434053806f048204d429740218016001c004847f0276009c01180390042000c04c4021806201043a680208083008c003800b001200e4018806d034a14240e881e703560e848ee822903861b8ca9b4039807200c40048023001611540f38007237a063c0208347008e04840108e83074208a2023c7b12275) (ReplayFast.packedGroup 3 0x20024b88800e800300040048013001e002c22a924506ea000c3d18379000e49242bb8097000a02344d640058016003c004800d0002004c00187a3000e491422a83790aee025c1c591c3029605e48de817d1d1e0c24142929f0a5e08342d785928007004c0078009000a01ac00880150006065404b87d303c6007a00ac0150012003c002806b002246f40be93632b72003c004801903c65112008c009000a005c8e1400580560004002857700050016004800f002a004c0008011003a56e4a35874722d6006c8de817d012e008438b8705050a1eec297877d023a008c0b08005009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38856 : (runProg 6 (evenMask 217) (s38856,get4 s38856 0) p38856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h40 h44 h56 h60 h62 h64 h72 h80 h84 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R Z7823 u44 44),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4916,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2240,(R (R Z7196 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨(R u8 Z146 8),Z3595,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u84 Z1031 84),Z5091,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6341 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R (R Z7419 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z365 8),Z3829,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1178,Z5251,Z1178,Z1178⟩,⟨Z1859,(R (R Z6783 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z542,(R (R Z4362 u62 62) u126 126),Z542,Z542⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z7709 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4955,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2294 u124 124),Z7254,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),Z5122,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1751,(R Z6462 u40 40),Z1751,Z1751⟩,⟨(R Z2484 u80 80),(R (R (R Z7436 u16 16) u40 40) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z462,Z4051,Z462,Z462⟩,⟨Z1203,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1203,Z1203⟩,⟨(R u109 Z1906 109),(R Z6811 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),(R Z7590 u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z561,Z4446,Z561,Z561⟩,⟨Z1384,(R (R Z5596 u62 62) u126 126),Z1384,Z1384⟩,⟨(R Z2160 u44 44),(R Z7060 u40 40),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7745 u40 40),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z924 84),Z4992,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1567 29),Z6130,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z281,Z3708,Z281,Z281⟩,⟨Z1116,(R (R (R Z5170 u62 62) u103 103) u126 126),Z1116,Z1116⟩,⟨Z1789,(R (R Z6602 u40 40) u44 44),Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,⟨(R u29 Z1255 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,(R Z6857 u40 40),Z1960,Z1960⟩,⟨(R Z2759 u62 62),(R Z7645 u44 44),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z599,(R (R Z4548 u62 62) u126 126),Z599,Z599⟩,⟨Z1413,(R (R Z5641 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2183,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2183,Z2183⟩,⟨(R u60 Z3061 60),(R Z7776 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3539,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,(R (R (R Z5034 u62 62) u103 103) u126 126),Z979,Z979⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6307 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z306 8),Z3760,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1142,Z5225,Z1142,Z1142⟩,⟨(R (R Z1840 u40 40) u44 44),Z6745,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2552 113),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z510,Z4218,Z510,Z510⟩,⟨Z1329,(R Z5481 u103 103),Z1329,Z1329⟩,⟨Z1976,(R Z6882 u64 64),Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7666 u40 40) u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4666 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1447 84),(R (R Z5696 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2218,(R Z7149 u40 40),Z2218,Z2218⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7802 u40 40) u44 44) u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7841 u64 64),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),Z4924,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2272,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R Z165 u20 20),Z3616,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z5100 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7423 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3855,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1184,(R Z5260 u103 103),Z1184,Z1184⟩,⟨Z1863,(R (R Z6787 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z7524 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,Z4378,Z546,Z546⟩,⟨Z1357,(R (R Z5557 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R Z6974 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2950 60),(R Z7715 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4968,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z6034,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2300 45),(R (R Z7271 u40 40) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3660,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z6478,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z471,Z4079,Z471,Z471⟩,⟨(R u56 Z1210 56),(R (R Z5305 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1931,(R Z6828 u64 64),Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R (R Z7605 u40 40) u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,(R (R Z4464 u62 62) u126 126),Z565,Z565⟩,⟨Z1393,Z5603,Z1393,Z1393⟩,⟨Z2166,(R (R Z7069 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u60 Z3007 60),(R Z7751 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R (R Z5000 u62 62) u126 126),Z936,Z936⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6146,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2326 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3716,Z291,Z291⟩,⟨Z1127,(R (R Z5185 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1811,Z6677,Z1811,Z1811⟩,⟨Z2522,(R (R Z7456 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z498,(R (R Z4182 u62 62) u126 126),Z498,Z498⟩,⟨(R u93 Z1286 93),Z5449,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1964,(R Z6861 u40 40),Z1964,Z1964⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7653 u44 44),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z606,(R (R Z4584 u62 62) u126 126),Z606,Z606⟩,⟨Z1419,(R Z5655 u103 103),Z1419,Z1419⟩,⟨Z2187,Z7107,Z2187,Z2187⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7780 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),(R (R Z5045 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1641,(R (R Z6315 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u45 Z2383 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z320,Z3764,Z320,Z320⟩,⟨Z1146,(R (R Z5233 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1846,Z6751,Z1846,Z1846⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z515,Z4232,Z515,Z515⟩,⟨Z1336,(R (R Z5492 u62 62) u126 126),Z1336,Z1336⟩,⟨(R Z1998 u40 40),Z6907,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2853 56),(R Z7670 u44 44),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4687 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1456 84),(R Z5717 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2223,Z7168,Z2223,Z2223⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7806 u40 40),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z750,Z4928,Z750,Z750⟩,⟨(R u93 Z1493 93),(R (R (R Z5821 u62 62) u103 103) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,(R Z7230 u40 40),Z2279,Z2279⟩⟩,⟨⟨(R u84 Z181 84),Z3620,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1039 84),Z5108,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1723,(R Z6374 u44 44),Z1723,Z1723⟩,⟨Z2467,(R (R Z7428 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R (R Z5266 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1868,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R Z7546 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z551,(R (R Z4415 u62 62) u126 126),Z551,Z551⟩,⟨Z1368,(R (R Z5570 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6987,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2971 u62 62),(R Z7732 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z4979,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1534 93),(R Z6074 u44 44),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2306 45),Z7284,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3675,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1095,Z5143,Z1095,Z1095⟩,⟨Z1761,(R Z6531 u64 64),Z1761,Z1761⟩,⟨(R u113 Z2509 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z475,(R (R Z4115 u62 62) u126 126),Z475,Z475⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5429 u62 62) u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R Z1947 u40 40),(R Z6841 u44 44),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2731 u125 125),(R Z7610 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z579,(R (R Z4506 u62 62) u126 126),Z579,Z579⟩,⟨Z1402,(R (R Z5615 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2174,(R (R Z7073 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u127 Z3038 127),(R Z7767 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨(R Z958 u20 20),Z5005,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1593 93),Z6186,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),(R Z7336 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3724,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1134,Z5211,Z1134,Z1134⟩,⟨Z1815,Z6726,Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z502,Z4198,Z502,Z502⟩,⟨(R u93 Z1299 93),Z5457,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,(R Z6865 u44 44),Z1968,Z1968⟩,⟨Z2787,Z7657,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4615 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5670 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2207,(R Z7117 u64 64),Z2207,Z2207⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7787,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1023 84),Z5061,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1650,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1650,Z1650⟩,⟨(R u45 Z2395 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3774,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1155,Z5238,Z1155,Z1155⟩,⟨Z1851,Z6760,Z1851,Z1851⟩,⟨Z2575,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z521,(R (R Z4248 u62 62) u126 126),Z521,Z521⟩,⟨Z1343,(R (R Z5519 u62 62) u126 126),Z1343,Z1343⟩,⟨(R Z2002 u40 40),(R (R Z6933 u16 16) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z7689 u40 40),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4703 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5727 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,(R (R Z7188 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3320,(R Z7813 u40 40),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),(R (R Z4935 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,(R (R Z5841 u62 62) u126 126),Z1500,Z1500⟩,⟨(R Z2289 u124 124),Z7243,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3641,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1044 29),Z5117,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,(R Z6418 u40 40),Z1736,Z1736⟩,⟨Z2475,(R (R Z7432 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1198,Z5278,Z1198,Z1198⟩,⟨(R u45 Z1873 45),Z6802,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7575,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z557,Z4425,Z557,Z557⟩,⟨Z1380,Z5589,Z1380,Z1380⟩,⟨Z2156,(R Z7017 u44 44),Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7741 u40 40) u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z920 84),(R Z4983 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),(R (R Z6111 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3683,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1107,(R Z5157 u103 103),Z1107,Z1107⟩,⟨Z1770,Z6546,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z486,Z4134,Z486,Z486⟩,⟨(R u84 Z1232 84),Z5434,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1953,Z6851,Z1953,Z1953⟩,⟨Z2744,(R Z7636 u44 44),Z2744,Z2744⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4523 u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1409,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1409,Z1409⟩,⟨Z2178,(R (R Z7077 u16 16) u80 80),Z2178,Z2178⟩,⟨Z3045,(R Z7772 u40 40),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z967 84),Z5014,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1627 u16 16),(R (R Z6302 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2338 45),(R (R Z7370 u40 40) u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3738,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1138,Z5217,Z1138,Z1138⟩,⟨Z1822,Z6735,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z506,Z4208,Z506,Z506⟩,⟨Z1322,(R (R Z5471 u62 62) u126 126),Z1322,Z1322⟩,⟨Z1972,Z6874,Z1972,Z1972⟩,⟨(R u56 Z2794 56),(R Z7662 u40 40),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4642 u62 62) u103 103) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1441 84),(R Z5682 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2212 u44 44),(R Z7136 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3245 127),(R (R Z7798 u40 40) u44 44),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1027 84),Z5066,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1656 u80 80),(R (R Z6327 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2412 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1171,(R (R Z5245 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1855,(R (R Z6779 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u49 Z2586 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z530,Z4330,Z530,Z530⟩,⟨Z1348,Z5527,Z1348,Z1348⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6937 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R (R Z7705 u40 40) u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z714,Z4909,Z714,Z714⟩,⟨(R u29 Z1474 29),Z5738,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2236,(R (R Z7192 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3333,(R Z7819 u44 44),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,(R Z7830 u44 44),(R u1 Z10 1)⟩,⟨(R Z721 u80 80),(R (R Z4919 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,(R (R Z7197 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z150,Z3613,Z150,Z150⟩,⟨(R u84 Z1032 84),Z5093,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6342 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7420 u16 16) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3830,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1180,Z5253,Z1180,Z1180⟩,⟨Z1860,(R (R Z6784 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,(R (R Z4363 u62 62) u126 126),Z543,Z543⟩,⟨Z1354,(R (R Z5540 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u45 Z2095 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2942 u125 125),(R Z7710 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4956,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),Z5990,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2297 45),(R Z7257 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1752,(R Z6466 u44 44),Z1752,Z1752⟩,⟨(R Z2485 u80 80),(R (R (R Z7437 u16 16) u44 44) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,⟨(R u8 Z1204 8),(R (R Z5296 u62 62) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z1917 109),Z6815,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7596 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z562,Z4450,Z562,Z562⟩,⟨Z1385,Z5599,Z1385,Z1385⟩,⟨(R Z2162 u44 44),Z7064,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2999,(R Z7746 u40 40),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z4994 u103 103),Z926,Z926⟩,⟨(R u93 Z1580 93),Z6134,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z282,Z3710,Z282,Z282⟩,⟨Z1119,Z5173,Z1119,Z1119⟩,⟨Z1791,(R Z6606 u40 40),Z1791,Z1791⟩,⟨(R u113 Z2518 113),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z495,Z4164,Z495,Z495⟩,⟨(R u29 Z1260 29),Z5443,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1961,(R Z6858 u40 40),Z1961,Z1961⟩,⟨Z2770,Z7649,Z2770,Z2770⟩⟩,⟨⟨Z600,(R Z4560 u103 103),Z600,Z600⟩,⟨Z1414,(R (R Z5645 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2184,Z7091,Z2184,Z2184⟩,⟨(R u60 Z3067 60),(R Z7777 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,Z5037,Z988,Z988⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3761,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1143,Z5226,Z1143,Z1143⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6747 u64 64),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2553 113),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z511,Z4220,Z511,Z511⟩,⟨Z1330,(R Z5483 u103 103),Z1330,Z1330⟩,⟨Z1989,(R (R Z6886 u16 16) u80 80),Z1989,Z1989⟩,⟨(R u56 Z2841 56),(R Z7667 u44 44),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4667 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1450 84),(R (R Z5700 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2219,(R (R Z7151 u40 40) u64 64),Z2219,Z2219⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7803 u40 40),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3361,(R Z7850 u64 64),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4925,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z7212,Z2273,Z2273⟩⟩,⟨⟨(R u84 Z175 84),Z3617,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1036 84),Z5103,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z7425 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3858,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1186,Z5261,Z1186,Z1186⟩,⟨Z1865,(R (R Z6788 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2612 113),(R Z7530 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,(R Z4390 u103 103),Z547,Z547⟩,⟨Z1358,(R Z5559 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z6979,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2960 60),(R Z7716 u44 44),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2302 45),(R Z7272 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨(R u93 Z1083 93),Z5139,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,(R Z6502 u40 40),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5420,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1943,(R Z6831 u40 40),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7607 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z4471,Z567,Z567⟩,⟨Z1395,(R (R Z5606 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2170,(R (R Z7070 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u60 Z3009 60),(R (R Z7753 u44 44) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z953,Z5002,Z953,Z953⟩,⟨(R u93 Z1590 93),Z6154,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7305 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z292,Z3718,Z292,Z292⟩,⟨Z1128,Z5208,Z1128,Z1128⟩,⟨(R Z1812 u103 103),Z6679,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z499,(R (R Z4183 u62 62) u126 126),Z499,Z499⟩,⟨(R u93 Z1287 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1965,(R (R Z6862 u40 40) u64 64),Z1965,Z1965⟩,⟨(R Z2783 u120 120),Z7654,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z607,(R Z4592 u103 103),Z607,Z607⟩,⟨(R u60 Z1420 60),Z5656,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2188,(R Z7110 u40 40),Z2188,Z2188⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7781 u44 44) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1020 84),(R (R Z5049 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1643,(R (R (R Z6317 u16 16) u40 40) u80 80),Z1643,Z1643⟩,⟨(R u45 Z2384 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨Z1147,Z5235,Z1147,Z1147⟩,⟨Z1847,Z6755,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z516,(R (R Z4245 u62 62) u126 126),Z516,Z516⟩,⟨Z1337,(R (R Z5497 u62 62) u126 126),Z1337,Z1337⟩,⟨(R Z1999 u40 40),(R (R Z6917 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7671 u44 44),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4688 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u124 124),Z5718,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2224,(R Z7171 u64 64),Z2224,Z2224⟩,⟨Z3317,(R Z7808 u40 40),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,(R Z4929 u103 103),Z767,Z767⟩,⟨(R u93 Z1494 93),(R Z5823 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2281,(R Z7231 u44 44),Z2281,Z2281⟩⟩,⟨⟨Z182,Z3632,Z182,Z182⟩,⟨(R u84 Z1040 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1733,Z6386,Z1733,Z1733⟩,⟨Z2469,(R (R Z7429 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1195,(R Z5269 u103 103),Z1195,Z1195⟩,⟨Z1869,Z6793,Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z7563 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z554,(R (R Z4416 u62 62) u126 126),Z554,Z554⟩,⟨Z1369,(R (R Z5575 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2133,(R Z7001 u40 40),Z2133,Z2133⟩,⟨Z2982,(R Z7733 u40 40),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z4980,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1552 u126 126),Z6102,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2307 45),Z7290,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u8 Z251 8),Z3679,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1096,(R (R Z5146 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1762,Z6534,Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z478,(R (R Z4116 u62 62) u126 126),Z478,Z478⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5431,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R Z1948 u40 40),(R Z6847 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2734,(R (R Z7611 u40 40) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4507 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1406,(R (R Z5623 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2175,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2175,Z2175⟩,⟨(R u127 Z3042 127),(R (R Z7769 u40 40) u44 44),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨(R Z959 u20 20),Z5007,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6234 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2333 45),(R Z7345 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3733,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1135,Z5212,Z1135,Z1135⟩,⟨(R Z1817 u103 103),Z6731,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z503,Z4202,Z503,Z503⟩,⟨Z1304,Z5459,Z1304,Z1304⟩,⟨Z1969,(R Z6866 u44 44),Z1969,Z1969⟩,⟨(R u56 Z2790 56),(R Z7659 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4616 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5672 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2209,(R Z7120 u40 40),Z2209,Z2209⟩,⟨(R u127 Z3242 127),(R Z7793 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1024 84),Z5062,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1653 u80 80),(R (R (R Z6322 u16 16) u44 44) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2397 45),(R (R Z7411 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3810,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1167,(R Z5239 u103 103),Z1167,Z1167⟩,⟨Z1852,Z6761,Z1852,Z1852⟩,⟨(R u49 Z2577 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z522,Z4314,Z522,Z522⟩,⟨Z1344,Z5521,Z1344,Z1344⟩,⟨Z2067,(R (R Z6934 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2893,(R Z7697 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4704 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,(R (R Z7189 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3325,(R (R Z7814 u40 40) u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z4952,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2291 u124 124),Z7245,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3642,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1050 29),Z5118,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1737,Z6450,Z1737,Z1737⟩,⟨Z2478,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨Z1199,(R (R Z5283 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u45 Z1885 45),Z6803,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7577 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z558,Z4426,Z558,Z558⟩,⟨Z1381,(R Z5590 u103 103),Z1381,Z1381⟩,⟨(R Z2157 u44 44),(R (R Z7021 u44 44) u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7742 u40 40),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z921 84),Z4986,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),Z6114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3684,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1108,Z5158,Z1108,Z1108⟩,⟨Z1782,(R Z6570 u40 40),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,⟨(R u84 Z1238 84),(R Z5435 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1954,Z6853,Z1954,Z1954⟩,⟨(R u56 Z2746 56),Z7637,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z593,(R (R Z4545 u62 62) u126 126),Z593,Z593⟩,⟨Z1410,Z5633,Z1410,Z1410⟩,⟨Z2179,(R (R Z7078 u16 16) u80 80),Z2179,Z2179⟩,⟨(R Z3049 u124 124),(R Z7773 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z968 84),Z5015,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1628 u64 64),(R (R Z6303 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2356 109),(R Z7375 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨Z1139,(R (R Z5220 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1828,(R Z6740 u40 40),Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z507,Z4210,Z507,Z507⟩,⟨Z1323,(R Z5473 u103 103),Z1323,Z1323⟩,⟨Z1973,Z6875,Z1973,Z1973⟩,⟨(R u56 Z2797 56),(R Z7663 u40 40),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z618,(R (R (R Z4643 u62 62) u103 103) u126 126),Z618,Z618⟩,⟨Z1442,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1442,Z1442⟩,⟨(R Z2213 u44 44),(R (R Z7145 u40 40) u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3246 127),(R (R Z7799 u40 40) u44 44),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1028 84),(R (R Z5071 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1657 u80 80),(R (R Z6330 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z354 8),Z3826,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1172,Z5247,Z1172,Z1172⟩,⟨Z1856,(R (R Z6780 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u49 Z2587 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z531,(R Z4338 u103 103),Z531,Z531⟩,⟨Z1349,(R (R Z5530 u62 62) u126 126),Z1349,Z1349⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R Z7706 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z715,Z4910,Z715,Z715⟩,⟨(R u29 Z1475 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2237,(R (R Z7193 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3335,(R Z7820 u44 44),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R (R Z7831 u44 44) u64 64),(R u1 Z11 1)⟩,⟨Z722,Z4922,Z722,Z722⟩,⟨(R u93 Z1485 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R (R Z7199 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨(R u8 Z152 8),Z3614,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u84 Z1033 84),(R Z5094 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6343 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z7421 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3832,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1181,(R (R Z5256 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1861,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2603 113),Z7509,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,(R (R Z4364 u62 62) u126 126),Z544,Z544⟩,⟨Z1355,(R Z5543 u103 103),Z1355,Z1355⟩,⟨(R u45 Z2096 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2946,(R (R Z7711 u40 40) u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4958 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5994,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),(R Z7258 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z5127,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,Z6470,Z1753,Z1753⟩,⟨(R Z2486 u80 80),(R (R Z7438 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z466,Z4062,Z466,Z466⟩,⟨(R u56 Z1205 56),Z5298,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1920 u103 103),(R Z6817 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7597 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,(R (R Z4462 u62 62) u126 126),Z563,Z563⟩,⟨Z1389,(R Z5600 u103 103),Z1389,Z1389⟩,⟨Z2164,(R Z7067 u64 64),Z2164,Z2164⟩,⟨(R u60 Z3002 60),(R (R Z7747 u40 40) u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z4995,Z927,Z927⟩,⟨(R u93 Z1581 93),(R Z6138 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z283,Z3712,Z283,Z283⟩,⟨Z1124,(R (R Z5176 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1799,(R Z6614 u40 40),Z1799,Z1799⟩,⟨(R u113 Z2519 113),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,⟨(R u29 Z1261 29),(R Z5446 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,(R Z6859 u40 40),Z1962,Z1962⟩,⟨Z2779,(R Z7651 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z601,(R (R Z4582 u62 62) u126 126),Z601,Z601⟩,⟨Z1416,Z5653,Z1416,Z1416⟩,⟨Z2185,(R Z7094 u64 64),Z2185,Z2185⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7778 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1017 84),(R (R Z5040 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1637,(R (R Z6311 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u109 Z2364 109),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3762,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1144,Z5228,Z1144,Z1144⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z6749 u16 16) u80 80),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2554 113),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,(R Z4222 u103 103),Z512,Z512⟩,⟨Z1333,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1333,Z1333⟩,⟨Z1994,(R Z6893 u40 40),Z1994,Z1994⟩,⟨(R u56 Z2844 56),(R Z7668 u44 44),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4668 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z5711,Z1451,Z1451⟩,⟨Z2220,(R (R Z7157 u44 44) u64 64),Z2220,Z2220⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7804 u40 40),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3366,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4926,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,Z7215,Z2275,Z2275⟩⟩,⟨⟨Z176,Z3618,Z176,Z176⟩,⟨(R u84 Z1037 84),Z5104,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6354,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R Z7426 u16 16) u40 40) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z429,Z3859,Z429,Z429⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨Z1866,(R (R Z6790 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R Z7532 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,(R Z4392 u103 103),Z548,Z548⟩,⟨Z1359,(R Z5561 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R Z6981 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2961 60),(R Z7722 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4974,Z883,Z883⟩,⟨(R u93 Z1531 93),Z6055,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),(R Z7275 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨(R u93 Z1088 93),(R Z5140 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1759,Z6510,Z1759,Z1759⟩,⟨(R u113 Z2507 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z473,Z4100,Z473,Z473⟩,⟨(R u8 Z1215 8),Z5424,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1945 u40 40),Z6834,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2720 113),(R Z7608 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z568,Z4492,Z568,Z568⟩,⟨Z1396,(R Z5609 u103 103),Z1396,Z1396⟩,⟨Z2171,(R (R Z7071 u16 16) u80 80),Z2171,Z2171⟩,⟨(R Z3025 u63 63),(R Z7762 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,Z5003,Z954,Z954⟩,⟨(R u93 Z1591 93),(R Z6166 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,⟨Z1131,Z5209,Z1131,Z1131⟩,⟨(R Z1813 u103 103),(R (R Z6716 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z500,(R (R Z4184 u62 62) u126 126),Z500,Z500⟩,⟨(R u93 Z1292 93),Z5455,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R Z6863 u44 44),Z1966,Z1966⟩,⟨(R (R Z2784 u120 120) u126 126),Z7655,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z611,(R (R Z4613 u62 62) u126 126),Z611,Z611⟩,⟨(R u60 Z1423 60),Z5658,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2189,(R Z7111 u44 44),Z2189,Z2189⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7782,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1021 84),Z5058,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1645,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1645,Z1645⟩,⟨(R u45 Z2386 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z343,Z3767,Z343,Z343⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨Z1849,(R Z6756 u40 40),Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,(R (R Z4246 u62 62) u126 126),Z518,Z518⟩,⟨Z1341,(R (R Z5501 u62 62) u126 126),Z1341,Z1341⟩,⟨(R Z2000 u40 40),Z6927,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z7672 u44 44) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z671,(R (R Z4701 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1468 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,(R Z7172 u64 64),Z2225,Z2225⟩,⟨Z3318,(R Z7809 u40 40),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),Z4930,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2283,Z7235,Z2283,Z2283⟩⟩,⟨⟨(R u84 Z183 84),Z3633,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1041 84),Z5115,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1734,Z6403,Z1734,Z1734⟩,⟨Z2472,(R (R Z7430 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1196,(R (R Z5275 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1870,Z6797,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R Z7565 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z555,Z4421,Z555,Z555⟩,⟨Z1374,(R (R Z5579 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2136,(R (R Z7009 u40 40) u44 44),Z2136,Z2136⟩,⟨Z2992,(R Z7734 u44 44),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),Z4981,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,⟨(R u45 Z2312 45),(R Z7291 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z258 8),Z3680,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1102,Z5150,Z1102,Z1102⟩,⟨Z1763,(R Z6538 u40 40),Z1763,Z1763⟩,⟨(R u113 Z2511 113),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,⟨(R u84 Z1228 84),Z5432,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1950 u40 40),(R Z6848 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2737 56),(R Z7631 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4508 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1407,(R Z5625 u103 103),Z1407,Z1407⟩,⟨Z2176,(R (R (R Z7075 u16 16) u44 44) u80 80),Z2176,Z2176⟩,⟨(R u127 Z3043 127),(R Z7770 u40 40),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),(R (R Z5010 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6294 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2334 45),(R Z7354 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3735,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1136,Z5213,Z1136,Z1136⟩,⟨Z1818,(R (R Z6733 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2530 49),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z504,Z4204,Z504,Z504⟩,⟨Z1307,(R (R Z5462 u62 62) u126 126),Z1307,Z1307⟩,⟨Z1970,(R (R Z6868 u44 44) u64 64),Z1970,Z1970⟩,⟨(R u56 Z2791 56),(R (R Z7660 u40 40) u44 44),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z615,(R Z4627 u103 103),Z615,Z615⟩,⟨(R u60 Z1432 60),(R (R Z5678 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2210 u44 44),(R Z7121 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3243 127),(R Z7795 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1025 84),Z5064,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1654,(R (R (R Z6323 u16 16) u44 44) u80 80),Z1654,Z1654⟩,⟨(R u109 Z2409 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3811,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1169,Z5240,Z1169,Z1169⟩,⟨Z1853,(R (R Z6764 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z525,Z4318,Z525,Z525⟩,⟨Z1345,Z5522,Z1345,Z1345⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6935 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),(R Z7698 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4904,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),Z5733,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,(R (R Z7190 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3327,(R (R Z7816 u40 40) u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3401,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,Z4953,Z776,Z776⟩,⟨(R u29 Z1502 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2292 u124 124),(R Z7247 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z218,Z3644,Z218,Z218⟩,⟨(R u29 Z1051 29),(R Z5119 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1749,Z6454,Z1749,Z1749⟩,⟨Z2482,(R (R Z7434 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1200,(R Z5285 u103 103),Z1200,Z1200⟩,⟨(R u45 Z1886 45),(R Z6805 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7580 u40 40),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z559,(R Z4438 u103 103),Z559,Z559⟩,⟨Z1382,Z5591,Z1382,Z1382⟩,⟨(R Z2158 u44 44),(R Z7030 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2996 u124 124),(R Z7743 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z922 84),(R (R Z4989 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1564 29),Z6118,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3688,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1111,(R (R Z5163 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1783,(R Z6574 u44 44),Z1783,Z1783⟩,⟨(R u113 Z2515 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z489,Z4145,Z489,Z489⟩,⟨(R (R Z1251 u72 72) u120 120),Z5436,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1956,(R Z6855 u64 64),Z1956,Z1956⟩,⟨(R u56 Z2750 56),(R Z7642 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z594,(R (R Z4546 u62 62) u126 126),Z594,Z594⟩,⟨Z1411,(R (R Z5636 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2180,(R (R Z7079 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u60 Z3054 60),(R Z7774 u40 40),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z969 84),(R (R Z5019 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6305 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3758,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1140,Z5223,Z1140,Z1140⟩,⟨Z1834,(R Z6741 u44 44),Z1834,Z1834⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z508,Z4211,Z508,Z508⟩,⟨Z1327,Z5474,Z1327,Z1327⟩,⟨Z1974,Z6878,Z1974,Z1974⟩,⟨(R u127 Z2828 127),(R Z7664 u40 40),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4644 u62 62) u103 103) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1444 84),(R (R Z5691 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2214 u44 44),(R Z7147 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7800 u40 40) u44 44),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z139,Z139⟩,⟨(R u84 Z1029 84),Z5088,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1658 u80 80),(R (R Z6334 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2421 109),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3827,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1173,Z5249,Z1173,Z1173⟩,⟨Z1857,(R (R Z6781 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u49 Z2588 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z539,(R Z4340 u103 103),Z539,Z539⟩,⟨Z1350,(R Z5534 u103 103),Z1350,Z1350⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z6939 u16 16) u44 44) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2933 113),(R Z7707 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4911,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2238,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2238,Z2238⟩,⟨Z3337,(R Z7821 u44 44),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7832 u44 44) u64 64),(R u1 Z18 1)⟩,⟨Z724,Z4923,Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2270,(R (R Z7200 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R u8 Z159 8),Z3615,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1034 84),Z5095,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3847,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1183,Z5259,Z1183,Z1183⟩,⟨Z1862,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z7521 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z545,Z4370,Z545,Z545⟩,⟨Z1356,(R (R Z5549 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2949 60),(R Z7712 u44 44),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4964 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5998 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),(R (R Z7265 u40 40) u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),(R Z5130 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,Z6475,Z1754,Z1754⟩,⟨(R Z2487 u80 80),(R (R Z7439 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,⟨(R u8 Z1209 8),(R (R Z5301 u62 62) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1924,(R Z6821 u40 40),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z7598 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,(R (R Z4463 u62 62) u126 126),Z564,Z564⟩,⟨Z1390,Z5601,Z1390,Z1390⟩,⟨Z2165,(R (R Z7068 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u60 Z3003 60),(R Z7748 u44 44),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,Z4997,Z934,Z934⟩,⟨(R u93 Z1582 93),(R Z6142 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2324 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z290,Z3715,Z290,Z290⟩,⟨Z1125,(R (R Z5181 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1800,(R Z6630 u44 44),Z1800,Z1800⟩,⟨(R u113 Z2521 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z497,(R (R Z4181 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1281 93),Z5447,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R Z6860 u40 40),Z1963,Z1963⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7652 u40 40),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z605,(R (R Z4583 u62 62) u126 126),Z605,Z605⟩,⟨(R u60 Z1417 60),Z5654,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2186,(R Z7106 u64 64),Z2186,Z2186⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7779 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1018 84),Z5042,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1639,(R (R Z6314 u16 16) u80 80),Z1639,Z1639⟩,⟨Z2382,(R (R (R Z7404 u16 16) u44 44) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z310 8),Z3763,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1145,Z5230,Z1145,Z1145⟩,⟨Z1845,Z6750,Z1845,Z1845⟩,⟨(R u113 Z2555 113),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z513,(R Z4224 u103 103),Z513,Z513⟩,⟨Z1335,Z5489,Z1335,Z1335⟩,⟨Z1996,(R (R Z6902 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u56 Z2847 56),(R Z7669 u44 44),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4686 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1453 84),(R (R Z5715 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2222,(R Z7162 u64 64),Z2222,Z2222⟩,⟨(R u127 Z3300 127),(R Z7805 u40 40),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3370,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),Z4927,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,Z7224,Z2277,Z2277⟩⟩,⟨⟨(R u84 Z177 84),Z3619,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1038 84),(R Z5107 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1712,Z6362,Z1712,Z1712⟩,⟨Z2466,(R (R (R Z7427 u16 16) u44 44) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1190,Z5263,Z1190,Z1190⟩,⟨Z1867,(R (R Z6791 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z7536,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,(R (R Z4414 u62 62) u126 126),Z550,Z550⟩,⟨Z1360,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R Z6984 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R Z7731 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z900,(R (R Z4977 u62 62) u126 126),Z900,Z900⟩,⟨(R u93 Z1532 93),Z6062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2304 45),(R (R Z7277 u44 44) u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z249 8),Z3674,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1091,Z5141,Z1091,Z1091⟩,⟨Z1760,(R Z6529 u64 64),Z1760,Z1760⟩,⟨(R u113 Z2508 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z474,(R (R Z4114 u62 62) u126 126),Z474,Z474⟩,⟨(R u56 Z1216 56),Z5426,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1946 u40 40),(R Z6840 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2726 113),(R Z7609 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z573,(R (R Z4505 u62 62) u126 126),Z573,Z573⟩,⟨Z1400,Z5610,Z1400,Z1400⟩,⟨Z2172,(R (R Z7072 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u127 Z3037 127),(R Z7765 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z957 u20 20),(R Z5004 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6174 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2330 45),(R Z7335 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3721,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1133,Z5210,Z1133,Z1133⟩,⟨(R Z1814 u103 103),(R Z6723 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z501,Z4194,Z501,Z501⟩,⟨(R u93 Z1293 93),(R Z5456 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,(R Z6864 u44 44),Z1967,Z1967⟩,⟨(R (R Z2786 u120 120) u126 126),Z7656,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4614 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1425,(R (R Z5661 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2204,Z7115,Z2204,Z2204⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7783,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1022 84),Z5060,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1647,(R (R (R Z6319 u16 16) u40 40) u80 80),Z1647,Z1647⟩,⟨(R u45 Z2393 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3773,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1154,Z5237,Z1154,Z1154⟩,⟨Z1850,Z6759,Z1850,Z1850⟩,⟨Z2574,(R (R Z7477 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z519,(R (R Z4247 u62 62) u126 126),Z519,Z519⟩,⟨Z1342,Z5510,Z1342,Z1342⟩,⟨(R Z2001 u40 40),(R (R Z6932 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z7681 u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4702 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5725 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,(R (R Z7173 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3319,(R (R Z7811 u40 40) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5830 u62 62) u103 103) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2286,(R Z7240 u40 40),Z2286,Z2286⟩⟩,⟨⟨(R u84 Z187 84),Z3639,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1042,Z5116,Z1042,Z1042⟩,⟨Z1735,Z6414,Z1735,Z1735⟩,⟨Z2473,(R (R Z7431 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1197,(R Z5277 u103 103),Z1197,Z1197⟩,⟨Z1871,(R Z6799 u44 44),Z1871,Z1871⟩,⟨Z2628,(R Z7570 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z556,Z4424,Z556,Z556⟩,⟨Z1377,Z5587,Z1377,Z1377⟩,⟨Z2144,(R (R Z7015 u40 40) u64 64),Z2144,Z2144⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7740 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z4982,Z908,Z908⟩,⟨(R u29 Z1554 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z259 8),Z3682,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1106,(R (R Z5155 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1765,(R Z6542 u44 44),Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z481,Z4123,Z481,Z481⟩,⟨Z1229,Z5433,Z1229,Z1229⟩,⟨Z1951,(R Z6849 u44 44),Z1951,Z1951⟩,⟨(R u56 Z2738 56),(R Z7635 u40 40),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4515,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1408,(R Z5627 u103 103),Z1408,Z1408⟩,⟨Z2177,(R (R Z7076 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u127 Z3044 127),(R Z7771 u40 40),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3530,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z962,(R Z5013 u103 103),Z962,Z962⟩,⟨Z1606,(R (R Z6298 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u45 Z2336 45),(R Z7362 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z298,Z3737,Z298,Z298⟩,⟨Z1137,(R Z5214 u103 103),Z1137,Z1137⟩,⟨Z1821,Z6734,Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z505,Z4206,Z505,Z505⟩,⟨Z1321,(R Z5465 u103 103),Z1321,Z1321⟩,⟨Z1971,(R Z6873 u64 64),Z1971,Z1971⟩,⟨(R u56 Z2793 56),(R Z7661 u40 40),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4628 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1440,(R Z5680 u103 103),Z1440,Z1440⟩,⟨(R Z2211 u44 44),(R Z7127 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3244 127),(R (R Z7797 u40 40) u44 44),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1026 84),(R Z5065 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1655 u80 80),(R (R Z6326 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7413 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3817,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1170,Z5242,Z1170,Z1170⟩,⟨Z1854,(R Z6771 u40 40),Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z528,Z4326,Z528,Z528⟩,⟨Z1346,(R Z5524 u103 103),Z1346,Z1346⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6936 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2921 113),Z7702,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z4908,Z696,Z696⟩,⟨(R u29 Z1473 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,(R (R Z7191 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3328,(R Z7818 u44 44),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3412,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4954,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5907,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2293 u124 124),(R Z7249 u40 40),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1056 29),Z5120,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1750,Z6458,Z1750,Z1750⟩,⟨(R Z2483 u80 80),(R (R Z7435 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z460,Z4050,Z460,Z460⟩,⟨Z1201,(R Z5287 u103 103),Z1201,Z1201⟩,⟨(R u109 Z1905 109),(R Z6810 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2664 84),(R Z7589 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z560,Z4442,Z560,Z560⟩,⟨Z1383,Z5593,Z1383,Z1383⟩,⟨(R Z2159 u44 44),(R (R Z7053 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2997 u126 126),(R Z7744 u40 40),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z923 84),Z4991,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1565 29),Z6126,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z267,Z3707,Z267,Z267⟩,⟨Z1114,(R Z5165 u103 103),Z1114,Z1114⟩,⟨Z1788,Z6578,Z1788,Z1788⟩,⟨(R u113 Z2516 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨Z1957,(R (R Z6856 u40 40) u44 44),Z1957,Z1957⟩,⟨Z2753,(R Z7644 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z595,(R (R Z4547 u62 62) u126 126),Z595,Z595⟩,⟨Z1412,Z5638,Z1412,Z1412⟩,⟨Z2182,(R (R Z7080 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 Z3056 60),(R (R Z7775 u40 40) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z970 84),(R (R Z5027 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6306 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2359 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z304 8),Z3759,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1141,Z5224,Z1141,Z1141⟩,⟨(R (R Z1839 u40 40) u44 44),Z6743,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2551 113),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z509,Z4216,Z509,Z509⟩,⟨Z1328,(R (R Z5479 u62 62) u126 126),Z1328,Z1328⟩,⟨Z1975,(R Z6880 u64 64),Z1975,Z1975⟩,⟨(R u127 Z2831 127),(R Z7665 u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4665 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1445,Z5693,Z1445,Z1445⟩,⟨Z2217,(R Z7148 u40 40),Z2217,Z2217⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7801 u40 40) u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨(R u84 Z1030 84),Z5089,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6338 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7417 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z359 8),Z3828,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1177,(R Z5250 u103 103),Z1177,Z1177⟩,⟨Z1858,(R (R Z6782 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z541,Z4350,Z541,Z541⟩,⟨Z1352,Z5535,Z1352,Z1352⟩,⟨Z2083,(R (R Z6940 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z7708 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4912,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2239,Z2239⟩,⟨Z3339,(R (R Z7822 u44 44) u64 64),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38856 ok38856)
