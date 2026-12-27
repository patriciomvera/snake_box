import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 8707745990788493377558) (lf 57349)) (node (lf 127005875364007) (lf 1008885489690476560) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 698134917183275016) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 8707529810309797806088) (lf 15638257831) (lf 15638257831))) (node (node (lf 1677860873) (lf 13087408144) (lf 9076689887159191650340) (lf 1677860873)) (node (lf 61026184060943) (lf 1080981565829988376) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 828747553117241358) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 8781713103371979554824) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 14362632278) (lf 101160438923312) (lf 5435957263)) (node (lf 101716973625493) (lf 123156980039726) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 972868789379727398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913337) (lf 7969732108252646506510) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972893719) (lf 702640708586242064) (lf 9003074058645175894072) (lf 5972893719)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 108862053679174) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 1107966880112836628) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3408225) (lf 9076843001849941131286) (lf 1335435)) (node (lf 3825606693) (lf 11677319192) (lf 3825606693) (lf 3825606693)) (node (lf 1468220762288046086) (lf 891797947497889800) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7449976939) (lf 7305649318299359805448) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 1144003925214478352) (lf 8781695104366632828964) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 123155772080156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528078) (lf 1130522263658627092) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192107241) (lf 6789140486433576091660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731948680) (lf 810742501865848876) (lf 127550328799280) (lf 9731948680)) (node (lf 93696104730989123407757334) (lf 123157516910646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 108862053597232) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 8560117990604973473806) (lf 2089211) (lf 2089211))) (node (node (lf 1286299) (lf 7526974222785304559632) (lf 9076861041537218084932) (lf 1286299)) (node (lf 2056371) (lf 8855355985369596788782) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 134150821412944) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 1062930883168305172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 9076545771971115532324) (lf 10000343173)) (node (lf 11611234443) (lf 963864884028997656) (lf 11611234443) (lf 11611234443)) (node (lf 15638143173) (lf 140747891343368) (lf 15638143173) (lf 15638143173)) (node (lf 132507057873101) (lf 1153012773199069192) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552868493) (lf 139648916504600) (lf 1062940778772693030) (lf 112711552868493)) (node (lf 7583703085) (lf 864776895999770652) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 1107970730551590934) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 95668451377198) (lf 1071986461069115440) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 139651667968076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 17181925424) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 8559964871516177481748) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362313745) (lf 139647641436176) (lf 1108004263508508752) (lf 4362313745)) (node (lf 12953559221) (lf 1008905279020630068) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 6125057705276382412822) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 7969822192339821985828) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 1144014369366392856) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 85221547048972) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 8781478916191355863048) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731956875) (lf 11543273516) (lf 1044926379995037734) (lf 9731956875)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1130534359360454692) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800631) (lf 140746884251660) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 1080969474624847936) (lf 972878680488017976) (lf 10256777027746147745798)) (node (lf 466997) (lf 7084333445201925619756) (lf 466997) (lf 466997)) (node (lf 8389369933) (lf 1130512371275055172) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 6789149498030877360148) (lf 3252619) (lf 3252619))) (node (node (lf 1466531) (lf 9371756716550672252944) (lf 9076861052532334362712) (lf 1466531)) (node (lf 17114325175) (lf 9371909865326282195008) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 6789032397843495747592) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 828744798566744086) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 1153030366324899862) (lf 155659)) (node (lf 1035927981061849222) (lf 774704900767711256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 738675560167014408) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 6789077433839769534472) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 878300893047848976) (lf 1062939679261327396) (lf 79174032212100)) (node (lf 91277957943850287122169894) (lf 123153624596504) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 1130531059349127182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 1153052355618258952) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 15033172035) (lf 1071957873766367280) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1062940781927301158) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 9002749776382260445198) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677893641) (lf 864770297587499024) (lf 1153052358839484472) (lf 1677893641)) (node (lf 94905178124558540946620442) (lf 9371909854331165917228) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 1130531063107223622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 8560117993903508357140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1153051257046138902) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 13690830872) (lf 7046897701) (lf 7046897701)) (node (lf 1761479) (lf 972852292208517128) (lf 1761479) (lf 1761479)) (node (lf 15906726059) (lf 8707601867903835865096) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136398098436) (lf 1597464) (lf 9003074047650059616292) (lf 81000834017453136398098436)) (node (lf 3288719405) (lf 7527046286976412385308) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395921) (lf 1071941933398343700) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990184) (lf 1153011673955860492) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422740499) (lf 918841537910636588) (lf 135247849717808) (lf 3422740499)) (node (lf 105015777091735) (lf 112163071557696) (lf 105015777091735) (lf 105015777091735)) (node (lf 778323) (lf 118757658394672) (lf 778323) (lf 778323)) (node (lf 14020088513050675347516) (lf 140747018469390) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1946329101) (lf 9371648630159615164432) (lf 1062958370958999622) (lf 1946329101)) (node (lf 9224227824150015983770) (lf 8855446057362144362542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 17181139024) (lf 1925351) (lf 1925351)) (node (lf 3457321) (lf 140747421122580) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 891802890870849572) (lf 11074117765)) (node (lf 15771984011) (lf 1144008871808172056) (lf 15771984011) (lf 15771984011)) (node (lf 127557845958852) (lf 698139315498287116) (lf 127557845958852) (lf 127557845958852)) (node (lf 132507057823917) (lf 972852292208689160) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552966797) (lf 13087506460) (lf 140748628820006) (lf 112711552966797)) (node (lf 4362477585) (lf 918820091528314908) (lf 4362477585) (lf 4362477585)) (node (lf 64327403610181) (lf 137999715532836) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 1153022669072302092) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371656237060) (lf 1008905283517022260) (lf 1099009158747635760) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1015892) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 101160438923291) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 1153003977911222292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509764625) (lf 774698306382430224) (lf 1099005860212703312) (lf 6509764625)) (node (lf 12685058205) (lf 1080962874937835572) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 1130538761970434152) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 738672807629848598) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 9076626836764408348708) (lf 4765048839)) (node (lf 103915460010125) (lf 1008911876090232856) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1130531059214909452) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090799) (lf 8560181037701221892104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222795) (lf 12080930868) (lf 8707836071577133973542) (lf 11745222795)) (node (lf 64325255864341) (lf 11543412780) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 140748495478820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 9003074034455920082956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145159) (lf 963882481382768716) (lf 1098979471933440056) (lf 118209782145159)) (node (lf 4362543129) (lf 8264952087519248678956) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 1130522266879852612) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 8560036929110215540756) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499013) (lf 8265006115321614434320) (lf 8781713156148537688168) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 1080976068271833164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 639585917098639368) (lf 7986815079) (lf 7986815079)) (node (lf 3293511) (lf 1107967979624464406) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1098960780235767830) (lf 1204357)) (node (lf 2617548809) (lf 864776894657298456) (lf 2617548809) (lf 2617548809)) (node (lf 11953940565910645915652) (lf 85221278351368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 8707538817509052563464) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 89619862028304) (lf 140748494864420) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 94568469331996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13624729743) (lf 738675560972320788) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695729) (lf 666609713886167052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473609) (lf 1015843) (lf 107757508788272) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1098969578946330662) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862825560) (lf 8560036925811680657422) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48929945329673) (lf 1080943082922508304) (lf 1153030369411907652) (lf 48929945329673)) (node (lf 1548443) (lf 1144008871808827436) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 1130538759688732742) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424537) (lf 8560172037099036901396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 7231871364596804927524) (lf 4630585349)) (node (lf 7046832137) (lf 16107044888) (lf 7046832137) (lf 7046832137)) (node (lf 15503909063) (lf 1130531058946473992) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 747672308155727880) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 100066497314840) (lf 1153055656032239652) (lf 95118293049483)) (node (lf 4362477615) (lf 7084360458003596869660) (lf 4362477615) (lf 4362477615)) (node (lf 1513262256791060496) (lf 738675561106538518) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986913395) (lf 828739301008605196) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 1008900880973979692) (lf 1098997064119550000) (lf 12013723795)) (node (lf 100617327796375) (lf 131954281152576) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 129752774836272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 9003074035555431710734) (lf 2089087) (lf 2089087))) (node (node (lf 846763051944411276) (lf 100065222246416) (lf 1153049061244076102) (lf 846763051944411276)) (node (lf 4362575901) (lf 864790090139303988) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 1062968266563715099) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 1153040261795479572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 1062939679261065252) (lf 13221798021)) (node (lf 59926672416805) (lf 1144009971319816216) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557845958792) (lf 1130494775330652172) (lf 127557845958792) (lf 127557845958792)) (node (lf 1080994218402152620) (lf 1098953083654111240) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7527046286980976582794) (lf 918841536836894748) (lf 8707691956389057855526) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 1008892084881096732) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 1130512369127571492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654324) (lf 9076680866765797359628) (lf 16443654324) (lf 16443654324))) (node (node (lf 85771907383428) (lf 864791194952532022) (lf 140753998102576) (lf 85771907383428)) (node (lf 4362543159) (lf 14362312790) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1044936279022436408) (lf 1810525) (lf 1810525)) (node (lf 141303419248833) (lf 7305649324896429572116) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1297089471120080912) (lf 7084333429808762830864) (lf 1099008059235991632) (lf 1297089471120080912)) (node (lf 8523358271) (lf 1144014369366638646) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 1130537662727225452) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 8781388851895389683734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 7969876235535350530084) (lf 13355786375)) (node (lf 846771849111306380) (lf 1080976068271767576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 1107970729880502284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735727) (lf 1071931485487497224) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9346855575561) (lf 12885450816) (lf 9003056034351061729318) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 11543740460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 828753601303609382) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365782) (lf 6051198666989325418510) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963870385950048390) (lf 123151745450051) (lf 8781623057767711047736) (lf 963870385950048390)) (node (lf 105565532897460) (lf 9371765739143089799212) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338135) (lf 1130533261996294212) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 882786895388868628) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682631049378) (lf 7896125277042280857616) (lf 1153052362060709992) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 1008918475039309900) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 9076437670186895654920) (lf 7449927751) (lf 7449927751)) (node (lf 3440973) (lf 7969822184643240591382) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 9076770944255903072278) (lf 1204359)) (node (lf 7046832167) (lf 1080949679992307736) (lf 7046832167) (lf 7046832167)) (node (lf 15369543813) (lf 882780298318929928) (lf 15369543813) (lf 15369543813)) (node (lf 16175145191) (lf 1153003977105915912) (lf 16175145191) (lf 16175145191))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 9002983975657512042532) (lf 1155085)) (node (lf 105015105872015) (lf 105563585773596) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845455) (lf 137998641790996) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992432) (lf 7969669056758351577100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79724190736521) (lf 17046683715) (lf 140750642249776) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 105565330604086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332377) (lf 101165472088112) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693417238545760312) (lf 1044913185855242254) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5973155865) (lf 6346382602065745772560) (lf 8707836088069808390212) (lf 5973155865)) (node (lf 1564827) (lf 7896071250339426730030) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 127553751547984) (lf 843877) (lf 843877)) (node (lf 3244321) (lf 9002902902068126203924) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 3154485291) (lf 810742494416699416) (lf 3154485291) (lf 3154485291)) (node (lf 13356277897) (lf 1130534357481406472) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930605) (lf 7969741112153366380552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743109) (lf 117660831105048) (lf 891803990382477350) (lf 95117487743109)) (node (lf 62126769446959) (lf 8855247889082935050268) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078755344) (lf 85222218137622) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577880275) (lf 1044912086343614476) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 1144008874291871788) (lf 1071984262045827120) (lf 1220629)) (node (lf 135802505322663) (lf 117661435084876) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 138005084799024) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 6789077440436839301140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8117414155484147122316) (lf 117657408552976) (lf 1153056757825585222) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 918833285667848244) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1130537661385048152) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 9003074038853966594068) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 140748494602276) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 1008905279020367896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 882790748511567884) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 828737103596027912) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9961448974183116652550) (lf 1080953531236483100) (lf 891803991053746214) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 9371909845535072895004) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 1044925283906158628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800691) (lf 972854491232206860) (lf 8523800691) (lf 8523800691))) (node (node (lf 98966516703364) (lf 105564055699520) (lf 1153029269094957112) (lf 98966516703364)) (node (lf 3825655833) (lf 139653010145376) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 1130537659237564472) (lf 6510321693) (lf 6510321693)) (node (lf 1157564758318907584) (lf 8707601874500905631764) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 319523) (lf 7084360451406527102992) (lf 140753863868496) (lf 319523)) (node (lf 12953575607) (lf 1144014369366966326) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 1130538762775740532) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 7305658333195195957270) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 891802891542118436) (lf 11208417415)) (node (lf 1062952877763625100) (lf 123151745450008) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 1130493675953225742) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 9076770936559321677832) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973577) (lf 13691805772) (lf 1153052357631524902) (lf 1140973577)) (node (lf 134702322573477) (lf 105564793733166) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050110474928310) (lf 738668407435853838) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 31337759301653) (lf 1080987063388209219) (lf 8707908139066776682552) (lf 31337759301653)) (node (lf 516157) (lf 8855301941074556616748) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 1130537660042870852) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 1044916484390125588) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1080943082922999824) (lf 9076897092324469669996) (lf 1368103)) (node (lf 140750441906360) (lf 131949717749844) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 666607514862911496) (lf 6912794663) (lf 6912794663)) (node (lf 3211601) (lf 9002839852772854530070) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 9076680872263355498518) (lf 90117)) (node (lf 819750800901554310) (lf 1080943083728535568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1614019) (lf 698136016694919176) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 9002677715489687502856) (lf 16577847527) (lf 16577847527))) (node (node (lf 9739988966106397196292) (lf 774698305241579536) (lf 1153030367264423972) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 117656066375704) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 882790748645785614) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 9003074032256896827400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398543) (lf 14362001475) (lf 972878680487821360) (lf 44533509398543)) (node (lf 134702591025317) (lf 131953073193006) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1130522264866586662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815065) (lf 8560027918612425900046) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759301641) (lf 9663873040) (lf 9076861034940148318264) (lf 31337759301641)) (node (lf 516139) (lf 918828890305691692) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 138001997496390) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 7231952420594004721684) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3440993) (lf 1153049058022850582) (lf 1597579)) (node (lf 3288637449) (lf 12080021528) (lf 3288637449) (lf 3288637449)) (node (lf 1468229558381068294) (lf 1130512367248523272) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 109412288176133265261412394) (lf 738665111048454152) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 81000833945388945089052676) (lf 89620666875928) (lf 9003056033251550101540) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 131951865233436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783495310) (lf 1044920335634071572) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363565) (lf 738667310071709708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731932296) (lf 819749701120606252) (lf 129749620490288) (lf 9731932296)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034163414) (lf 138001997414448) (lf 15034163414) (lf 15034163414)) (node (lf 2056435) (lf 9002839848374808018958) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 702640712344371216) (lf 1153051260133146692) (lf 1269907)) (node (lf 1400987) (lf 963865983540953134) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 138005084799056) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1071938082557263892) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 1153012775078117412) (lf 11074084997)) (node (lf 15772000427) (lf 1008900880973791256) (lf 15772000427) (lf 15772000427)) (node (lf 14564237449) (lf 140754333794312) (lf 14564237449) (lf 14564237449)) (node (lf 132507057873069) (lf 828737101985349640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049477) (lf 10469269532) (lf 1071947978161651750) (lf 95118293049477)) (node (lf 35737416605713) (lf 8265006121918684200988) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 747687708499165220) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 828739302619283468) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 98966985932852) (lf 1099008059235991600) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 14362001492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 882806692436803640) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 8707538824106122330132) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509797393) (lf 6715389541134645952528) (lf 140751984590928) (lf 6509797393)) (node (lf 12953559213) (lf 8855446060660679245876) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 1071984265065775208) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 738672805482364950) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 8560118002699601379364) (lf 4764852231)) (node (lf 95119232770189) (lf 918839882200645656) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 972862741059141644) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 9002839845076273135624) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96216999387271) (lf 13087637548) (lf 1071947978161913894) (lf 96216999387271)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1098968479434702884) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 8707836057283482812428) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 105564056027200) (lf 1044936275599687736) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 107762542051396) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 819734302656217104) (lf 1153051261475323992) (lf 1351717)) (node (lf 17114325167) (lf 8855446067257749012544) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 630578719991365640) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 82468741185558) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 972859988790345750) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 783712100156669976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 819744752043212816) (lf 1071946878650286116) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 131949717749784) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472097464460) (lf 1062934733740933134) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 639588116121894924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 15033983072) (lf 1098979471933243440) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 112162266251316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1130533259983028262) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852597305) (lf 9076536752677232869390) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410069) (lf 918813493921251344) (lf 9076897063737167347768) (lf 3825410069)) (node (lf 1564861) (lf 8855446056262632734764) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 1130533262130511942) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 8707691946493453205524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1153052356557783062) (lf 1089541)) (node (lf 7046733833) (lf 688152) (lf 7046733833) (lf 7046733833)) (node (lf 1892551) (lf 972862740790706184) (lf 1892551) (lf 1892551)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 94568939094040) (lf 9076861023945032040484) (lf 86321394720907)) (node (lf 35737416622125) (lf 7895981168451274506268) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418129) (lf 1098963531162615828) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541484) (lf 7969741114352389636108) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 94568939421740) (lf 17180524592) (lf 10134659219)) (node (lf 101717107859607) (lf 12885590080) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 138003205521456) (lf 778315) (lf 778315)) (node (lf 14020088513050675216444) (lf 8560262105793049591822) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85837127663780156267462668) (lf 94567664025616) (lf 1098987168514834502) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 9371954891426951331886) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 17181925456) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 8560262109091584475156) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 90165322580004) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 864786790262095896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118760544960648) (lf 698140415009931276) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507057627309) (lf 1044909887320358920) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6346382602072256233604) (lf 774708756574732316) (lf 828753596270444582) (lf 6346382602072256233604)) (node (lf 7583834161) (lf 8855355975473992138780) (lf 7583834161) (lf 7583834161)) (node (lf 48933972254741) (lf 828752501791981604) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 882782498147827724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 1080962877555081268) (lf 1108016358136594480) (lf 99516339626131)) (node (lf 3825655861) (lf 17046683732) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 101165472284728) (lf 2056395) (lf 2056395)) (node (lf 141304358904033) (lf 6125057704176870785044) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6510092313) (lf 7895981161854204739600) (lf 1108013059601662032) (lf 6510092313)) (node (lf 12684992669) (lf 8265006136212335362102) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 140753058881640) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 7969732112650693017622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 1153022670682914852) (lf 9597689991)) (node (lf 130304812884133) (lf 1080969471201902616) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1062934733606715404) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 972852292208951304) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 12215148598) (lf 9002983976757023670310) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 117659287601196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 140754334023716) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323415) (lf 9076861010750892507148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100065692762246) (lf 1008918473160097859) (lf 1107986671322398776) (lf 100065692762246)) (node (lf 466969) (lf 8855247897879028072492) (lf 466969) (lf 466969)) (node (lf 14832738461) (lf 1044942876092203076) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 8707610881700160389140) (lf 3482023) (lf 3482023))) (node (node (lf 125906229502117) (lf 8855301925681393827856) (lf 9003074085033454960744) (lf 125906229502117)) (node (lf 141300197744825) (lf 112158508220492) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 639585919246123016) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 140747555078166) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1107967979624726550) (lf 1335429)) (node (lf 7046750245) (lf 85767544340504) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115943859833552900) (lf 137997836484616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 860263) (lf 8781325793804024987656) (lf 860263) (lf 860263))) (node (node (lf 11476787339) (lf 107212048072720) (lf 8560262117887677497380) (lf 11476787339)) (node (lf 96218744414351) (lf 95667980976156) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 747682760227078164) (lf 16040681615) (lf 16040681615)) (node (lf 62129722499121) (lf 666609716033650700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435957257) (lf 1015875) (lf 972885277557686320) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 131953475846196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 1130537658029604902) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862825528) (lf 1153012773601722382) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846101) (lf 79173158895632) (lf 972885277557784644) (lf 48932092846101)) (node (lf 2056381) (lf 7896017207143898185774) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 140750777180230) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 9002893894868871446548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 7046897673) (lf 1015832) (lf 7046897673) (lf 7046897673)) (node (lf 14430036103) (lf 1062934733338279944) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 6789149491433807593480) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 105564055535640) (lf 1153056755543883812) (lf 112710479093899)) (node (lf 3288719377) (lf 7527082315773431414812) (lf 3288719377) (lf 3288719377)) (node (lf 1513271052884082704) (lf 747682760361295894) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16577896691) (lf 882782497342357516) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1080971124496269356) (lf 1108004263508508720) (lf 14161207443)) (node (lf 135801968418983) (lf 12885917760) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 138004547862576) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 9076861011850404134926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990878240020267148) (lf 105562780467216) (lf 9003074066341757288518) (lf 990878240020267148)) (node (lf 8389140541) (lf 7896071253637961613364) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 1130533263338471512) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 8707908119275567382548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 1071946878650023972) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 819754091852234776) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557845942408) (lf 85221546786828) (lf 127557845942408) (lf 127557845942408)) (node (lf 8855504637150434525356) (lf 1107960283043069960) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980775231620) (lf 89620667334684) (lf 1153022670817132582) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 1080949679992766492) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 90170356006948) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615604) (lf 1153029266142167052) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 98966516703378) (lf 963877534855512118) (lf 882806687403638840) (lf 98966516703378)) (node (lf 4362543159) (lf 139652339056726) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 141304291786976) (lf 738671708118220820) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1297089473536032784) (lf 783705505637187600) (lf 1108015258624950352) (lf 1297089473536032784)) (node (lf 4228309039) (lf 8855401025763917086774) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 1108015261108060268) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9002749780780306956310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 8560172045895129923620) (lf 10134610055)) (node (lf 1062952877763674276) (lf 112158508154904) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 1130538755796418572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 1107960283043332104) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 13087801408) (lf 1153049059096592422) (lf 1140973581)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1130504672680280102) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365750) (lf 6051207674188580175886) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117659959222406) (lf 10939760724) (lf 9002983986652628320312) (lf 117659959222406)) (node (lf 12416630964) (lf 7527136367765052981292) (lf 12416630964) (lf 12416630964)) (node (lf 8523620447) (lf 1071964473856475204) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 891794094777827348) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284114751620) (lf 8855355968876922372112) (lf 9076897090125446414440) (lf 1026915284114751620)) (node (lf 1153027620231151800) (lf 1008923970718318676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 1152999579059339272) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 8560117995003019984918) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1153040261929697302) (lf 1335431)) (node (lf 3825524745) (lf 85770228695064) (lf 3825524745) (lf 3825524745)) (node (lf 1026932878448541828) (lf 882790748243132424) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145189) (lf 6125057697579801018376) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957921293) (lf 1080971122617221136) (lf 9076770951952484466724) (lf 24740957921293)) (node (lf 131404458746023) (lf 112160655638556) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528134) (lf 828747553519894548) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510795824) (lf 1153003977374351372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 79724123619464) (lf 17047249022) (lf 108857020432432) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 112162400469046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 138001057775664) (lf 5973385241) (lf 5973385241)) (node (lf 1024123) (lf 1098956382188994574) (lf 1024123) (lf 1024123))) (node (node (lf 48932092846089) (lf 6641530507245635469328) (lf 8781695121958818873412) (lf 48932092846089)) (node (lf 2056383) (lf 8265006131814288850990) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 138004279394384) (lf 876647) (lf 876647)) (node (lf 3277089) (lf 1153030366190682132) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 7181017131) (lf 864785690750451736) (lf 7181017131) (lf 7181017131)) (node (lf 15638143175) (lf 1130537656016338952) (lf 15638143175) (lf 15638143175)) (node (lf 62129722466349) (lf 8560036922513145774088) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787525) (lf 123156241842200) (lf 91264834207782) (lf 112709673787525)) (node (lf 62125695688721) (lf 7896026204447548293148) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 972862741730230294) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1062926485121531916) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 819750800632234030) (lf 1099005860212703280) (lf 46731190509587)) (node (lf 135801968320663) (lf 123158993305676) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 135250333057072) (lf 1810587) (lf 1810587)) (node (lf 141304358953199) (lf 7231799298206673846292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946361873) (lf 123154966773776) (lf 1044953867785797712) (lf 1946361873)) (node (lf 4094009373) (lf 8855355988668131672116) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 1108004265991782488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473717) (lf 9076861015148939018260) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 90673421184014633310388236) (lf 1144013269854748696) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7969822176946659196936) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 89620667662364) (lf 8560181054193896308774) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 8855446047466539712540) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1130531060825522212) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 1044912086343876620) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 963875884313002048) (lf 891813886658396216) (lf 1237015)) (node (lf 4362543157) (lf 16107143280) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 140749837656120) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 9002749779680795328532) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 810727103401459728) (lf 9003056061838852423768) (lf 1351843)) (node (lf 12953575599) (lf 918839885421969472) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 140754334679156) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 747680006884605974) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 107212047581200) (lf 7969885242734605287460) (lf 13355901063)) (node (lf 1433647) (lf 131948912214040) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1130494775464869902) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 1153040260990173192) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854089) (lf 688195) (lf 1153056755678101542) (lf 26939175854089)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 6789140487533087719438) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48929945346069) (lf 123156242071648) (lf 9003056044246666379320) (lf 48929945346069)) (node (lf 499763) (lf 918828887621337132) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 1107993270875504708) (lf 17114603743) (lf 17114603743)) (node (lf 3178765) (lf 1062930883168043028) (lf 3178765) (lf 3178765))) (node (node (lf 3691372583) (lf 79173159387152) (lf 1153055660864077932) (lf 3691372583)) (node (lf 565315) (lf 9372026971011221946454) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 6789068426640514777096) (lf 16040927463) (lf 16040927463)) (node (lf 3244369) (lf 9076626829067826954262) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 1153029266813255702) (lf 155653)) (node (lf 1035927981531652258) (lf 1143993478646038544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 698139315229851656) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1153002877594271752) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907719) (lf 878296495001272336) (lf 972867685371740196) (lf 9731907719)) (node (lf 61026049777679) (lf 1144031961552699416) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 1130522263255973902) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 9076861008551869251592) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140957193) (lf 14362894422) (lf 1044936275599491120) (lf 1140957193)) (node (lf 134702591025301) (lf 11677958190) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 1044926383417786406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815033) (lf 8707601871202370748430) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945346057) (lf 774698303697911824) (lf 1153051259327840312) (lf 48929945346057)) (node (lf 516123) (lf 9371864818334892130348) (lf 516123) (lf 516123)) (node (lf 6510338129) (lf 972886377069330459) (lf 6510338129) (lf 6510338129)) (node (lf 3260687) (lf 828743700665794580) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3473761) (lf 9003074039953478221846) (lf 1335443)) (node (lf 7046832165) (lf 12214255640) (lf 7046832165) (lf 7046832165)) (node (lf 12027736550504384708614) (lf 85221278613512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 7969732104954111623176) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 1335320) (lf 9076843009546522525732) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 10469998620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 1130531059751780372) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363561) (lf 7969732107153134878732) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 864785697394393132) (lf 130849266335792) (lf 1204243)) (node (lf 101717107957911) (lf 12214829110) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 10402529328) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 9076626824669780443150) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 8855139796094808195088) (lf 972886377069412422) (lf 1269899)) (node (lf 2056363) (lf 1080959575597416494) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 135250333057104) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 1098959680724140052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 828752495148138532) (lf 13221568645)) (node (lf 11745452171) (lf 1080958476085461016) (lf 11745452171) (lf 11745452171)) (node (lf 15637979273) (lf 698136016963354636) (lf 15637979273) (lf 15637979273)) (node (lf 130307900154029) (lf 882780298319101960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093893) (lf 10940022812) (lf 1098969576328527910) (lf 112710479093893)) (node (lf 62126769446957) (lf 8855301932278463594524) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309182611) (lf 1130494776941264932) (lf 16309182611) (lf 16309182611)) (node (lf 8389566549) (lf 8707691942095406694412) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980732527781374738436) (lf 107214463991860) (lf 1108015258624950320) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 15033172052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1130511270958104632) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 9002686729286012026900) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6510092317) (lf 7084324422609508073488) (lf 1062977062656868432) (lf 6510092317)) (node (lf 12953559197) (lf 1008905280899776564) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149)) (node (lf 3522871) (lf 6789140491931134230550) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 8707691955289546227748) (lf 2617434119)) (node (lf 130303739125925) (lf 105558753935384) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 1130522263121756172) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 1153022668803866632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731956871) (lf 11678277678) (lf 140748629082150) (lf 9731956871)) (node (lf 31339638464533) (lf 105564659515436) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1130537657895387172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 9076842996352382992396) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312262) (lf 1144019869408149568) (lf 1062950674377605176) (lf 10256777044238889312262)) (node (lf 4362543129) (lf 8264925065921484406828) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 972885277557686299) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 747678907372978196) (lf 3350935) (lf 3350935))) (node (node (lf 3557138469) (lf 819734305340571664) (lf 9076897081329353392216) (lf 3557138469)) (node (lf 1581121) (lf 1080969472007602240) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 972859988790083606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1044917583902015510) (lf 1106053)) (node (lf 3288653861) (lf 810733698323546136) (lf 3288653861) (lf 3288653861)) (node (lf 11953940565911115702338) (lf 747682759421771784) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15503777959) (lf 675614716265152520) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 1098968476817162276) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1144046255204073496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 140754333843470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 639588118269378572) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 16107044931) (lf 1107986671322202160) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 12080283700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 1071947981182058534) (lf 5973401685) (lf 5973401685)) (node (lf 7852466233) (lf 1153011674090078222) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972893717) (lf 79170474541072) (lf 1153055657374416952) (lf 5972893717)) (node (lf 1548467) (lf 1008900882853265452) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 1130534361642156102) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162391) (lf 9002839851673342902292) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3195235) (lf 747687701318516772) (lf 872488965)) (node (lf 3825606665) (lf 14362001432) (lf 3825606665) (lf 3825606665)) (node (lf 1630343) (lf 1130522262853320712) (lf 1630343) (lf 1630343)) (node (lf 15772246187) (lf 9076536749378697986056) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 95668450738200) (lf 1153051257985663012) (lf 95117487743115)) (node (lf 26941189365777) (lf 8855211860285916020764) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192721) (lf 1130537656821645332) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 8560036924712169029644) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 963864889196724268) (lf 1044953867785797680) (lf 12013707411)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 127553751547952) (lf 778267) (lf 778267)) (node (lf 14020088513050138345532) (lf 9002983963562884136974) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 103914386137229) (lf 95667175669776) (lf 1107994367903793222) (lf 103914386137229)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1044953871208480856) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 8707836061681529323540) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 972867685371478052) (lf 11074183301)) (node (lf 1417261) (lf 918829986595848216) (lf 1417261) (lf 1417261)) (node (lf 127556637982856) (lf 738675560435449868) (lf 127556637982856) (lf 127556637982856)) (node (lf 130307497500845) (lf 1062924286098276360) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7526974222789667537028) (lf 810737553593761820) (lf 7969822193439333613606) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 918820094212669468) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610133) (lf 882795697320525860) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443654372) (lf 7969876222341210996748) (lf 16443654372) (lf 16443654372))) (node (node (lf 99516339626117) (lf 98966986260532) (lf 140753461166128) (lf 99516339626117)) (node (lf 31339772813337) (lf 123159664394326) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 138001057972280) (lf 1663131) (lf 1663131)) (node (lf 141304358904001) (lf 738671705970737172) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6510092305) (lf 8855211853688846254096) (lf 140753058463824) (lf 6510092305)) (node (lf 1564735) (lf 7896125297933001785398) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 140754334580840) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 8560027923010472411158) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 7305793448880598712356) (lf 10134560903)) (node (lf 130303739076749) (lf 105561438289944) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1071941932861472780) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 1044909887320621064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783705509597364358) (lf 13087719478) (lf 1153040263003439142) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 123156845821996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 91269867372582) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 1153051256375050252) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117657878806662) (lf 1080976073842098252) (lf 140749837041720) (lf 117657878806662)) (node (lf 106115288719541) (lf 810742499248603180) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160135041180) (lf 1130531062973005892) (lf 123160135041180) (lf 123160135041180)) (node (lf 3514795) (lf 9002758786880050085908) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436549) (lf 9371810759746200797200) (lf 9076861061328427384936) (lf 125906229436549)) (node (lf 141300197728441) (lf 9371909871923351961676) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 8559928836122088685576) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 7231952421693516349462) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 140747555340310) (lf 1597573)) (node (lf 3825606695) (lf 963856087935844376) (lf 3825606695) (lf 3825606695)) (node (lf 15369609413) (lf 828747552714588168) (lf 15369609413) (lf 15369609413)) (node (lf 860261) (lf 9002686722688942260232) (lf 860261) (lf 860261))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 8707836070477622345764) (lf 13624270987)) (node (lf 131403384971431) (lf 98966515908636) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966907023) (lf 1130494775867523092) (lf 14966907023) (lf 14966907023)) (node (lf 62129454063665) (lf 1153002877862707212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 1597564) (lf 1044942872669356080) (lf 44533509398537)) (node (lf 1499191) (lf 12080611380) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1130538757541249062) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862694456) (lf 828740400520232974) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825410057) (lf 1143993478645219344) (lf 1107993268392165444) (lf 3825410057)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 140752589668568) (lf 140754334302278) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522845) (lf 1153029266679037972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 747687703466000420) (lf 2483134469)) (node (lf 10920940896786177097736) (lf 17046683672) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14564253893) (lf 1130533257969762312) (lf 14564253893) (lf 14564253893)) (node (lf 62129722712109) (lf 7305658325498614562824) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 112711552835723) (lf 10939432984) (lf 828753594659766310) (lf 112711552835723)) (node (lf 7583703087) (lf 810733700471226396) (lf 7583703087) (lf 7583703087)) (node (lf 12396716473473078755344) (lf 85222217875478) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16443662547) (lf 76971183046668) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 94568939749420) (lf 140751984590896) (lf 14161436819)) (node (lf 135801968418967) (lf 139650862661696) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 138004682096688) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 1153052356020912142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282651873428) (lf 112159850332176) (lf 9076861042636729712710) (lf 990895282651873428)) (node (lf 4094074925) (lf 8265006135112823734324) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1130534362850115672) (lf 1925283) (lf 1925283)) (node (lf 3522863) (lf 9003056024455457079316) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1098968476816900132) (lf 1105927)) (node (lf 59926403915789) (lf 864790088797028376) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 137998104920076) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 140746615554056) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7527046286980976582788) (lf 107212853379100) (lf 8560172046994641551398) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 85770229153820) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 137999715794980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443539636) (lf 9076689873965052117004) (lf 16443539636) (lf 16443539636))) (node (node (lf 98966046916740) (lf 1144021519950659638) (lf 8707746009480191049784) (lf 98966046916740)) (node (lf 3825655833) (lf 131956428636256) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 1062950677531951160) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786944) (lf 7969732111551181389844) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1297089473536000016) (lf 783705508321542160) (lf 140753326932048) (lf 1297089473536000016)) (node (lf 8523341879) (lf 9371954895824997842998) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1130538762238869612) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 9076536757075279380502) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 9002893903664964468772) (lf 11208351879)) (node (lf 1062944631225090188) (lf 1144026463994478616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 140747891376140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718443) (lf 140746615816200) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854093) (lf 13690830883) (lf 9076861025044543668262) (lf 26939175854093)) (node (lf 101716973740181) (lf 98967723868206) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 882796796832153638) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 1153003977508569102) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1677910037) (lf 13087244372) (lf 9076770962947600744504) (lf 1677910037)) (node (lf 12886417590) (lf 7896071249239915102252) (lf 12886417590) (lf 12886417590)) (node (lf 8523604055) (lf 1130534361507938372) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 81369229557780) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682161262724) (lf 918813497142902800) (lf 1153055660595642472) (lf 1026919682161262724)) (node (lf 140750441922748) (lf 1080981565829988436) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 5534689829625983565832) (lf 7986798663) (lf 7986798663)) (node (lf 3490125) (lf 8707691947592964833302) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 8707908120375079010326) (lf 1597575)) (node (lf 7046897703) (lf 1144000075715018776) (lf 7046897703) (lf 7046897703)) (node (lf 1630279) (lf 1130511267736879112) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 738665108900970504) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42333143965709) (lf 89619862355984) (lf 1153040262869221412) (lf 42333143965709)) (node (lf 131403384938639) (lf 10469670940) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059348295822) (lf 882790749048438804) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488242360368) (lf 6125057699778824273932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 79724123619464) (lf 783720904101576748) (lf 140750776483888) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 12214501430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 107762541953072) (lf 6510288921) (lf 6510288921)) (node (lf 1040507) (lf 140747018207246) (lf 1040507) (lf 1040507))) (node (node (lf 84628054252196339615170568) (lf 6715317483540607893520) (lf 1153049061109858372) (lf 84628054252196339615170568)) (node (lf 1466539) (lf 918829987132964910) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 129752774836304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 972858889278717972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 8781397866791225835556) (lf 4630814725)) (node (lf 7181033515) (lf 918828887084204056) (lf 7181033515) (lf 7181033515)) (node (lf 14564253833) (lf 1107970729612066824) (lf 14564253833) (lf 14564253833)) (node (lf 68726792233005) (lf 8707610875103090622472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293082253) (lf 131952334995480) (lf 972868784883105830) (lf 95118293082253)) (node (lf 4362477613) (lf 8855256896282189807644) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1044920335768289302) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 1098955282677366796) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 864786796906020910) (lf 1108013059601662000) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 131955086458956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 138005219033136) (lf 1827027) (lf 1827027)) (node (lf 141304358887647) (lf 675621313334919188) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362313753) (lf 131951059927056) (lf 1062968266563715152) (lf 4362313753)) (node (lf 8389107757) (lf 918833288352202804) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 1130538760896692312) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 1153051256911921172) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 7305739405685070168100) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 864791188308672536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 891789696731144204) (lf 1925323) (lf 1925323)) (node (lf 69826572574823) (lf 8560117987306438590472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1215997189231337478) (lf 107212853706780) (lf 1153030367398641702) (lf 1215997189231337478)) (node (lf 16308920467) (lf 1080949680798302236) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 1062939682415673380) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800679) (lf 1098955282677628940) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447000599) (lf 1008911876090257472) (lf 9002902921859335503928) (lf 47832447000599)) (node (lf 4362543157) (lf 139654083887216) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 891820483057057819) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 9076536755975767752724) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 8855247882485865283600) (lf 9076843038133824847960) (lf 1368227)) (node (lf 17114341567) (lf 963875879145603136) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 5239505895649074839560) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 8707610882799672016918) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 8560181053094384680996) (lf 13356032135)) (node (lf 26941189316623) (lf 139646433132568) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 85221681004558) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 8707908112678497615880) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361898505) (lf 1597524) (lf 882806686598234160) (lf 44531361898505)) (node (lf 103916265447573) (lf 11677630510) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 91269867634726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913385) (lf 7305649321597894688782) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677910025) (lf 1144037459110920259) (lf 9076843020541638803512) (lf 1677910025)) (node (lf 499755) (lf 7896125292435443646508) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 1130538759554515012) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 1071938082557001748) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952352403462) (lf 1143993478645710864) (lf 1153056760375722092) (lf 88859811120685952352403462)) (node (lf 581699) (lf 1080987064193646688) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 666607517010395144) (lf 16577798375) (lf 16577798375)) (node (lf 3260753) (lf 1153022669743390742) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3473749) (lf 891795194960723990) (lf 90119)) (node (lf 1035923583015338118) (lf 10469212184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 698140414741495816) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907717) (lf 783715955024183312) (lf 1044925280483409956) (lf 9731907717)) (node (lf 91276186993368266130636814) (lf 1080987063388209176) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 1044920335231418382) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 1153051256106614792) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175837705) (lf 15033720928) (lf 1062950674377408560) (lf 26939175837705)) (node (lf 134702322458773) (lf 139649654702126) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130531060959739942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986683961) (lf 8781388847497343172622) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846103) (lf 810727101253746704) (lf 9003083065844430651448) (lf 48932092846103)) (node (lf 417835) (lf 1080958476085788716) (lf 417835) (lf 417835)) (node (lf 6510288977) (lf 1044943975603830854) (lf 6510288977) (lf 6510288977)) (node (lf 3326223) (lf 7969822183543728963604) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3490145) (lf 9076861016248450646038) (lf 1597587)) (node (lf 3825508361) (lf 12885426200) (lf 3825508361) (lf 3825508361)) (node (lf 12027736550504384708614) (lf 137997836746760) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 8560027915313891016712) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136398098442) (lf 548888) (lf 1153049058962374692) (lf 81000834017453136398098442)) (node (lf 1071961176664227982) (lf 139648446742556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 1062934734143586324) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 8560027917512914272268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 134148203872304) (lf 1543675923)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 16844980272) (lf 761939) (lf 761939)) (node (lf 14020088513050675347548) (lf 1107963581578215438) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286173) (lf 702640715028725776) (lf 1044943972181082182) (lf 1286173)) (node (lf 2056347) (lf 9371909855430677545006) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 138005219033168) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 1107966880113098772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 882795691481890852) (lf 10000375941)) (node (lf 15772016811) (lf 94566321848344) (lf 15772016811) (lf 15772016811)) (node (lf 15638143113) (lf 1130481581190922252) (lf 15638143113) (lf 15638143113)) (node (lf 132507057823949) (lf 74772159791112) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835717) (lf 10469531676) (lf 1107976775717486630) (lf 112711552835717)) (node (lf 62125695672337) (lf 9371810766343270563868) (lf 62125695672337) (lf 62125695672337)) (node (lf 1089988771729391762) (lf 90170355744804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389566517) (lf 9002839847275296391180) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840614172431630340) (lf 963869287243235380) (lf 140753326932016) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 16107044948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 9076473705580984451092) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4362280977) (lf 7527046280379342618640) (lf 1071984262045827152) (lf 4362280977)) (node (lf 12685058221) (lf 9371954894725486215220) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 7305649325995941199894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3473789) (lf 9002839860469435924516) (lf 4764917767)) (node (lf 130303739125901) (lf 963875879145439256) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 1044920335097200652) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 891787498379329544) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 13087653934) (lf 8560262118987189125158) (lf 11745239183)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 1130538757407031332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 1153049057351761932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 112163272949836) (lf 1071957873766563896) (lf 118209782145171)) (node (lf 532537) (lf 7527082324569524437036) (lf 532537) (lf 532537)) (node (lf 15101305037) (lf 972885282054144068) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 7969741118750436147220) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 864770298930003984) (lf 1153055659521900632) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 1008918473160163404) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 6124958618387998687240) (lf 7449944167) (lf 7449944167)) (node (lf 3260743) (lf 1062931982679670806) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1062931982679932950) (lf 1138821)) (node (lf 3825524773) (lf 819740897712504856) (lf 3825524773) (lf 3825524773)) (node (lf 11953940561512599404548) (lf 1130494775062216712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266164902) (lf 7969669054559328321544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 1107975676206120996) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 139646433460248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472097415308) (lf 698140415546802196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695761) (lf 5534689831825006821388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398541) (lf 16107724912) (lf 140749836845104) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1130534359494672422) (lf 48934106603545) (lf 48934106603545)) (node (lf 7047159865) (lf 747675606690611214) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759285257) (lf 963849490866044944) (lf 891820483728162884) (lf 31337759285257)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 1130537660177088582) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277079) (lf 1153022669609173012) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 6789149506826970382372) (lf 1409359877)) (node (lf 7046897713) (lf 15033171992) (lf 7046897713) (lf 7046897713)) (node (lf 15503909063) (lf 1044920334828765192) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 1153011673687425032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 98966985670680) (lf 9076897052742051069988) (lf 112709673787531)) (node (lf 62125695688749) (lf 774704906136551452) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756684) (lf 1107970730417373204) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140753663525096) (lf 1153012773467504652) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 1062968266563715120) (lf 14161191059)) (node (lf 135802102669463) (lf 123158187999296) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 138004279394352) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 9076770939857856561166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572181645) (lf 98965710602256) (lf 140750776565830) (lf 121506572181645)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1130531064315183192) (lf 1892515) (lf 1892515)) (node (lf 3522861) (lf 9002983966861419020308) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 1044925280483147812) (lf 13221666949)) (node (lf 26941055082509) (lf 95663149137944) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874094915720) (lf 747682759690207244) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1080994218402152652) (lf 1071931485487235080) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7527046280383705464964) (lf 864780749122306076) (lf 8560118003799113007142) (lf 7527046280383705464964)) (node (lf 1466419) (lf 963856087936303132) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 891802896575283236) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 8560172032700990390284) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733704834072708) (lf 107214464319540) (lf 140753863868464) (lf 810733704834072708)) (node (lf 3825655861) (lf 131955757547606) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1130522266074546232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358772929) (lf 6789140490831622602772) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1297071878934036496) (lf 774698309066784784) (lf 1071986461069115472) (lf 1297071878934036496)) (node (lf 4362592303) (lf 9371864823832450269238) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 1071986464089030764) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 8707601875600417259542) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 882795692287361060) (lf 11208302727)) (node (lf 130304812884109) (lf 112155823800344) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 1130537656284774412) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734831) (lf 1062924286098538504) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 12886237248) (lf 8707908129171172032550) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 131952938975276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 137999849750566) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310192311) (lf 1153052355886694412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117659959222418) (lf 112163273277516) (lf 8560262128882793775160) (lf 117659959222418)) (node (lf 105565532897460) (lf 7896026213243641315372) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1062957274601717828) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 828743699055116308) (lf 3547567) (lf 3547567))) (node (node (lf 810742502000967812) (lf 918813494458548240) (lf 1153051262549065832) (lf 810742502000967812)) (node (lf 106115624304824) (lf 8855446073854818779212) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 9002650693891923230728) (lf 7986864231) (lf 7986864231)) (node (lf 3391821) (lf 828744800177422358) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8707836062781040951318) (lf 1138823)) (node (lf 3288653833) (lf 1008892084880637976) (lf 3288653833) (lf 3288653833)) (node (lf 13758931077) (lf 1130504670667014152) (lf 13758931077) (lf 13758931077)) (node (lf 925801) (lf 9076473698983914684424) (lf 925801) (lf 925801))) (node (node (lf 7453250302387237781643) (lf 1008895936393117712) (lf 8781623046772594769956) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 100066027552796) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 85222083657748) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992464) (lf 7305586270103599759372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 17046986878) (lf 1071964470836232240) (lf 5436219409)) (node (lf 65424633159703) (lf 139650057355316) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 140754334040102) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 78070694674446) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972893705) (lf 85771570872336) (lf 140750642348100) (lf 5972893705)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 140752589652184) (lf 138003205521488) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178785) (lf 891794095449096212) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 7969741127546529169444) (lf 4630618117)) (node (lf 1400875) (lf 783720896249823256) (lf 1400875) (lf 1400875)) (node (lf 15637995717) (lf 1071941932593037320) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930637) (lf 747672310303211528) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720901) (lf 13086916632) (lf 882796790993518630) (lf 86321394720901)) (node (lf 35737416622097) (lf 8264952078723155656732) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513271053890756624) (lf 882790749182656534) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443662515) (lf 972854491231944716) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 107213927448620) (lf 1062977062656868400) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 13690896460) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 134150821412912) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 675621311187435540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282651873420) (lf 9664364560) (lf 1153051260267364422) (lf 990895282651873420)) (node (lf 4094074909) (lf 864790092823658548) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 1098997064119549979) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 1153049057888632852) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1107975676205858852) (lf 1006706695)) (node (lf 90671650296583557193433100) (lf 963869282075574296) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 828747552983023628) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 7231952413996934955016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 1008895937198424092) (lf 1153029267886997542) (lf 1171471)) (node (lf 16308936883) (lf 8855401011470265925660) (lf 16308936883) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 972867689868099620) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 1153030365653811212) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 918839888039215168) (lf 9002893914660080746552) (lf 810733704834072708)) (node (lf 466999) (lf 15033401440) (lf 466999) (lf 466999)) (node (lf 8389402717) (lf 1071957876786708536) (lf 8389402717) (lf 8389402717)) (node (lf 141304291655872) (lf 8560027921910960783380) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 303139) (lf 6715425569931664982032) (lf 1108016358136594512) (lf 303139)) (node (lf 8523341871) (lf 9372026953419035902006) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1108016360619688046) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 1153011674626949142) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 1153029267752779812) (lf 13355835527)) (node (lf 1062952877763674252) (lf 117653516222488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 738675560569667598) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 8560262102494514708488) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 13690830915) (lf 1153051258119880742) (lf 44531361898509)) (node (lf 134702591025331) (lf 100067235512366) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 1130511269750145062) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 6125057700878335901710) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13745439023113) (lf 117658683932758) (lf 1153040264211398712) (lf 13745439023113)) (node (lf 12886417588) (lf 8265006130714777223212) (lf 12886417588) (lf 12886417588)) (node (lf 15101321431) (lf 1098986071620747332) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 972858889278455828) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 9371864802941729341456) (lf 9076870070726705397868) (lf 8412526040113556504708)) (node (lf 140750441922744) (lf 123153624596564) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 6051198663690790535176) (lf 7986798631) (lf 7986798631)) (node (lf 3178833) (lf 8781478923887937257494) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 9003056025554968707094) (lf 1204363)) (node (lf 7046750217) (lf 11543085080) (lf 7046750217) (lf 7046750217)) (node (lf 1468229559387742274) (lf 891787497707888648) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 107212048400400) (lf 8707908128071660404772) (lf 42334217707533)) (node (lf 855780147877691534) (lf 117658213859356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855441318030) (lf 85222083919892) (lf 130855441318030) (lf 130855441318030)) (node (lf 13577312604388730732592) (lf 738667307924226060) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731948684) (lf 878297596391964716) (lf 118753162035248) (lf 9731948684)) (node (lf 93696104703966975552176150) (lf 117659958689846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691792317210438565912) (lf 138001863180336) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1007723) (lf 7969822180245194080270) (lf 1007723) (lf 1007723))) (node (node (lf 237595) (lf 7084252365015470014480) (lf 9003074065242245660740) (lf 237595)) (node (lf 1466523) (lf 7896125293534955274286) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 130852286480464) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 1044916484390387732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9002758795676143108132) (lf 9463472261)) (node (lf 11745468587) (lf 94563637493784) (lf 11745468587) (lf 11745468587)) (node (lf 15637995657) (lf 1130538755527983112) (lf 15637995657) (lf 15637995657)) (node (lf 110016382146554406048989228) (lf 9002758780282980319240) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479126669) (lf 10939760664) (lf 1044926379994775590) (lf 112710479126669)) (node (lf 3288702993) (lf 9371765730346996776988) (lf 3288702993) (lf 3288702993)) (node (lf 7718215763) (lf 1130537656955863062) (lf 7718215763) (lf 7718215763)) (node (lf 9224480056519836713138) (lf 140746883989516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 1080959579020197934) (lf 140753058463792) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 13691224140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 17181138992) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 7969669061156398088212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509797401) (lf 9664692240) (lf 1098997064119550032) (lf 6509797401)) (node (lf 8389107741) (lf 963869282075836468) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1062977065811017832) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1153055654958497812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 828752496758816804) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 1008906378532012056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 891797947766325260) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 8707691939896383438856) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 11544059948) (lf 972868784883367974) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 95669054717996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 1071946881670430756) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 1107962482066587660) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 1008913531800387648) (lf 1153030368606601272) (lf 10256632912558071889926)) (node (lf 3825639449) (lf 17046683772) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 891820488761327684) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 1153011674492731412) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 810727106085814288) (lf 9003074076237361938520) (lf 1400995)) (node (lf 12819292335) (lf 105561438453824) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 630578717843881992) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 9076545764274534137878) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 9664225296) (lf 9002902910864219226148) (lf 1122313)) (node (lf 61026184060967) (lf 1008923970718318616) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 137998239137806) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762366017710) (lf 1153049057083326472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473615) (lf 14362001443) (lf 891813885987192880) (lf 3288473615)) (node (lf 134702859493557) (lf 117659421818926) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191327264458147414166) (lf 137999850012710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913369) (lf 738668409583337486) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825410071) (lf 131954482577520) (lf 1153049060304551992) (lf 3825410071)) (node (lf 499739) (lf 8265060173910305767468) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 140750642962500) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 1098959680723877908) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360903) (lf 8855401004873196158992) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 1144037459111149664) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 7969660047360073564168) (lf 15638257863) (lf 15638257863)) (node (lf 3342673) (lf 7969876227838769135638) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p35652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c327929d25663aac39f873b0e7a00cc3289205049a18c417c81df046e0e3c11f826508ae00e23d0c1d72496079a3cec3cf07d11da643287678e2a1d8e3b488528bd3155c39340398a12118c360865b090e15442b3875b0daa1b341f7836d05c20c142d58349040a187429184db0852127406b92b7007217a430b8add157a1c9c0fd83d310d61ed414845e98e32214442987670ed22184423872715ba0ad434c403980723b7c0d48eb91d5a08347534039807217a47a682191e9517a60d48e9d04323a7a01cc225007117161fd840e807317140eb85e903ce00e401a8e908bd31e743d0875d0ec61f843ee8eb31f023dcc2f4841f87fa107a759c1a900723da475952b990b61f8295bcb01256b2a4c0df8a20a56714ec2a6848685f34a74755873f0e421764351864f0ca24acc2ec826b07521adc17c86cea56709c41e192750eb527ae0e081bb14d51ca638d8728934b27ac0de89a4a563041408981111d694abe0c4817d032a3ce294eceab0e7a1764351864f0ca2031c23d80b509061dfc39e81a30d9a16ac2db85b90052187494e92ad80d601c424e52a199b20834682529d885a1132393c71b0e4d444e03a8ece9f23328c0c48175185e01b465e4f5d9eba301c0ba8c049ebb06240be8c8e9db71c6c1dc87289d5700cc35185d90ca2193c3a9858b0b1a3aac0d181a507320e8c2a68487018e1b342d585b70b7219fc01480eb053e3b3e03e849c9d571a8c3a9858d0b1649d42ec847b0eff1b343b0c723253900ce35185d90c9e00cc3a98567254d00ce2ec86a30c9e194439e873b0e7e00cc29d854d0b22121c3ad826d0daa0e441f783050d9a16ac30e87610efe36643818da48eff161c3bf8d6b2556328a3bfc5870e063d749558d7a8ec3335c69482251b5900ce39f873d0e421a8c2ec86510c9e00cc23d848304ce09bc2c8854f07521d6c35a83ef05ee1b3a019c73f0e761c842ec86a30c9e1944902824d08c64a842d585b90d6e49cc2b3875b0daa0f0c91083a904ca0fbc182836d0c3a08147678edb00663eac7bb82191ecd00ce01990e7225a08348494033806606a43b0403380661d8675582191d6d00ce086803301521dfc3b087d91ed2444c11290709ed30fec2e1840e9db7437c88f8ed1843246ea767ced11d9e161c28b851d1db63e7c0d48a129d9f3b3c9558edf9ed23d5c1068f789d9f3e44767818d0352285a768c7031dbe161c7ae818d2556285c0d48ed09ebb3e041128f5ca55706342658a789dbf3b7c7d39195035206342658a12a55308fc1d452a18bb21b3294fc5d90d4611dc23e92a1254e1cf494f52a78ea64a962bc8590a5470c0c13852a18d464a842c5873d0ea54a862ec847708fa4a7e366929d8d6a153a94dc23f012603b206ac12b02a10346068800f01a94a66390857f0dde1d1294bc71d0dbe1cca94ac3bd0c7a1cb2796c57b1e593cbe2b0863724213cb6390874f1e4b0f743a34ac38392070c503415982b2285c0e08a6882b306ec0e38ac282a7054c008815887f3076c02185e1060607d21fbc3f907160fda790d20b103d1e4642a87909e3f18443068f211e4a3cbc78f84fb06761bdc38586b31e593c96306870f0e123c94791928d89f64a3289ed12d220a1c1c89e510da21a440c3829132a21b1c3c381910ca5270f8c3a4529183ba0cac104528f83ba1804103528d867649e2945c093052603b2944c5d30c394a1e30486b3065e1bda942c2db07514a0e169833ea503007c0b64f2b825605c2790cf211e561c1478f4f218e0e1c0c79047498e421d2293fc40303b60144014527d8bb611f420d483d90b620f293dc81d0fb91e7e42e879ea4f31acc37b47a3825a0ea23b2c7650f45025e0d280968bcf179c2f4914aa4ef181430682a0a4eb159c939c457090d082e390820b0c0e182c3a452718c160822937c1dd041549b6098816aa4d704ac0b547938ad21e4a934c23f0549493e0d0924ea4cf1c842c0867d0e8d49960ee860d0415498e1e283f4a4c31f6492fc84d0efd49360d0924ca4bb21043c54837909a20da92dc6b30d991ef62b384868edf1dbc3de525990ba1f5a92bc60d04112036437880c8f57218c3d55255a41a2082929c80d10de217a409c829102549463b488108f87204c41487c2a49f15ac926c3c5036d492e3ee881d0f4149261e19232902b1f5c42e8814a40b15ac90247438e421d0a923c6c707721caa922c6250ca1210e421869aa4871ee442a8864a48308fc150523f8b3e1bca91ec76d10d1212630186f2908721b443788428ed71dac42452258776489291dd20b10bd48e61e183eea4630edc9185237818a06da91ac1df03c20ea2919c23f04ed1a7630b869ca4371c6c90d47718ee21efc18e52318e361594363872aa45f1f3c1f447b790c61eda916c4070812153a915c50d097a1352914c4bd09d1483e907869ea44f18e412e52258aca18e4396522385a6488611f83c70751487e38d835d0d8e0fa439487cfa41a1f3a90ec1b703660f240aa521b8aca1caa90cc87907d21f463b787d08f6b1dbc3da482b8eba20ac2ce52178e7221d43d9c84b0f65485614688430f6321bc3d85213825600a2908c69b0e5a483e422920d90c62182905c86f10d948261e083eea40f0f1c1395205834203243c9c3cb036d1db63b68792836b06840da520388b21212900c62f0746153a8ffc45d0935) (ReplayFast.packedGroup 6 0x76418a832f03fa423c3d3932526554d7677f806326b94e0603183fd09be10940b087e5001221343c180d8a6ff421483c81dd0c024a441048fc9065a137c2818a2ca6fb108c9bdc0db26f34c243f253778bfa18729add03526b6417a9bac39d053d4dce82f8447210a1c34383908d211e4dc62e9925a8cd318742dd82470cd20a929adc21520951e363eb885d00d24d6a207c85b0f19055e2078156a6df151427e536d89ee4dae197816ea6d30c141bb536785fa4d9617a83a8a6c7115c25053578c4218fa9a8c30502a54d3630e85d508954d0e2d685af00514d0619283a888ff11fc23c854ea11317c4211440f8222412a0abd08702ae103c9af482d8b561b32207c5bd03ba1804104861d062a103c847935120be4a447e4882d20de17249a09088905b110421b90850ee641e2207c601081d1f8602e932a867316043a4433386660ce41d4415782ae421a3b9c1850bea1f820abc157268618049af46f990ba20b42ce4157a6be4d5c9b186f9211e10dc83790850bfe101484481dd0412081c9a6831507be417c94883231f9213840ab46f9886e41bc01890850ee640d402d821b20be1be43eb885d0eea065c04147738bfe103e0ee93650411055e0c2805919aa334c1fd803101061dd43b9885d10b61f5c3c68505081e10440b1908d08de132c0928ea31ea6011c182802902ae023c0d683a8a6cb0cb49b24ea79d4e020a9b2d35120bd4d8e21d9357a0f24d449ab905ea6c30c143695357a6ae4d7e81a9359842e412a3f0c05d07fa137c21287e10fce216c42087730f1e4d629aec7d710ba4d6e3f1918aa6af01741fe81dd0c024a441048fc9062a0cb4847834509c61f843f3885b10821dcc3c79357210a06149acc083000a058a9abc05d26624d560be8082a6a7007c0695351845a412a9a7c5d10c394d0e2e89342a69b1c1c847534b865a08229a4c4db09be3cac7e453478d4e18729a2d3170c9d4d0e30e93418d4e424237cc3fb0062104428284cb0df242341828f52a67f039c090533d848e0ea2753cea70fad4cee0d68156a67300c428246f98062141484685d30df14cde2e986d2a66b1804948533383ba0822998c031088241ba997c6a521214cb683c908507fa137c210532b87fa17d426e8424a65349e48465327a4b21f8a992c7cb0fd54c8e1828154a6431bd437b86031e594c7e29f8484a58f180c39d92c7263b16c433f44f189e213b42a7531b865e423a98cc651262f16c4366450587f6173426484108a07140c29e8504a62b1acc2ef85baa627132c208530d87f6019c2718345261a058a988c4290a454c3e070811e82c30ff42128161261b0c4c3f343458bea138c212434386860e541a2530b807e04648925309909a1e0a983c011001a05aa982c00d02d90c4e420878e861f0c4c1c6830ea60715f421484fca4af01f492b53018af2164a933c5810cde1d020b9c3e324cd05be0b9801902dd4bfe0ed804903dd4bf61b5836714a94bee22b849c8dab04ac0a746d18daa168c3684659803e02cc90e46558cb2168432a52f98ace123a97bc71b0ac2027c94a863d25eb0974979c8670f5b212c3d64bdf8d8e1b245ef40958946126c04a80ec8f5f1f4c3d752f184720a32977c08d01954bae9758a30a5db22940e388eea5d7071c59852e98b7200a2973c12b02d94b962cf92e38b4219fa970c5410939485e146871d242d4b7e0cc818d1f094b762ed9244a5b71acc96352d98256055296bc08d01d9449604680ce8df31acc36946f58dea16ac37c5123a24644943419120a5ab28c40e48b54a5a7159c95252d1954606ec51852cf87b649a2961c53325854b362bc8591258714dc24d4ac38806159c20d459795864b0a2cac5970a66165243cc56925491f2643c83890fa61f22965c31d10e61f0642a87c0a5931b9436f8a60a58f180c39d86f2a58b100c2ef841aa58728bc0dd8aa0a5834afc96081cd144d4b0651792bf8392071c59752bd865e13fa0dbc1a1036d4aee0e692b78392070c50841c1a56e071c0e08a06a56f289c0dd8a98a54f0234066513d834a0684066510da21a44f2951c1df048200a294fc3db07dd1d763ae87e10845479600d85baa31717e4211c3fd084545d68c5870b0e1245d28c5d18b0e1e479294ec3fd00d21092908c403008a106a7c8c2d307513e0638086ff22dd3dce02781509e97077430385ba9dbf1cfc1f587549d6704cc27684c69d5b15e424e4eab8c0e01bc10349df9d56277c36289da9d571b1c36489fa9d4f21743ba4e9da5721fda748c7e110b61dca436c86d10de200255ecd3913d71bf469e49a58dfa369a430c23f053d214e268884790ca201642a88048fbb1c6c90846b78cfa03b424e42f98b761c8c35c854e80671a8c2ec864f0ca200cc240847708fa1adc3ee87210e7a1cfc94f861708fa120490285d90daa176435182f90f6a319a17cc1a503461a8c42382f90eb616442208cd924fe0c0c1838d2d1aa2328c7c883e703522842423c3c70746078c13847dd8eaa1f743a946b78bb21a8c327803308fa11dc2408651240a1adc3ee87550e7a16442218123108e27ac5514847934a26423eec74f254e162c36a86cd0ec20e6417cc3a305f11ade24085d90d461d6c3a983dd07861c8494f83a307de09c435b81db00a207d23dac5fb0c391ade1e192a285f30f0c951923880731adc36640338bb2)) (q (ReplayFast.packedGroup 6 0xa64149926d0752423e1b983c106e9423601485ad040d4216711843d210a09e4002870f0e061c2482f908f211a3f2627d928684f3388c7e4933100ce424483c427584ea0e3c13c53838a6e1282998c1611c464246848843d210942468489330a69719cc3545091a696388c84890851f92019c21e9078a697388c8489085087a0582848ce23271a1e9c9a5478f8f1e21043c245c38076170a177c01f0195058682580052706423c0b0938a84131894327416185de058482f8e23000a1bf4846909100da335466981dd06560dd41b9820304120fac1f682f70c0e4e229c1c16120be001471187a7271505861b5816085df05847e482ef209600149c1938b843240d29c1ce23000a4e0c82f87a7211e1bf48469385860a1b429c1c22f00094ca6299930d8a6e1272911c3df244541be03781dd1d56181c14a829b272d0586711800502c24214387870320be423c3d3938520691e9e037932c82c305849c644f78f961e9a19dc73b0de905867118161008241e4002806f06763f249c1905f265a423c22186fd20de4234182837302aa0c54092930c867700149c5905f0e0a423c30584f706764ca29cbc209272b0c8c1d440a38352028a9c9c45709154e462be92fa82c305849c6d38d20694e3e301935aa71b00149c2c21920953d4e31291fe82c3388c9c2806f265a423c7a9800520f217ac9c58fc9024e138c0b0538b800a388c037932d211e1bf484681dd19aa334c195820304120dcc1ba860707820bdc1ed938987520a4c24f5387a6120372938c1dd067649c29c2d05f27070014117904aa7031514283537f865601e4935537b865605ba9b9c1dd065a182c102536188ae126a32cc56b0cb14cb60ee932ca6272084401c8631005170e1fd85c326254d7e097854ea6bb4c74378441187f610429adc73b0de1388e711904aa65300143859328a6b3176492d534d8bd6108a9a5d34b00094cc69988004a4f3077493c534b8e06423a9a4c0e900514cc6387905ea4af077419692569023077419d925689cb1394298881110aa206293cc32b24ad388e93c8e22a65f1acc2ef9360a65b182c9a5532584ce0ea2991c67d252549e61188004a117049c0bd816290b712542a7483590ba20d2251c4570a9d127e24f853f09451e0642d8780907f213441f508784a6172423793568faf1d2c3e3c57b0b250e2613e80dc801300240af412990de1f1c1c44005825200140388e2300fa4d7a002c129210e41e4002806f206a01ac77f904b04fa17e40368fc901fe111c842879983024e023bac3dd0e9a0fd20a3c12702f6132c01d8146800b421c00281288ee70f1c18841578d661bc2002c005206a4d6471140059c4601e47e48799210a01d477f80050c0241e402a801b01f2137c0c28cd519a61dd40ab80031ea61dcc1b98375040a0bd417e83db04f60ea414a908b26f642223b9c315065a1dcc847479980f23f240be8005266201d477f80791f92180483c8055003603e43bac3fd19aa334c04187790f961fac1a29089211e422c196837306ea08141e083db052a0ea417a82d71ea61bdc26d8157805e49e40414005800a01bc9ad4005a0be388c0ab8e2300ea3bfc00280fb2095001683c8e230eea421403c8fc909be417c0cd80550fae00140b085f10f32422a3ebd0791c461dd484280791f92417c0cd805501061de43e587eb26591e66300932f26991dd682f877500f2055a3bad05f043640d482f8fc903064cc402a800d003201d477f80f901061ddc3ba884d0f3205440d381cf07ce412a3c5c5d10c4a1a84329477587fa01543ba877910ba1f2c3eb87eb068a423c220878b20dd4c6e2cc8422a4f31de43e587eb08430ff42104ea384f603723c5cf5326e242342e684cf0821055e10d9034825304a407781570f16388a3ddc61d0f5316a4327478b811200fc751810b209504a60ab8e23210e10fc094478983ba495a3c1c041011110961f382c114ce48e45204149878609c2094d07902ae388c843937302521e0c7e49335206a111c222908520de05240448041031a3d4a0a4c5f900d20ff4043818d1ea604ac0a484250fc621743eb87891d4600dc282932321191e26034811920963bfc13e932502d51e0e223818121090bbe0ba8f528253421c0ab8e23088e1114842906f025202240208f53099626320a4c4db09ba4c6c0b84129a10e055c711907926e611148378447210a1e0c094904b266a40d42fc80691d4600dc1fe82ef06e60b840a483052692423421293270a0905262fc80691d4600dc1fe8f53099606a40a4878b10821f9c21284db02dd0bbe034832f264a423c13f932b21161f8c42e87d70a0a423484882358ba6051635287b48253421c0ab8e2320f24dcc222906f0f063a8c01b8087088e42141fe8fc900ce137c09485f9084a1f8c3f3885d10821f5c3c4878f0a0a42340a28f53060a0dcc18a8163024a05520a2c037024e132c0d48144825341e48428fc909be019c843815706920ff481a81dd0c02082418a832d211e140c1a287e7046a1bfc42087a9211a1e3c42581630f7604a409382ef1ea60c1452b4783a0f24dcc222906f088e421408c904b1dfe018c9bf90350bf209f49c08fc926ba4c941b982e10f0649ac7a9478380c60ff401d84cb0a0a423493c84250fc61f9442e884d0f121e0c0a3800901b149e626d84dd211e17f493c53258bf2) (q (ReplayFast.packedGroup 6 0x3e0628492790f4e3f349dc93d690230184308881127ca1c0c3d390809ea33f1c0c0939d1459204600287a50d2a040c0308587096e1fdc3c0806f0c1a081c13d86110e1e1c0c782881124f21e9c7ea4811a52e20447e24f0580be037277bcef720fa111c83d4ef7887a10fc84947a58f4a412421e904c8f4b0184824843f209e16663878703208a1e9c82b44f7a53211ac9f043898e1e4112030c0051e5e018477b84f71e023be4223838889ef00140308ef71df213dc77e85990b0e4c8a2ccc6950d261a347818f0527e23c1a27bcef9087e0e2610c8f0280c30184031800502020e2481684f72072111c22290372062161c3d284b70ff21fdc92c92b9084642242108599207a14349f8840d08d240ea3d2c0050d261a3481d93f1207913de03185eb0d2a108c3f287fb096e160c2c38523206d0e26002810100c2018c84287e526121e942238445071242143f584f702024134823858727a611a48288f5127b23f0a7a8c5f900c63e0414293f120a51e960308005210a1f94984810100c60e2403080050202413c3d293bb20991e968278061000a42143f287fb02021074284858708924f4c25b84630d021a3c344905120a6176c10441fd8b92022c01b8253014a49842e24061800a0404030902d20664f7c2c3843d087e40e434a84b70fee1e049ea87030e123f04820903f2086017c9df80dd050240f2030c00500c2111c21f92f720f63f4c0308447087e111403692e720da41ec00292f71ea221bc955406180c24cd421e93a880c30184002810103fa161c3d2904f1f9a09f40c080dd0f0a1e043cd87f703aa0b2c25b47a5800a161c28482190e061c247e1905720aa4f7482c41fda44a4cd403080050202161c943904f04fa05bc0028315065e42942fb86ff03fa428c85387a50ff612dc94a803326194a1e10c87030e12415c94390549f033e040fe53f18bf61744350861ca7df086484953ed8ad64eca9f5c7050e163c2c78493bf1e194fa643789baa7cf160c2914fd19fa23f529ead03927aa40da9f2d07d0e1e41729ddd0850fca1fec291858327754f8e7b493e1a73612ca9efd033087a40da9e2d3df087a4f129efd07b087241c29eec18127b74efc9138a2ea7b3137c9ebc18114594f56387902ea7a7421474e84b0a7a300ec080808b08d6028a4c7c18109be263a9aec06d26b94f3e1f083a8a79b1fec25c4fd38a123f1c0c0886f145d3f467e88fd7277e3f4a9e5c5db08354f261928170a6bb4d7404453c78d724e3a9e2c44320d93f067e090370e061c248209287207d4f0e2b38484a7833a742595299806e4a629dfc6b3271d4ef62e68410a777185c25b53b9a126138485253b78ce6127a3c3c53f0b2512d634980dd096a1e1c3ff53b58ce6081a9d9c3c503694ec601d8504a75f3f2c26e8fd4a75b4eb47e053a9a752424a9d6cfcd04323f0a9d5c09101994ea610c904ca74f17f40ab53a583ba00a29d1c2d9026d48969129063205e086482253a1806e17ac94c9327084d4e7e29f8590a73b137c2709080a7371fec3ec5271a4e241829ccc5db27254bde2c3907aa52f4a5c97b5397999e33442a7538d8e0a3bea9c5c46b0b894c6e98d85c4a71301b40b6535d802205b293ed27d20b94cd683e903304324122998c45f09414c8e98a9084a63317ac34a8423262b3a7425b530d8d2a1a3485052f7a0d21c0c831529988d63da294bc7070e1e429294ac6950d26427a948c53d0a8a1272945c3df067d49f6824822f20f949c6849822f2099499e0558028a4cb1d441fb52478ad20f240db52378ad206ca912d225043a08bc8165227a54a15e49c15225a09e085481c521d8c0e081a900c70520ad421e2bc92fa9f030c540b74f2f8202045c77c486fa54a15e498648638e363cba42ec1a124392156301935c909b0ef497b40338c4a00ca105c1dd0415212e392920090830ef491348318d0e421a417c40326290d161fe834490531bf47c048278e364a5240ec575252d206e2b592368e5f1c6c39741e783ae079a0d5c19f035510361fd840c88270fec20941fd83b207f239ac71d0e691cde38e87368e671c7439948198e3648923e9c71b248d1cae38d872a884f0ff4213472d8e361cb239cc71d0e711f163e987c48f2b1f4c3ca475f90521d7a404c829104d1fd641488088f9720a43fa47878f961e1a3bcc7cb0ef11fa640e87e88fe7212c3f947b990aa1ee23f7c8630fdd188e4378622902f21bc40b47bf90de1efa3cdc8410f351fee42687fa8efb21743be46239062188a2cec82f0b3914c640c8530902f205c298475f903614c2005c75f0015486e2ec9318a31716c4328508980c64222755c1dd1d553ace2048eb2a1231c84933508580d2462a83cc3db24713c963908f24a0bf100c93e504b80f24a4281ac07525151e4e0d08792826f068c09b46bf8e461afa125c1df04951d0639087408e8b1c843a247478e421d1a103c1dd040d08160ee8204836306840d841b3834206ca0dcc1a1037107de0ed81f683eb076c0fa41f183b607c20f9c1db03e5080e0ee82028837100c20d462f8e4a18ba16fc1e105bd131e20484c683df076c0f74eff877e486a711c07924e133562c0932299a701e499a429987c24a6213cc07d24c905861ce8397067d001666a80051c46334c13c806d210a41e40b0806300d23bfc81a81dd209608bc82f832b0406) (ReplayFast.packedGroup 6 0x123c2cc91ec8a0b14cc280448f887e017a244c0c10849103e021806f15010c562eb81f283a307cc06cc5e10911017e8da805f0f0a021400490ab008645146ea8dd308922a042eb90f503ea036410a918281b3017c8d08009215647841fc830123f23eec2e6803b0e15017e222848f23d900268a28009088a20fa004cc79204e47848d08181228a083487a806f044a47b43009333062a081c13d8221230600f42e7878523a60024799811919a100268f0858703021e1407780090f2e1f540e88ea30a0a069c7dd935123f1002602f8781081e002406c4cd1a342078c8a28eeb04ea1094127846b147931e663c91448f0b33443c24ea389961042668d14518f242ac02187e698f30894106822123da43d46699182907f08948f647858f0a46d4247843f23d909a613481ee891f123c8f04785907e4784799878523a520fe41f8eeb007e1b8a41fc83f1e6601ac04c914518f233448da8439087e46848f691d3084a1a5423589f30d5208640b190f499a347848138c79083a137c2818cd1091e47b2668c099088a46848e9842508d627c2247d145045e08942474c7982164512540c6010bae263e999820703ea488c0f9483fa28a03d481391e1107e46d4281898e92bf178c0fa483f813210e48d091d3084a11ac4da482f87860fbc408c39704ed002e92f800a8fcf01b404447a5808607ba3ccc06f01111e3e2be84fc8f0b161c0808509083a4fa2385c4cb0f1a104237dc089001e03b2371c06b0111187e08c92d68b334784109821d091f42ac8c183f909131c248fc4425891214dc24743138c1a039c10342fd8c961aa214dc29d0c0e49ba0b1c29d2439049637d84c50d7604da019c03300c33cbc0024033806601842cc8efd0c3e3bcc03386e31e02137c14d87a71e160d143f38313093e31e463b806f0c0e41bc999831521163bc402082fd0112047c0c081ad02c604940a7429b8066166477e861f1de61b8c78084df00c23bec0c3849f1df601bc30382071df20a6c1178f030e161094540470b8d4a3c32371c0610066166463c8c77088e3c0c3718efb0f4e3c2c37e8f091fa63c32380d06f093d1b8e0198599093e111c9f58f028c3f00cc2cc8efd00c201bc0028e231e16187c78084471e061b8c303933306564e32371c599093d187e7118f0b0c3e3c0c66987071df5187e7118f0b09ba161c2fa806f0c3e181c9998ef9065608bc77d461f9e0e1a2498a841e8b330184037860d006610fc781843d1e0200143718ef30302081c30f86731df21a542cc8a808c3f3c040c080050b0e489c30f8a7e8dc749e478f459989c208bc2cc8f0a8c3f1384785870f0b334cb477d44b58c523d421f3c3d907e1075601b846b039f12cc3fc87f724b24ae498d41658d2a1a24829415f85a60c22093c60b040d037612385ba8067018401987a70f4a018c00280dd088e334c09387e50846108437193af09be426a093c06f0c02081c13d8101270d0376002810100c200cc3d387a500c601bc06e88110c0e3aac999827b065640c40938423084217ac37190a4824f040403187e526123c147e693e726310376002810100661e94031806101ba424c82685eb08461f94984812704f60a047559096824f3c149bd8fca81bb0014080806100661e9c3d280630b0e166466d8cd9214a037437f906f21463f1c85340dd92be413a019c0050f4a018403781010066111c3008445040e4ccc13d831501ba1b5c71188110cb64fc40939071209a3f2c84a8f0508d21a4c3c087f70965049e08080630b0e049c822905b20ca11a425a412780c61c340cc8fd109be3c143c7816481bb01843d28033088e111430080050202018c38593f101ba41c484d904d212a17d423486932782108a06ed3f10b0e0374834904520b6419499584690d264f343f240dd8e1a1c1c85790b30ba61a9430e4033800a04043d2806300c201bc0ea861f20c6413c1f38033214a182c711820726663f3413d831502fe03743c283130f36057c0e78125024e069c7ab804102a100ce2219073000a04043d280630bea1c0421190a3214e1f943fd870b00664a5484f846909651c2e40887a48c3f018403787a503aa110c002810100c610742f584230fca1fec385861f0d2a08bc259906920b641ac23486fd20ca419c019849e8e17018c2f584230fca4c24080860b1d46081a30fd2012089075600281010c3e4a5c2c3860b1c46081c13d870b20c6413c1f381d48e1717ac38787991f89187e0318005083a0774224906121264134382870b0bd61a5484d9099213a108c305882f277e1f9430f9097107e33422ccd3190b3140c603190571f863c149bc83449f833a742114ef78a86153424e4cd18502198a0eacfcd02fe3c140ea879b0f09257e850930d262a4222408c41d093d1e9603087a510224f1477b895f199e33447e087a721021bf483f90831fa7127c8378fc785fe0fb41bb4fc18c2249f27c0c62b1ea3023c125495f800a1a54081806100de10f4306822f20c249e43d38fcb0f12081c84d832704f61bf47829099213a1e043fb84b308c611a484a80330bb20a94123823f0cad20463d2806100de077400288110b0e3e0483e8601040e4ccc1ef8f5120ba0f9c4af4f5199a61e9c7a8495f8e1a1c1c83f90832102174c9d386b30c3a1d34334874b12bd3e062848061087e3e048318199252e1c3485193db214d)))) (q (q (ReplayFast.packedGroup 6 0x1aa2a3fc55d0d961cbc4239478a8fb0504a16547b86ee0d02a3cc4bd0a1e1352a3bc3e10b021d12a0bc38f28e5490e92182f08feb15543fa9416a8eb15f421984a4854f19f4151c2a7072e0a8aa39c0e70ce60a92413c55524c2209aa38c74b28db19c4a36546f8dae0cfaa36c3e30e8d4a4e33886d7252551ae407920d215d51a605f81b2a8cf1d442ca54658cb607e41ed82a0a8c7182c10254618aae1f4a156c239055a2132a2fc6cb05d951762618136a8b30ed41609458a8b715f421992faa8b30794130545780ea080aa2ac789093d502ea0588648d3f219c30b876b0d3d514e43287b9285b0ed40f2836105e1507622f8096a0f7159431c942c8f2b0eec83d86cb0f2a21aca0e531d8b564c72a28c5610e591f2638e86e105a21f2439b544f83fe0dcaa26c5690f8d4a561579294a8971b7ca24c7691dfd511e38a90a10e6d1f1e3a787c6a88b07941785431813250c2a21c0790405510682c9147287f17740f8543d8ace4c02171c2e303550bae92182eaa87715a4980523da83a48f40d554398ace1f5aa1ac639077a1b1c394886510ce1ee43d69434a86f11cc2958588a86b0b040f28259070e0baaa19c3c1212d50c609c81b0a85b50b4396542f8cbe1cd2a16c23910be219c3d887ad0ed60a2412c82130d3150ae2559386a853219c3d6941ea84f154c28b8588a84b02fc92754238a361c52a10c51709a9507e11c82af04b9507631e85610e5d506e2b08826a833115c2425417901213642348588a82b0ebc16288410706487aa09c67301ce1282a08c50d0d8a1c52a07c4bd0a1a13a2a06c5770b25502e40284d4a7d3117c9f454098dd21bb4a03c6490c8616ea9dcc5752771501631285d90c9d500e11f80e7053d4f5e36393d68fdf210c34d852b0fde2112a00c55b0952145c2b987150b12202442b53ff8c2e1a7a9fec57320fd21b625e850d0dbe135443687368e23185c38853fb8cde1aaa9fcc5670b214fae05c93eaa7ef08fc073867d07c60a929fac36707d14fce32f8738a7d702b401453e981c2025a9f3c817100a119623284d0901748bc395476f8ede202a9f2c55d0e2a41ac39553df8c6e4f761f487cf0e59416e82d8470a7b7185c38b53d98e9616529ebc2d1273b0ee49ce53d5840a09e433c849ea7a7181c10253cd8ad206d29e2c67107c60a8403a82a4a75f0f2c9d753c18ce60a829dfc211217d4ef60ff80e3053d4eee3ca880aa7731b7c39b53af8ad240c29d4c271274f17740fa539d85da1ee49c6c8650e554e2e433876b270f185c166869ea6f3483c39353518ea60fda99dc3c3212d4cd60fd831aa63714d495252f783f60a42389c6170e254a5e03a8028a52b197c4214fd18b463f42943c4ab10c549f62b491f6a4c321a44048588a42741fc3628871241a17a2904c2250e3148062ae87d2a3fb21943b186170e3147e603d926a9087210c39c4cbf987605f465f47ef8fde11ca8fbc751260147b69798258a3c3050c7df51d3a4860bb28dac871241a1f4a8d0c31123070e741395145872e09ca87ac3dd0e9e0fd2859c55d0d8a1caa857c6c51dfd2b7631e8adca1571c54850c76310e5426e40284d0a12f0f6c1fa508b87b60a92841c569276542063738736a0ff0f543708736a0f70ed42ad80a120e3050c0d5506d8c020812835c76310c9416e3e58868a07b21943b18718a06302f40db502784e23f66121864e9fa717643678fd18b62193a7e6c3d91f8b0db49044fbb809a07ba7abc5d703e13cce2b4924c9c1707c40f7859f001a081a703c569036d0196799806500d2019c70340659e6638d40328e0a9e67016402d805d1fb13c7e2eb804303e53c3602381549e1701cc9094f098c560ea214dc07505351e5e25587969e03133c9de416380ea058a751c5e300a207ca742c04903e51e5e3c685c48b33013475140098f2e47b478080091d0a45142cc8f09044642aa784c5d70f693c1e023933a9e0b178c028898e93ff10a44ff4f038bc6014420d4f01a28a166478091ed0d4a47f2780c00904623a12315c62b04953bf6095830102a90c1e026830700bd13be18181f489d713bc275854e9de7098c1d44ef180a22a0242dc49110b53bae3fd87769d47175c748c30103e937562e785c49ba7173c9c54cd188b218ba380c2d3068116668fb80091d0a16646688eeb00921c02668c79723da00ac0048e85228a085c1168223020e43d48c190ab19a60144026902723423eec02c817701061ddc3fd91d300123a14083868d08d612ca63cc079150120fe19483748f2f0024742823122891e1630682068e1717c402e802d02120744211459980123a142cc8701a156088c8a2459980123a1438091830b3243d410b91448e030024742822d228916668fb914523a600247428dd51ba6045411891ed0bae2a0466981f500aa01f403a9027060246d47998fbb005e05dc84481d19d22020a004cdd51ba6451400481d12306166401f843d088e47b41128219215643d4037808902321c04134c2fb04d116667758009228a110c8d0844723a647b4247c10f081f11ac94c869527c107468a281d1044242aa0e8c1d1228a37546e9840f042a43d20e8d1ed045e451206cc8050a61017e2f081f4801337546e991e1001242ac021805f00e2123c8f6859921ea1e2406c860d040e488c0e840d9891e47b400490ab0086478406c81f48b33) (ReplayFast.packedGroup 6 0x89c68c4a3d8342054a334c1a1155201040d48c968cc7043c23589c683e307c41c883a304ee247c51e8d6f0cc630cc0218041194e524429d854d091a31ac6ce846b2749198e0f88391074609dc48f8013002a198c1188dbe8cc7088c66e85d70a9a0e8c1cc8217045a34246aa8601040e198c2dd862f02c619a251ec051008a367c66e45ef811603d405241f187220e8c13b891f0bde07c455582530a9a14ec624848b184a11b40878a3c98932aac12981a1008a01046248ccb193a06a4504820d044208940ba8cf51a8635ac6698cb6989314ec2a68045091a0104021825308de4e946488c9f0d262e041068c930c0e4ed2555c54d0a763004022804300821234a488c4d044a319ca4e844718923164631883d89962dea41dd3e10b8907c60f885ef155608c463385fb18ce247c009801507220e8c13b8399042e088c1168c4f189a20ec10385d710792aae10b8163189d272e1118cd883e3153429d848b03e2041c129807f07220e8c13b89cb147b048c4e349cb88da08c46cc41f1844607c2419c6c517051d960d08aa902862dea0f8c76500fe525c129891f07220e8c13b854d034614ec0d2927f009a175c246822d106607c410b8cf5192634442378927899e2dea419c21719e11d9611685ef0bf6041c129891f002600541c883a304ee0e640b182071066175c3b2883d8b6219a2419c16300fe0e441d182770a9a14ec245811d000a11b44e3476582c600540d181a524fe175c7a586631902350c0fec46f03f9198e1cf8549265a1d922f7c91f002600541c883a304ee15342a183990a760e7c2a4884b124e0a842f78223046208b441d866319be370c4198d5690770e7c2a48c4d18ce315c419c5d70c024cb441946638a76153448f83a30732249c15085ef044608c4331848d054a0e4413b8107293a094c07389c6906716ec3b2c1f10d7d198e028804f189a33646488a3d086e333c38580048bdf150c2a6891f0bde198c2058ccb044a30bc21b849a8cc717bc600825307220e8c13b8399124e0a942a6853b091a306c23780e71a1a271a2f7c3a30732249c15280e7123e010ca48853b0a9a01142468391074609dc1cc8927054232a40d085430a9217bc6658c59044a08846b58d430f4e334c2238d7b196e359c28084e115562df404e89ca8bdf0e8c1cc8927123e010ca48853b0a9a01142468041054209ec015839104ee17bc626846f138e043c00245ef8d0e0884a4e85c90c420684554863f106620e441d883d24f61d94331841303ce17942f781432666326c1968cae995315340d0853b18da30dc1298045008212346b98ca908de4232686cc01021e3092665cccb00a201146044ccb9836010c6664b6386564c1a51ec1a3031e05dc6658cb1065605aa493c927147a2d8c60494970462081c3008cd896c728f44939497044608941038601185d28f64938a3d189a08941068c67251e313a51ec53b0a9a247c022848d07220e8c13b89271a1a52440228687147a33342378b63170209fc6e78cc2947b0114112820d147a11bc6b5928f19e928f610685cb00821a1c310802b03422aa431f8b8110761d946e781e7147a04f46494d0d99be08941068d0ca74b06848464927923e0e441d182770a9a068c0d0853b034a49fc026848d124e35cc6368ca908de094c846c1a915513436686928f1b85249e0d281a324fe247c021802b124e300410b8c4f040e18041188c66924f249c23785c9106320c441c927b0b89373e10386010d51249e60d821719ea081c30082311ad5247e1c883a304ee524ca478391074609dc0d18399034a5294a559491124e247c15081dd0052100ca4e840318d652546b74d9f844630ca48fd491124e068c0d2891f2952367c6e7827f1a1207748464d9f923e249c2a681a30a8606942368d9f093609fc20293a519f952b620284a4a953247c0d181a518d631b413f8c4f03ba00a4201949ca92352a4a488c6aa957153429d848aa953093c1298cdca94b0e441d182770a9a14ec69894a918a5523e1c883a304ee153429d948f1a62314ca5294a98916331c12a892708da3492a53c211182152961c883a304ee524aa51c543293f101424e549383460694a4f548fa91e0e441d182772926153429d848b2946313c1068219189a0c5463354a3834606941298927293a11b493f8cfd29430834002549f83e6076c2d28028924f068c0d28927125200a2a4ed49d08da11a462c549d98c211bc6b1549ba5421114a4bd497041a088c60654979986085c60452a1a542089410c8cc2a91f0e441d182772926068c0d28d09291e00a40ed9496a91f0e441d1827729263424a479497841a3372a49c54d034614ec0d281dd0052100c2d2848d292631aca4b81f319b9525e2018d6f049e24a4a4ac46b1b39524e29d854d08061234a49825112525254a4b9499844a319aa4bc53b0a9a100c2468251125252542d2814518e95256201846f08da358aa49c5a50806524c129892908de07cc666549383e6313248fc1a3034a247c48e8028a9230944626548f8b4a07ca782c60d00fa3c120f8c30303e1190632086470b75523620b8452a91707140e58980a913091415246db8806101c24246c38db61b0c38a46d38b56167c3695487885e1122130c0c50371096e130837d04b54e062be9381094952162b98b34a56f4adc4d9548381ca10cc24f54818cae)) (q (ReplayFast.packedGroup 6 0x14c09d854d0a76002c0ee89a1090e00ac9f8816303a21f7c1d181a3072206946b5846b1dee10140148043008209c466c8ca3049e4e923efc02b00a626640e8813b0056058c00581dd0a9a068c2a181a50fbe010c4f8d49f00511f7e1128c4c805727c4005813b03ba07440d181a50056366465384050052010c331c225000900ae005813b03ba15340d18543034a00ac02187de80570744005813b13e200ac2a6853b03ba268424383a307220e641388ca70f0a0a944ff89ef01ce198a4f7cd6b044a33323efc0290f17101424d402b849a029401589ee814b010ca49402b83ba26843ef81a3034a02943c58405005200ac4ff810f049e11ac66c930d27c527fea4c8c4c93e315340058543087e126a4f7cc61049e00123efc7df18b1001e235800693930504a3f478b8a9a150c29d854918be093c9cb413b82760744950878b03a2002c09d92a1087e329a4d0c1a3034a100c02280288f17014c1c883a3027609c4005878b088a4aca3efc24f199904ee09d81a5034649fc2a6853b090e002c0e880530fbe313c0d281a303b6010c01484050a9a150c24d821913334fc463347df834a068c0ed8043005249fc2ee87df19ea010c0d0899907f235dc0fa8301193a06a446a8219099a35ac2238d66933308546a1477d87460e640d280ed092e0a8209dccfd18c2002c0e881a30342069410c820d042a36640028d4b03b649fc021859907f200a46b18c9f1b42133c0d488d4814b10746534007806e12cc0ea87f9000e1df4052400b83a22aac005813b1106014a2f7cd730bde320a441c54d0a864fc424d45ef82c633d209dcc2f034606941118cd924fe1132005caab03a2068c0d289f1185e333c0e88aab13e236640058dc30d1a30bc6408c67034a068c20289ef03ba00a40158d6b08d6088c66c804d194617bc09d8cbc8bdf49e466f413b80b205dc60d400b83a22aac4f88c2f1902366463381a5034610144f781dd005215340d0853b0016121c6b5846b044633640268ca302c604740d489a08017014c3128aab13e2319c0d281a3080a27bc0ee802903a20e8c1c885db24fe09c466c81d7049e002c32986a31b95002e0278ca3185e3204633802b0342118c24b811d190e27244cc888300ae022c2f7813b001527c602993f100a617440d281a3080a27bc0ee8029005618340e8854d07460e6429d8437090e301493c878508764cb41528313180e32044f8861d0d4e36a24f8c9f11ae6359c6bd8cb70d1a13844ff86a71afd27c62a185490a020e643a48c1518c636ec23589f0982b0e642a18749182a31c46eb8cc108d61a3402c8185183712cc7758082982b27c42358c6d18961a3427089ff0d4e31d24f8c9f10dbe27da603c5430a9214042a6853b090e30046128c1b180e34346158c3d08d613844f84c0583a2014c6028c150d4e08b46ad4c1593de18349a78052980b014c2e889ef0c1a18743538c4093df27bc6068c25180232bc02981d10a9a0e8c0d183990a76069410a9497182a49fc2cc843b090e306c6028c2b08d6132c9f882a1186e09fc5ce49ef995e07442a681a30a7606946408217045a525c6278cfd19e249fc2cc843b090e33d46498d0108d6132c09189ee995f2aac0e88caf185d337e1168d50999f49fc4e54ccb8c021872657c2171a0932a6045937c955707441188aaa993716c432b4c81822a041c6304aab993630dc0e8868b1556306c6008c811849329e2a685430935326e0298c410d462aac60d8c010c2207442a6853b184a121c34a846b021e27cc22684970239320694c846b021e4f82555c1d10346069493f88b7844a3022419c6251e9519a60d181a51a3a0d1464b84cb02f622dc45a8028868b068c0d0815083a307443348d2d00a61c0c69d8709155507463348d2d18a620cc6408d210bd607446088045008634746638229042634646768d250f4e4a645b18d3b0faa32d495c806709c6109a0e8c22b0466087c6638d1919da01349968c971a760174015810516c632d41a2817703a13206419802b0cd234b46298c9b182208ac6408cc7009a325a64dc43d1a5132060d181a5045608cc10f8cc71a3233b493f9279147a347465a81771a4a4a640848ea698af068c27a816c989307a41384aaba6b234da51ec05d00b601646908ced24f232d2493c233045634647488cc6923f068c0d285b725d120ce3348d2d03460694419802903b6077441eccc7042633b2419cd2518a6153429d84031a3a121c3efc46b11f11d960d181a5268519a602986690ba2028e051861c8cd315342a181f18bf617fc24d40a38d4e34fa029c3a3072209dc48f81f11a62314c0298d1d00a201146638c11014608ac2208d2c81470114608804f192e34a40c88051198e09542a185490456089c1088d2d1a3233b49968cd31a76140465a84e11481014e0f88c531a62247c2e4846f00a60954663804d192e010c608802b0b8a1f643ef925f0ef219a40828083000e028a334c04d192e010c0c48c1080a714ec2a6840b091a07c46298d3108de172448f802b07220e8c13b8053008601346088c970cd234640c782331a5a17143ef87790eca10ec6908d2500ba04240414765992e20f469446698cd2325c181876516cd19a664b89271a6d014e29d854d081612340f88c531a6211bc48f8391074609dc3348053155628f41828b7b106634da555cc11198e) (q (ReplayFast.packedGroup 6 0x40c2134c04904d1317e1d9921e98b345d437e87050e0645ca40dc1a1103530262ef8c0893d310144f44c538aea4202627c57b07c21d12626d399090d312e3ad8172988b3194631854e8b1f159c2c74c4185721e7261ec50b245130de15082a5011a4a5a619c3c723060c2a617c3b32165304660884a0982b15ac0db4c11a5ae01dc24d447d8c621aaa23bc3e30ce21d0a190c47708fa153a18fc32107020c7a606c047035a4d4c7834c09809e106a51ec03d0b9e10424e5c9cb147a08c410f8f0e947b3c6410b8f109397379c6f482191bd902960d181a50149266e27986f4930f17649a24927a4b23da248fc07301d922de0358c148efb030432745ef80ee1df22a4c01d23c90e7e0e28a0683e307c44c3813f133507c60a18141130102960ed80490051028e2ed804b0902106a045c053005b028c0458883014a0e64005807d0146022c05283990016220c03a802c814b0294696822b198d029611889ca805b022c2a68543005a1292045c0a3014a17bc6088c2f073222da016c62501460e7c2a488830c0e07c4825891f0462088c6c38c87197a336402e80fb0bba0e640058c67003a0034016808b1e9607d4180830319461afc0bb937304f6036c98487770105247e05181f1196a34846968a3d045617ac66384230bba0e643f5800b03a2314c3bc800d005a020c4938177192d07c60f88233046234620f8ccdf1a59028e2a6854303e2247c05183990016003418a85d1014a18743258f03085a112a48fc54d0a864fc421d849a873301241cc40a3814a20f430080a311463102051c0a5107a028c3008ce9114717449a340a38c02174411180a2907b525c67694a7198d20b603d84fc8ecb20b430e4345809e0d12334c7650cd230ba3b2c7651a0a084466c4765843e08ac6614669981a084c60440a5986602921ccc5dd04da07ca052cc3d073219a41c883ef0746150c29d839f001600fc0528765123e022460a88a30b2616442238521107a4ccc103834126b60a92451cc37114530f61cc866907220fbc0d181a500da002c01f80a5187a20f40ee8e230052101403681a30a8615240b684fd0a4230da61ec06d001600fc2a68543011210fc60a849c986f0684615c8f311920714485413b83424aec09d49a19342335a60ac119001519a62a685430cd23054035806f00e201b46598cb5043230aa60ac6690346002c01f8765014a30dc2228447068a30f40b6816b065e305261ec53b0a86164465c8cb71976323c2c392aa986f20f48258cb1196a089465e40a584da0292615ccbd27e2129260dc587167530562a18549087e111c27e49f18382260a334c669001a00fc005402b8346069401549a19b5a084c68046699866268460d815b0a861524044800b023227c441e843f088e13fc1a28c15006608343348d2893e315340d18543034a07744f849a1983630cc4d081dd185530ce2a68543255920f6950883c98571114a4d883d907a34b260dc54d0a8617740f9826d183530866928cfd0432366260dd2ad001530562a4854302b613fc6808cf919ea324c26f84cb02f629da277c5e109dd30161d183910342069406680d1009209ca029c54d0a86301424e8c150872014a4f4c1a3034a077403e802880a727a429d854d090a014c6358c1b182b30546194c1b87460e440d081a5007e09cc0694c1593d233741118d30980f09cc6004c059a6227a466e805318d60e8c1c88273180204646cf4c018a9a068429d81a501a2032c025848493d3014c635854d034614ec0d2804913d23424600927f090a44f46988c0702323012603c05318d60694024854d034630040ed94a300513006600854d0a861274698806b186627a410b8d08980b085c6194c0381ae1272600c0711866300c4f4c54d0a86444c0298c6b0092076c2a681a30a8606940148405093a014c63581a5009215340d181db005210142a181630935014e04c8053191630144f48c01186530166848075001527a60298c8b013227a2029c54d01323014619854301ae12740388052980b035c2a680990a86300c767800a98073424600c2171a6127a60358052827706844f481a10275233e2b283bf0e59228e0d181a5010e00a40d089ff119e228c0e588d693ff23bc4f7c1bd11491e1603e878493d3265c0e289ba9107220c67682311a09220e10b821f1a591f7e2a68543094117be005800d0bde300c03a89e907220e8c44182770fbe3042441c9e9001617bc6018077110527a600585ef180601d44cccc0d1822086461747df862a525a2f7c00b0fbe3084608807d181a09f41cc80d707460a7c2f747df883a035c77b45ef81ae074408d89ac83a3002c0e88c53020a03cc608806b18f90746088810b01fe30040358c4482774adc4f4402b8b4a169c014400b80a600ac2f7800b27e23662005c00b027617bc0e887df045e352c99683f91b4a1bf46d047df8bde198c0e845ef93fe266409d802b0c0e081c13d81d10fbe043c32d800b03ba26840fc89ef1abe17bc2f58063195127be0d281a3027607744f7802903a200ac0b187df021e153429d800b1342121c235811f111d27be0e889990d2a014c09d800b03ba268401593f10fbe043c27b89ee95574f8494c49ff83a22664029813b001607744d0802b27e2058c3ef81a3034a10140148043008227bc94c87d924be089463b93d1192127be02189ee9333) (ReplayFast.packedGroup 6 0x167c33f52cb82ba4b2aa7bc3c307e936a638e86e11b5153d63778cd4a9e71acc3794eeb87c23baa176c1430d920bb2a4cc5ff0b752e5ea4c8b9707aa2eaa315c2970c5553c60a08f8ca5970f5437392cb18a553be2ee9188a9db09cca75c04929d3175c0fa54e7845644128c4c04303e90a3e32f918885170a3c1c1828aa9cb48ec9dc54e38ba618742d586cea9c3175c13a545f8286517a3dbc6011a090c76168887110e61edc3e0876305da0c740bd8714975f174c94b495f80a2257a1a5c34b175e0d6c5e5434b86960d445da54df87b60fc2a6ec0110032022202fc27704e6012402f54db8092011c18454d98dc242aaa6bc3af04b953560068150a9a71864215844ca997185ca6590b2a9a352c45a254cf8b561872a66c67326c5532e28d86c520792fbe31e8bee89d3149c27454c982ba2d32a2ad4550545531e2d885a90ded1f163e28858a98b182c37b54c383be0774150542f9b4a50baa60c3bd058e18e442092f30e5152fe2bf87489d63441c82282551d6152f618494af03e552ee979825ea67b1c9499e46778cee19ec2dd54b98ba21874a5bc5a90ca150be151948903fe00a2678c72319e14ace0238049061d3ad6a1782a49bd3181c999462b812618aa078d2b31bd203c407e8eb497e7146c5f942618ad60f241304d2d8986153a32cc3c9034215ac40d86591a5952d618694af0efd34b66968c9ca96748ec9074e85a95e3a1418454b18dc2367aa57c3090bc20c320b8c07b02e152b61de825d25e61cbaa55c3591b3d52a618585dd1a95529e1de90b2a94b157439354a380e605aa6d4c3d324161efc6d48128a9230f74a4842578472095aa4fc46918d5527630486f2a9330f4c1eb8bd4a92f08a485f54959c66386c1148e3aa9231d346d6548f8a52200c26a52958bf64a52a3fc7f3100a11cc29784d48fdf12ac15d83d70cbe1fba9f2d2d7001a4a9a9dfd3e5209e4efc72553e5a7ca087c115902ca8a34f4c864543580d601bc14f542f8cf64ccc14f542386ce0dac53454218dc21c52a0ac26d03713a9e1e98ea6a7e73954864821120b14d161e382f326894f9670e82131c614f8e09f9478a7ab106c781804b04e14f4600a802702a14f261ab836b14bd4ed62c087470e8a19d465b51e58bfa479437953a585660b345d45399845a08c410b90cea72f10ac24f53819a8616ea9bec45724bd39fe73f82251c5d4d6e29c8c9ca6a719f466a860b1a414d267208e55043239fa9a3c4ab08e54d1613283a8a6870f1c0a680c303614c660448f17008206c2984c85f25d3482c6294f17807e0222745c8470e4d37a66f48e8b02123c5a60bd2b7182e08bc61852b79826346c1198d2ea56737a46ef80f71c8d4ab6036816aa543346c677821b18254a5e3da861d252b17f43a4527fa5364b5c13b525f885248a62be849aa4430e74138521f8d9a0c4237dc06b0df5484e263854ea41f0f5c9dc51e58b46187280dd1772036060c73d4c3383d630ca8c1c2a5053e181c8bac06f26651e5e2e7803d0f2d454e72a8ccf2191324e3248c92a227143c914508d8afa0f843778ece9e1f4f4c78742898ac211b4396423d847a1984144508180f24e02818c0c91e3315ac9c94f11a8c609e410180790a053c3e13c9457093d3c1e37087349e030574373831e851b035c1464ef787661caa775c6ef0e913b3e33787489d4f1b84a174da99b521cd26f6c64b04e9091e1238d429bcf117433a862e9baf10a42254dd58dae33526e9c437084936b63378dac9b9f10a424f4dcb83c234fa6e1c46f22a536fe3928243075136ee31c823904b134c60648d309b5b16043a34da9870e0a0c18d4da581d64d226d0c1a305aa48826cfc6c50a364f92130c14d04c13676a2b93d49b3348d42dd4d8783d24a9a6bfd2d7001a44926bdc6cd061535de03c82069ae715b42a74d6f8d9a0c326b5c14b029a00a26b3c5e10d99358e1e78b0086730f8419c4d5f887a12726adc3531641355e1ce838f0615355620394ac9aa30b5c35f4d4b86160c3402681f296ff18e45bf4d4388ba18ba69fc2d5005134ee36294229a6315ac0dc4cb78dda32da696c14b005134a62a2849a9a430a8468282a488b3116422d824a9a3b182437b4c018a761534600848a9a3306d468081b681bb48d406e83a89a23012418a4d0d82ba13a2684c0752659341603a93329a03011c0674cfd879233e60db81b5008e449267ac66f0b020f84a04874899e30b5c1d44ced8b46167c37b4ce9875248d412185ba8f17101c3c54cbd878e32f266fc1eb04e93376044844c99b3012c20d47418b021d0266bc1fb2191334672690c1199f01bc1014ccd870e0a22661c0930495330689f906d219132f61398cbb85e60ea265cc30104e932de37485ba996b090c6684cb38c6e12ac9078cae996315142424caf8c6e5142654c23f240d329e75181f30086114a651c42d093d327e333866b0b7532761e481b499270f1c0f5823f04e532462148502991f0f5c94a4c8b8c725052643c1032631320e2a99420990315cc9094659801e196263ec3d727e5313622b8c4c987b15c461e4c7780ba108a4e4c3b9139107f607a81fc98eb0d84a1a431380fa0c4a01ac0351ba51c7e09893c88c471c7c3114c5387aa314a638c5790b1d31b62b393928277160c09d4c6b807a375262bc07b18ad319e01d8f0098c701b49734c618796))))) (q (q (q (ReplayFast.packedGroup 6 0x42f472482112099374e6e986a8a57716eca618f609aab17bc42d4d1d8d8a51225edd2bb291626ca4e2c3af076624d215bc2b7138927462ab855517b507b668e866f2a661d340f689d09a7f0f240d08b61a46a34fc1d449d186ea1604250845f0a6e127c6aa83c91af62d840dc80bd13a12d866b58071024127461e4858103723a1405b839505aa0b5c3a480290c12520c37b49c5938a2d8415f89d08073536c95980390bb2174c35445ab8b56167c3664d7b83b607846bd4f778c9640c268ec74d1a3a3ddca9d530b8a3a145c5154f77a6860f243378581017a0394070878b0362052c6b592a303b609c275bcf7705923ada7bbc9ad056226ca75bc2b315f134760f683c90e9a19bc2c08d1d072a0f8ca998eb7182b02fc60a4d7b8b72169c6bd4eb78b4203840728f77295e3adc0e59543013254f27bbc78b01c203941e48f771ad6076c2dc85a70d9a0dd41854f778792160c64e81b10a6e0264985849b26223ddca9c95438396287c1558a209eef16847bb8e49031254f650f8a29144228cc51582390d8a18f4a56553995f20aa45724eb78f160f240d881b7024635ac29b85a70b6a126c21f9480858726ac2548ae6856f0b0c56f82b713550b0e15582c31359095675b8255209934760f683c9034219bc2c08721246a1d24a9980e701ca03843c585b11ad6327429b8d1caa6b2b9415f89b2aa671d34a9d45b1879206842d88cc319e152be28e9532a85f23e4471941b12294cd6a0d89bea2e3440c866827f22e1347692f8d1d09352fae1e993348b43155c2aa855317d507b6a9c95350b0219bc6aa83e10e9207b437686e907921c840d0923505a60ea43a685a1029650bca57953d049552bea9c85810cde117425045a1aa6a16043378d5507c21d2437686e907921c840d0923505a60ea4a57832d054616846df953da80e32dc0f58275017a54eaa9ac45f2a69168612585a12a6d54e60d083c90e420f8416983a9012607b491a874d2a72052caa1953d2a76551605e8122aa8719bc2c0806b0f1600a2a9cc1a107921c841f082d30752024c33785810e921ba491a94af2a720cbcaa1953b8b064b04a9d8982aa8719bc2c080bd01ca1e2caa0c1b9005214d409b553d83da19bc2c083e10e921ba41e48721034248d416983a90e9a54e40a5953d01ce50bca9fc583258254ec43d553d8cde16041f087490dd206841e4872105a60ea491a81ed2a72052c049824b0b6600a403b91feaa77072c4d9553985a60f24a57832f2a6e16942d08cc3285e04dc29a8c9caa6f07cc90f41ed829a07b4a9a8537193954d63378581094107b600a866f0b020f843a486ed0dd20f2439081a1246a07b4a0381e9018609d20f6c3c9029a09840f6930b036154ce28b8a6483db0f24337858107c21d24169814d0dd2005437681a10e4254cc06e81ed06224d642e9934aaa67003400780ed016e048aa90c2b1057a2b7a252c545094952be18686b31add500e28b8a76a74f3f9472481771eed48663b190718a3a1c5a6b7d4af1add271615982a9138933061de8d9e8d7f14d435f4bd587a248649dc4bab87a22d620fccb1103f20f74a7b9070971f0284a5644e989d21f4a3f7c277009a4e9a0fccb112a4254cc5aa87ef17aa2e3c0fc933b17560ad430b8cc083f307e40fd8bab07b6500aa1fc37307ed1fbe5aa9521287e4cec5908b01056a197c3f7543fa87e2d52a90d521162141ee32f83bb20f554865aa9441078650fe57681e5058250faa20c3d907e950fe82c94411d4650fc97f842516fd2e3ea908b8eaa6703cc4dd52e38f6a17ec971553198fa48ec65740f381e64b02a97c367221d54b697f8fbb036154461d48323053d03ce07983dd24c6165aa64d4c916412fde2f086ce978b54445fb8bc4aa231b1ca885035a06a0cca7b0d5131ec216ea0fbc5dd03ed54ae9d294a2a99353245174f09803e0b6478455298d1e44aa90ac32f06e10cd619a9214aa4b4ac46f1810b1c8d3786a92810d02263782a92cec3020a3962a68c3dd29ed51460218088a74b007c00c80ec9ec3152401180ec9e9f3d847c482131e9d485609886bb05bd41c65ab952515d903ce0798b58999b0edc2af9070972f07ec1ab8ccd26691fbe8a681fb28a103ce07992c0851f1f3c3ce40f396ae0a3ca68933b16aa4e945cb8597240a2c0459d865f057612ac2b086370fde4a1c34d80f306fa48529d2c36d1602165c9d2865f240a2cec94383b91621549e8508716851f53445aa83c307e60f6499d8b0116420d5c0fd828f27a6434aa92cc7516a953465aa8aed16ae0ef41fb9525164228bc1a494d0aa4b0db463a8b10aa470e547424d31879634c2a90cc7517fd547e10f90c895a304f45684b8b83ca2e2aa8ec7ad04b10a1614290c88be718e462f45ed8bda17cc34c551b87661cb2a8cc04b224936a69058da90a5a41fa17cc60905f151e62a3813697fb0504a3c4bf18ac21f4a397c3b90e5d2fbe922862529f12dfe5bf8bf1171a18ec5fe4b7f97de18dc5bf4bef97de2e2aa8bc1330a9d54562ee864eaa27008400d80ec97ef1b245fb55118d8a2f02a87c5810b7632dc33c8748a70714cc9c1550d87be4902a85c4c50d7d5426794912b01f639d2a83c72305ba0ea2a82c01f0199540e365855d02824e72a80c753267536a61688da895a3050456854ff877232baa7ec03f019953ee31b87eea9f3) (ReplayFast.packedGroup 6 0x3e333800f0ce61a9435181ed13a61062818c12f02a1274e82f9401206216840d083c70932125c249865b01ae0fac1b68ef326860a6c1398275046e0e94a9991a1027206bc2a784bb08a21134284840b277e274ca9ac00525ef08341118e3693a7045c2c289c12a6a21c443a88030f66134c4e989e307ae4bdaa9ac739135a0f4c4d85533a58a1132a00c16300713d860ed94009b0f0f1c1398d8704ed199e333800f0d4a10646bfcfcd053600e267ec44d080610542dd4667801e18ac333866b092619cc351841907820fac67e8c0119e23d8482f841505e933f66bf8cfd20bd4d96781844c99fb068467e81b10a724d9295bd3bf05f634bc609821f19dd305e60b92b6aa5715042a5849aaa4b0f0494f53cb9c4a4f2a307c42b0c1d52d61118004982f305c11682311aa53bce1e382f3060232740d885391de552366b581b4a90310242db85ad0de6141aa00c1df04e50b26a9a82c92aa14f2e8818e49044e41329d3c5dd0cad4ace9599124a66b0f246b58dcb2a814c5ea2b8039807254ca694cd290a0d4b5e99a89aa9cef4b5c116822f1ced4b5e72d823122dd4aee9168d6aa563391c10d90baa4ff176498b86569c73174c2eb830a9aab355471c82170462439a71cce39043239da6aace49225a087c85e430f809e0c3a123c24714ca144c5ee42478a32142c533409387b20f6c13c400f801e024c1238d55089a1aa417e93ca9aab355482fc5830b2e260c0df89969bbf1b8455d4d558c3618643538419048e024c00792c303da160c818841b0896148c2be925f0f1647fc2a28c9d1f9a377c1ed952b0a0e1b5c6aa89c1029b260c1b5814c9aab07246aa83571449377e7e683c707de4aec1a483051aa21b5c6aa89c1029b260c4df89b1136e053469d4d55839228a45198a2b146a1b14a00441983da160c3ab42c38aaa154c4b342478126003c2c18247089a114416185db0832106a161c6a9048f024c12392ef001e4b0c0f686a70c364e4c20d844b02e22f6c7e685090585091e049800f2586160c1e4824708a206dc8928419a6fa148a123c3c90126003c96185830c320c540db912508ae497c29195432a763f34682948a8127003c0068093078e07a4123844d00964a6c1384247812607a41e3800d0d4e4a6c139414da1424ff2049c583001e024c2268451082e1064a40845d24be148a049c58303da003c0a68013001a004400a86a70c32186caa782470b760b5c3ab83c11aaa110420b804b009e014418883090d6a496c1b69303012605b49d34d558b0607b40078757029a112c2848fcd0a46497c22b80d101260b0a0a6d2c3029a3272425c9830a3226da161c9c10ae626d416189ab0bdf209c4df4261aa8654f48494171aa4a4ac408681171bbd024e0e1952509522a6a01cd399007208641178e3280734e6471d82151cb9003e049842908561254248840503da160ca5a83c11f9a4c443c485ef001e00e435384530bb6417c20d817105fa07cca9b8151025e00946aa87230c8100e67e687890bde0f0403b84050d52186c21b803907de0e541ed93a524fe0544a5e40399f9a1bd41e0858307d600e424284250a720234977929b16c100e6953856d00720c540b8953702a204bc18280252a16212c2dd417185aa098201cd29b04ed003ea5a8fcd0f1217bc2c193110782024c214842b092a1244202800f0d4e4b5c229948d0bb6013c028856d0efe0c42007d4b51f9a10a40088171001e1e242f781ed2a86160c98883c1012601dc24a84910d52186c21b803907d603b4920954d084a0124a45554daa86160c2cb93a7009a522e712948aa74f550c9d3955f1cd63e740c48982a74f4e9c4c154b581262f6a64dc5a319354b5e009801105ae0984320856ca42711a42e4883a8073004401c8dd30ada0984a5a804d2a9909861d082d72425024e2c1931104c20f2404986a908a6417c2ed841b090206da049c261085201dc0f685830d4e1d5cab08093105e41e496b40939f9a1e2403b83eb0126490496b4e25aac638e41068e24aac7088c10b9036aac3124421b82f51f9a1e24aa183152ac1024e1f5809285eb15ac24240938792068403b8405036206dc17a8539075248d40498d6a84c3160c9888261029a0f2421481ed0b06550c3ab8fcd268606c43c480492ac3522caaf8005044639aaaafc11705870b0c4db89b1138226d44df955d8c7a320204ec09d1521556ea6d80d2aab32bac5a8863d1671555e05d8028aaab169c2da8656aaa705bc09b555193560af4a9a4d9d80ea3672aa7c00f001a03b2674c3c719d155363bf830a95ab155c2ac855315a954de18887612a6d370e6e191649b3b16046ce812707c21d22aa5cc09061546861e391a0a6df4dbc24d41ed8e9a07b41cfc39f144e06fc54c55498b7201240698029078e098ca83439f83960e7a4ffc9ff1189551e16a831099b301041884aaf8246336422543b187620ebc1d98aaeaa87147465d5403996e1d2265dc51128050bee17d8cbaa79f1c8416993ceaa7b3a8ca288452a92b54f4aa39543042608aca4a5547aa7a08cc10e9494aa87387c10f902eaa7b54f4aa1820f044e5252aa1d0cf04223972a9ed0632072086c7135093a12654f4109822b1c7154f6712821f206d424e8498e770422439aa9cc5df0d9954cea9990b5217e08cc7185533aa66392c10e8e42aa67087c10d9104a917)) (q (ReplayFast.packedGroup 6 0x8f22d4c063190d150e2e98cca85bb0b74a8544b58746022c318839104ed1266a618c36862715d443642f787aa1f22130c07325cd003e13082f7001e50947e683eb02460484aa280ab016e039c07283130d4a3e0424b8499089a100c962841b0b4e0bca24cc1a106024d6c17d43138246551405580b70242039418980e70b62515c1e481a10b061aa468884990c36106c55786cd1bae1014aa182f3246a389469544998a464c442be85a92a5647fc30d878b1b310c4e1cc955524fe0c4c179c3c91ad6372c1884261873e0bdc00783c106da0fac091812101ce0394070945704c2030405c849905e6161c25a8dd31842150c33489ca914b089410690e08a871aa413385432a850bce28482f7001e07b435286a71ec2186430d82f304e60e741d183a51bc614249f58ce9098a550c21493030a7e53cc93591a08c1f068ca83449984c20bdc1b6800f0242039ca2b812307d60f040f68583096a3a1424c42f384c60bcc6a185410e461e2c2dd44998172030407080e50c1e1a8c249849709321144226840327d6068c3348273074a148c2618d728cd307acaa48c9e8c1f1aa43188267011633c42a186f50c1e501c20184050899150e678857d0f162d84a0384312a5512d646281bf11490bce17982630752150c3c580a484c3003c09184b50d4a0484070826111aa115c33448d58a12034c0258d7e8cd3497caa14261801e0bdc1b6812101ce515c09184b51a221a9c352861101c20f040f686190c36098446a948a84c3034c00a804704c2428418845a98afa1e2c2d485ff1812092ca95930716c112d617b836d001e0484073945701c2039409183eb078212d43548f810cd20bcc751804929260ea40698539283119a63348d7a896b18c425a808b1af74adc6bd8a1f055228826bdc1bf15220aa454942f7801e0bdcaa281ed0b0635ec3ab4dd3919206fc4544d7b9af607b400782f70d4e30cc7888fcd078e0fbc1cb8dd31d0b1844a0a93cb1d0a06fc5538aa50d8a3c9a742ca3514661b1474250a18d82505473b8f278ae63a141aa8719214241fa742ca0714661b841ab94489cef2a9c0df8a349ba703041e38dd29bc7100c202844a9ba714249ea8d7f9bae550a6bdc00f1cee039c7e693169867174c61942f785ee1a9400781ed0b06048c09080e501c212646bf8757079206841f78d7b072a0e6c74281af257535fe6bf839e8eff0f5c47344958afa4dba241cf2701a50bde17b8418862716942d9865685ef003c1e08e7701ca0384189863101160bdc2028491092a048c1f7839529b652f4a5485d91ba6120c3bf4dd3aaaa35acaad42f786261a9c17b84508627003c73b80e707820bdc0f686a90c22378c20285ff220650946e9861b085202ec189831504c23f3456a954306161b048b853cb953a06fc5155171a79650548b8938110be219490587630e320d649fe8a34a82b28940df8a96a207003c3548de30bfe101473b80e101ca0f0430d82610246440caad8d7b1ad545c65828b2522e228ca9e5ca1f15be2b8c8b8c35922e14e4628e8a1e9bc7003c3548e7701ca039c17b92c31bc6115ca0c849b0afa4a3c75195432915378e35483c105ee186430d844b08063a8c1308de2a7030ef43954f27803e054217bcf270d4e160c98882f6a2070f04091952307dd0bde291844d24be115c17b4f2783da160c7938756a127072c4524f278b064c441e0800f1cee038407281ed0b064b0c78883ef1f9a0e5474294db0a4649ac46a857d1af65204a4680d29e23048c0074ef3845e08b41108e269cef04840074e49802e00340694df19c8e084485d4c098afa17fc2fe8d28939754d49df48d588ae1aa4220843b25861212124c8d50d8a237207dc5730ae22d4a007c1ed0b061d5c82f80fb0cd619cc3528249001e07b42c189cb26224e4429149cb8b0630241b682052622113478189cb277e03fc0a6c9c113621b840a64c098b0630226f1d54b061130261e483ef26224ca42268c9d1e0630244e94d55822604046f847df8ae62702317ce7301f23c9a07dc249001e160c988849e81eb03c407d80f50206378a124c7df2a763f34a9282490d4a19ac102803884931f7ca9d82492a4a3f3401c8e491e22550a124c249001e3554317905e9bbb15042a584a08fbf417c00787df08a23556352849e8fbf09240f685830eae355435287de9aab06841b683eb0f123bcc98590928fbf0924007862f880a48149a183c7085a4e0c0db8c9d016235ac2d38f6108361a9c229453f8afa13fa29ec115021e3772252c53d09490c3e00b800d01950bfe30685ba85ef176c781841b24fe0c3a130c1e104c1092698582f70d4a092217bd30b05ed09261248e4885ef0924724800f2706127c124953b07820fbc049905f193a06dc0238315279509861ce82d72701092612486730d4a10641b693d326163552124c00f093e0924353841906da1e24214842d04c10926124830505ee14cc64e905e85ef092417b82ff001e1f7c0f6858309421d5c22f845d0a960fac1b683a928aa092a124c6a9086e186c007939708521f7c20281ed0b0639dc29e85330a7e1504242875707820fac1b692350dea354482f85bb1a3209243174e77885a1f7c20281ed0b06128429b854b08be1d5c1e083eb246a523482f4e499cee44b47248233220550061e383012829274e1ca838b0615199e00f8011019d) (q (ReplayFast.packedGroup 6 0x1c9439181db0c4218142dd85e10d06344c21e87091a051a0e10c8d390e1210f469546219a1e086469a45bf83aa1014392872303b630c461c86050b76178461d85498dfa1c2461f9103185907560ea8c1301b6075460e846918621a1432d863129260e941cd85490d522e8441a82a1182e01dc9968bf726b630fa0eac0db0d0a196c3189493008601c431085bf0d061aa43828469106210f441a878103aa31942f0870918dd20d632d83a507360a943c28ba1050231ea382c0710d0a196c1d2839b0e0a1e041528785043233da3c0c11901111c1631883a5072609dc62d846d04a62e02341c0db29261a0c2f086850cb618c468f86a91a7211a421e863f1a551a0e20287250e46076c21585ba83ab00dc0ed81d5008607cc1268541080a076c29c87250a960e9c17c85bf01b611a4341883924f64a646398703087a3c9a310c0db0d0a18c46b684691a5e35b432d94930d5210f46d786210bc2371c31fc4c917d11886a49865b0736076c17f8ca71a0e490413f8ba083b317942fd85fd0c0236346c88cfb0c421ac40ec882a8b37184460b454984f609fc3c28c0e896708c469141d58e0a428206dc0371b0643846cd80db006e360c8708d9b080a1c942a583a70a8214e40ed85e105f22fdc5ed41cf8e4a4e9a06dcda30dfa1c246d391031b2d00de01b80db01ef366c07b8da31a4e08c41178219184e353467f87a7134903de6938231045e309c1fc8d4c81b71074a9580370bae1ed43528daa806f3514a4987250e46076ca9a80370bae17ec2a485bb002a0c5407b87b5074a0e4c34086a504ee073c2348d4101b632340b19499021e310a0e7cd3325c2058c6858217186a043e08c8f1681ef1c94350864e806f351401b846908d603dc6e0839918d103dea9a8d45006e11ac5554037aa6a3514a49841d006e35c407b8d7d1a5e035c226806b28a204646e68b8518d103dea4980371ae254d46a2841d1afa058c08792990faa1f6495c87fb021a4214259868f1a1500dea9a8037039e0e6463480f7021e311a0e7c0370d0254d46a28abd1b8234bc63480db1912058c683821703aa30c206dc5c900c6040c25981cf0ff21fdc001883524b24ae43c08e2501b6166c154863e957b54d401b8aab883a152c2a0849d021f058c0878aab19de08c40ea8c0e9557087c10c8c1303ab01aca91410f98aa086462840f7883a152c2a08c02806f54d46a281d5021e1abc34080f70e4634cc6978c7f0b9200dc0b187d519de4ae410f821d1af6304c68d84db07f24e3c55e410f83aa351434080f72a6a524c08786af15562e1604c83a5072609dc39187211b8232242e4803704a6058c3ea8b851a0e4ae46bd84db0dbe4e3c6e441d5aa6a1a8c2ee95352a0e345c0ea821f1af1075668b8d41043230c410c82151aa60fe40268dc71bb63294a548dc881ef018c07b81d498f7322463d8c7eaa0f1074a6dc54b0a82541a6b8c7252a293516a49841d0e4a35146b685d72a66536c6b85533aa6654d620e952aaa674b843188d451ada175c39283a50e460e4c0ed85fb0b7600540f982771a8a35b42eb87230e4a17ec0b18cf70a92347c10b8c1d2a470464a2852e1883a35f62a592e09a8b347c11782310432351460e8cf700de4cb46be550b80c64d32a83c163093935f63828d7ca9e717eca954f4b9e9654aa4aac15302aa02f4a6e4037806e2552a6dc64f0d4254aa6acc7090e1e3562a6ac4dd1a2952a6a548d6ca97b08c467754a998ce1f5495c94a90c16421468354a98e461c8437886f309b60cb46bd8d069d2353740aa404d809a3a42793c6fd1e4e36e26edcdcd0dfa376aa4ec89f0c6e223aa4ccd17042e3502a49c54b0a72121c1cc8484a82b1c843a9540b8b2e417c4dd5403aa764b044dd5401a1c210e46b653cba1c2076c2f182ff26df341c6bcc2171a5d1c1638286fd1a8a2fdc6bc46838c421a0c31f535b8dfa30ea98bcc0f0432304a965cd2b0432340a870c1db0bae438217fc7250e46101417f4d678e46359a95dc7230e424a7630586f09dfb013477e51038e461c8488151718e461c84a4e51038c1213cc3784d699af21c246b44bf78e460c0c5fb50e18e4a1c8c2029498a1431c942a583a70a8214e46be8d611f63101417c4f278e461b324aac46f0b89254e4aa86df12a53c461c9839b0e420fbc3aa4bdb9b4e1c146a6415997b605644dd4ef7873e28bc59781bd15413a96392872303b6100c2f185ba8b8f171c2648469081931ee10c8c7a9d0b094475249f39d0a280c31e89f29d0b18ec31c89f49cf70f140d84e2588d2172421180010b89378e1ef94028f43173c3d04d999b3239ec0c98e049b33066c0c78fb09aff02fc2124d7b8bf24a72418c46f006e20c26b9ce5b030238220f3c03d03cd2f0e83b90b10992427232ec7d50cba20aa5c5cb8b17852e1e5c3863d17d1350e5388a4501422862674cce91c52397c1078e3c99d333a4113821b207533a6832821121a1321e116822720a11e863d08412986f01bc1034c21803253524e9c3c113a60fca604c5650b12495477f4aaf85a24b2a46ac61706ae1c6240bc7691ded119e28b86c50ac21c6c25e8571284e207c4108803241a1344395872706fe119c40b486d858a0fa23a1c3e30e85204e40988568f9319e42c0849a8cd34804365940a8b6301d4947441983424d1429c9400801f003c20c423d87ae) (ReplayFast.packedGroup 6 0x101c2c0859a9173147428888b89847185c8f7498f806e263a60ec0bd023d306e2af86c92455300e01380150796300a60bc407080615ac05f8486980702f40aa81b0905f32e44174bf78ce20a921f3c36d07cd0c361e0830c97eb1b1415e880a97d315aca344be78d8a202a5edd055207e085c715480b8766202a5d2c3b9245e48024a2c6c512892e862378ee0861b0b4c1b6830c973f0b4c1b683d906792e7647981bd11512e16256888e9703133c47e49458d8e2512567d20d240127a679085888f1b29344f4878d0b292af648a8929157a220448786970956243a55ec84515574834a174a4d93d216b42d2861c93d7071c479410b803a005489e800a820b042c08281111d75042e726810b1bc924ce0d085690a9124a6494896d0c7a24ca494c6370c7224a24f4c405080611224d2c225041a439a430c3db10c125d66e9890a92cf0f0c3ba4955849e3b8a4a7c15d120920e62bf854e8f4300f43d0483792ea1b244a74835a9b241fa418c5a50b6e1b323c6c6a50f011e2e2b386da8f0315e43c5470b8dbe0022382c5790a9d1a0e2b2905b119d18fe2c6858b245918861e083f48c3f1b144b345bf910212a447c459b8cde126a2a4c7210af648b2209c4cf0825133676c8005049e447a259c32727291066312862905490e9e1e2909685f30ef431c85570e59087611281fd045244020fed163044244820eac78d293d073e31294f90c9d03de01e841081b7014401b89e91e0900de07b80db1b2e00dc752895f03aa35341818da30e121bfc0e741d58e0e1c3c0e7cda70bfa366a07bc1cf01b603da0e7c441006d036e0e780370bc6100c392872308723d2c01b81cf087254ac01b81cf0886075496580370bc6075406d83a708320c1c0268d5881b7150401b85e3039e10e422185471d4a180c27e8f0303aa036c75184030e46076c17c83f9043a327c0fe43a7806e178c0ea8723099a1b341d3421d9a36087467744199932086464a43a79a72086468942f98e12374469c864b03fb1a545fa821929aa33ea0eac1cf01b600dc752895f0bc63a8c20185410736151c0ea8445088637046c48daf073231a40fe83f9009a10646e38ca51e06133432582f9074e180c6e484fd09ba06a456743a79a0e34bc1d2839b05423714346827f17490be639287231e9507f60e78037088a34bc0ea85e308061c943918d53042a3d2c68341d5806e102ca0041cf806e07540fe81cf279600dc7528d890c02348c10b8cfa839f07f40ea84b3006e257c0fe81db0bc60bfc30881ce83fb00dc4af81fd060607546118c3b21c2152461841fd83aa00dc2f181db03fa308c87082f883fb075401b859b2796348c1168d4683ab1074392803708061c8c2f18f4b03a907662c1875283ab036c01b8ea503aa07f40ec8d331a5e0e642fd8c551a6a1c2c9508599193206442208d2a83b300dc75281d503fa0e9c2fd81d8874f036c01b82171a0e342c6878399045a3144679870b0b3232540c884411a0507f620e94f31861075698b8611006e073c4af40db806e3a942f1854b0a82076c06d81d503fa30c460982f90936181c2df42f9982630c417f85be83fb00dc7518631074a0e4c13b82f903fa00dc752854b0a82127433d806b0c3d0be6a9581fd887200da0eac0371d4a4384a7940db81b601fc01b8ea503aa4f2ca79845083ab184406d807f006e3a94215845081b700dc75280db0c0e11044af81cf006e3a9406d860708824dba0e7c07f074a0e9c1cd8c1704624ada06dc037086a54aa01bc1db006e07f417f85bd039e43840ea80db05f235b4697803108d2171408a869327c10be60ed803703fa0bfc2f0878921c2075403f82311a72305c19689ea83fb075401b90e126de087ca5e41d9842e341a0e7c1cf006e43840ea81db1a5e34cc10f85dd05fe33ba0e7c03721c210140ea94930e46076c11882171b82341c6b881cf0c1a501a01bc1d5006e07642598d8883b3075401b8d610062036ca4981db0bae0be46c585c908d217143ec883703b209340fe8d8d0c421a043da41fd8d0a4d5a0ecc0371ac2036c17c8d8b08d2075401885c90b8a1f542eb83fb0e4a1c8c0ed8f57062a00542dd860103b233ec6c7821b0606351a0eac0db292600dc0ed81d50bae43846b081fd05f2362c234952b0c431c9439185fb0b7625b43528d9485f300dc87094931ae21a9c6ca41fd806e07548708d2301b6524c34086931ae2362a0eac1d5006e362469181fd29b654aa0fec21919f507560ed81d503fa0be461a85dd05fe4c5a2dfc219181d0be621e840529261c8c0ed8d6705f21c243818dd11bb235c40e78609280d0be620287250a960e9c2a0853903b636cc6dc85dd0dfa0be46de41fd83aa101406d94930e4a0e94391839b03b637046b68c310732177463482ff0b7634bc2358d070c0a3714150827f087a10bc6d78b9f149a143c5ce41d5880a036ca4987250e46076c0ea85bf03fa35b46e284690c0a16ec2f08dc7087a36bc2648daf0a8214e42c8858717cd07f60fe8d75087a076c3918725080a18142dd85e11ad107f621e862101b611a40fe81db05fe17846dc80db2926150429c8591183507f631080db08d21a3c318949303fa1aa431f8db483fb010c2a585410a72151c0b18705099e13246508d2b190a07f462286830602255497f47058f0a19cc5f446839a5608bc6a74621880a)))) (q (q (ReplayFast.packedGroup 6 0x239c48d8905296650ba00ac405003a4b0c00a8023019e0c5c485924d18890c5e00e8780833b0e94639410b800a4bdc6f8401d82160674485801d0ad247dc18b88f2880748eca0d4317833a242c00e8933123622a40ce890b003a15a40d08317245a2454085865b0b6616941e889eb11024ebc60b859311c6195c47c942f0d4a18f442f88311b82374490586fd0e690c5e0ce85791215009e2ae84bd028219a200ec19d121600742b3810b0f161a8c980401d91f22324085819d121621ec3a88405003a100c01185492676102407683170232009c226456d844608341128e3a804f23242a4887b033a242c085875129ee0f64a6883f70f1a16943508249009a148400e802702d616b42db86f311fa22a409f894f1236241436f8f46862f0074011810b033a242c3a8933b29ee16b4a68840901da03bc1ec926f072e0fdc1e1878d0b4a009c201827102460fe4026816b0a4215b418b8e931d962e0476e4317862e06a47b24317835216b42db86f31e7a0c5c7d3456d833a042c3408405080615b4235859b264646422cdc40321ad15b675785ad0b6e1bcc0ce810b0d0210149918e971daa0c5e18b89528a93232443d85b30b4a005401180d30cae1524085819d12161d443c685a50b6e1abc22386cd02e2227c4428893014218f43628ee88a93042c0ce890b0ea21e3409184470d5d102620284071d590b0e8179045042e387a0d7d0b5042644120cec10b0ce606bc161865b033a15b42048573080a007420380230b3603b443b849d101215f4aa18588881331440d782c3033a15b42b9810b0cb61014013801d080610242df859b10ee20242c48509117214fc224816b0d4a15222dfcdd3021606bc0ce856d0ae616941ed83a70d4a1a8c44a82c3080a100c555861f0b11166e3bf8738833b16fc2b68573035e042c2cd865b080a00742c3867311ce0f5c39c887110e648343c88c511ba622a4a1780bd18c2300c0918e7b0a663f3403f813924d623b41aa819d2902253a2dfc1af0b7d18fe747846b1e75187e28484488adf0794858456d8216166c48d43e787820f9a2a4c58307b20fd41e28974891b416417ad0a70432410a124c3c3228a53da0d7c407080606bc17a8dd2835f042c32586310b36246c48a81af10e248342ab872d077a238a0d7c5730216196c39c83d70ce6239a085c10b149a06bc246878b12661c842d285b70a9218fc487856d11a2237431b86cd049247ea2b6c93327a21e2c48a88fd11f222a409f86371f791526499853b0f8e21ea246c5b30b4a18c43278567011615220d7c10b121612343908a4d0b6616942028027003a102401181af0e7e1cec39e875b0ade25d40d08c35078a25b433e856d04960ea4291850702d60c9462d456f8b661694328864f170a25d20d7c90b0b6616944ba81af0ca22e1432741af891a042c39085a5080e100c0d082f5106225b42c0867d245a06bc628856d87ba22520d7c40708060bd40d085b30b5a101400e80230f2e092c8d191b723f620dc1e493cf24de43dc84287e324b2319c7de81af1dda11ac30f448d82161c845268509080e100c35b856d108a1b6c444890b185654fc0d0888f245a15bc44d80bf0919226e48a855715561622447c915106215ac3cb91fb0d8a23f2444c93310f520de4a288368db721142b686b70216293439e86db0b1a1d6a36dc721245a014c36d8796908b1adc422456d8d6e16cc2d286510ad921162d985a50ca115b62b686b7121e21148ea456d82161d3c485856d1ba52116471863912291e5e494897f126e18ec4b7456d8d6e16cc2d2840708061e5c08583dd18b6042c390840512660f7442281a1149a148c2bf922d078a009c00e840924c61cec283816b1f9a0c9433e856c8d6f042c44783dd11121c842d985a50b0230d432786b7112b0f2c05e81b104ea013462d488f82162224499875b0806465c5c285b30b4a16dc35b80bd0d9a193c77091d923aa11bc30fc61f12dd22264ba810b108621ee5ce88c88d3b0ad434e48458b5a1694202801d002a100c6324843878643d23d5c0c124e91e5e32882f48217243c08585ad0b6619fc202840710f61eac2bc85670f161274318829d011648b44218117006e10142018d231992347c3cb8cee908700dc67f94a11a4d1eae43d810b0cb6242c48d84ad01de15cc6228403080e15ac243809905ea18c45c2888911c6211416387ab10860e0c1bc825c9113101c20182f5170a18c447182c70d3521ee08585ad0b6619fc2028407080622040739329093a121c2bc80bf12e90a5e623890a821716b42d9867f149a196c202801d002a101c2018c6f0af2127414b80e719ba184429084470216005401180cf02e22af4447410b821616cc2d2864f002a31ec9538d8702e2226c44f889510f62224449949d139131ee2b483cb245a31ce01b827298df242c2d685b30cfe1d4c63483db24c6374a634cc511215319630e8cdc95572aac4104b85880e100c2b580c9090d25b65c2889b095225b2622cc451191316e1e283ee98ab063c79f4b85894e2e122b6c5b3004614ec2b683a91806092a628c8a9039623ca4a7c94f11d9311e45481c9110131160e188808d6f1604202801d080e008c35b849a988707940194bf787c62fda61dd42724aa30ba10ec1ed1b5907f610e81fc98731f4c28e9260986b06842b5922c985b1b1c8c6459b880a) (ReplayFast.packedGroup 6 0x22fc0ee81db088a110ca4d89a1031a325a460c5a7002600942dc81e103b6054490f48bb9d7a06a47bf414f802600940a742f78b5e169c1f782f7118218741e08921126a0f1446588bb118307740ed81ae917707740ef81e107ee49943a686a5125e48c449c82a110be15cc48e920b07ae4ff439b946f12450bde1f783c507820eac0ee81df0b72076c0d783f7266e22ec932874d0d4a0a8417b894d12820794154836120890bde46681e503b60d8417b88db20cd22ee0ed81dd035e22b62d785a70c390bde0098025029e0bdc4bd88bb06c604f47c642f7837e23042b9819f03ba078445f88ad1dfe08e41eb885f05ee482c458946f0e6d22ae17288ab12860f0446b81dd03b627349f982511c5e085c821494391560fd2495c0250342004c0a781db1a6e32ac671825112e522ae0ef81e111560ea40ed81dd107922ae1f683c103ba16e40ed81af266e076c0ee853d11a50b96045923505ca22ac1f685b50b4e07740ed81af113e33a2474c2191c4d235e2d385b90d9e07740ed88d397b631cc86282111ca122ae46983c10b4e16e436781dd03b6165429088e91156250c5ed48ab928e079449a88ab139224aa469c5b90b4e0f0436783c519320f0446b88e9129207740ed88d2929322fc0df88da91af07740ed894912f6234e0f28bda85cb022c91a83c50782169c00980250b72076c17283ed191a1b3c22284470b2a053c4748c99116a22ec4bd88d7027a07947ad48b583b622d40df8bc311a522d60ed88b5178707945e148cd9912233264ccc9f11953236045923507820f1417283ed11d2323464c4c9f925e06fc4554c99926a169c0ee8013004a16e436786c7029e25cc64acf6d1efe08647da4c8fa7de40da646c1e5091b07740ed848c991325240df88ae990f07740ed909f21de083489b48e9878223a2174d0a3043240fa173d065220e093c76242e585ca0fdc2da85a703ba076c0d7889f20ca4344106910685cb07740ed81af07ee16d42d385b9113e4cdc0098025029e0b9422382e685cb076c0c588af05ca0ba485442e783b63eb41738199115d32161618c7f9c86084485a42e79f163ee41738f58985b0d8c6164c7da176084c89048db8d8e236a63dc1df03c20f0c7b0802d075125ee4a486c712f531ce111820d1c7d31be0c58df498d331a40c68197033237ea634cc691cb6062c6ff4c69832a06247c34c6598ca31a40be81891e7d31a66328dff02ea383a632c18d032e06046fa4c51832a05f47f84c4790ce21ac3d687d129ae0e0c1f44c458b6a169c90283cb0c9e3d8261ac1dd03c24a2a615c8db0c72232a4f9c3d1122d252e4a68639129514f64a1853d1299250e3638942939b24843638934917f22bc36388be92e72484455813d1195041e0d08106917b22f431c88be92871b244b9453d8d8a250a083c3d9078a48d207ac6710e9103c607880f50a7a37ac0838e8c938f27cc4e389cd0c6e273a419c2a510660a7a60bc037074a067413886a30931005e00b800d0199303e2be842925f5300e33e92ce97931b2426a4bbd885214fa3bfc23f053e48cc3bf8270977708fc05880e928392e762bd874f07ba1d125c2c6df20312e0633c86750b7509ae132826b0751251e49681e5128d2db62578e9d26992dae046804700292d9e11f9241071609ca302c6250c0a16ea317cd550c5d121e20b80c5090d2d8625e857109cd2af62b3859295571bdc9e786f0802b00547854a4d802a378a4f5c01529190bce00a82f292ff00546e54975802a4cd24b7c01516c125b600a8d3e92a700546b5494f802a543a33bc0150ced196600a8658928b005464f4937802a4ed2499c0151b49037600a80dc9253005465b491b802a502248ac01519e9126600a849890670054419490f802a501a320c0150c81242e00a93ea920b005495145bb802a16ea014c015005123f698a950a91f31d4c07948f3a9ca30ba476c4bd0cd315743344127824e0d0410148e7a2e21402471c8e311ce2d9c31b8b6a91cf18f431c8bba91c72ef45b6863b1791237639285d10c9d23461b48d9e9193174444f48b9967e0ef457348819102348a454c60122e9227e353865091371adc576488f806e089444748958e4654e2442c2251109224e47282a911bd223e1188c0a9113086401b8225198922161068d06910333bc6938d3303aa347a43dc20d0446303a422c03719de33241088c12906f0294139483187ba52fa3cbc3bf014248f23c8c7210ea91e3600a80af2aad1e2e00a80b724cd1e069578dfb02ea38223bfc0150bba20ca052c015014a002a39ec01126091b6e36d873d1db211a4766473d88da11bc8c946dba37a3b8c23591988d6f2a440df8a1e86271b142ae8312862f1d549804015802a0c5c63445418a7215042c9461f87c21d1a2dfc3bf035516b61ec85ac8b6f0db494145b38ae631f2142cf1d050a4532202c3db24810a5e05e8270802b005414b401d93d24ff200ac015003a10142d980bd258649322d9c31712e916b61b68700852f0c5c14b45a58b4a4144832822d1c5116962d28e5f0446441a2d2cc87044239320d7d225035e0884112820d219d06be0d7820f292d166e9fe8f21284d15263e9851124c1102607382a2802b0c5c4858c47002a0c5c48594251ba5101e31d8c8e8527391c1108e5880470a4c2594015803a1014203849b24be127c2c0801501ce)) (q (ReplayFast.packedGroup 6 0x41c01288c102920ddc0a78fc7079225a445e893c829f009446089ff05ee009446082c306ee07740ef814906a21d2c00d801303b6041c1a485b50b4e008414b856912da232460a81b707be195c04c814f12ae23944964351804a23041bb81dd0292077c1a8853d03424f3c3aa453d804a23044ff4351804a23041bb81070b6a169c1e483c7117a1944492896112c618e40a742c3804a2304483410783ba00944608149119a041c1ef94c30d4a0bdc4a841dd804a23041ba414f83ba076c643905104264302083c107004a23043be82c112c100962dc81dd03b606bc30881490b5e169c00d80250c3a053c35386a50a7a30d4a618b67079a0f6c1a8816b11be0b0c4bb82bd087e111c28189168b7307740ed81af029216bc2d385b90c3a1a940a7853d29860f7c379414f83ba076c0d781490b5e169c30e86a703be053c4bb836706c20dac45789591165053e08388cd049a053a4bbc01300360b0c04480ef03ba076c0d785af0b4e11140a4861d0d4a1a9c8229107220244244e690fc92b3481c0a7493d92b2258a466c77d127a0aa408348c1829216bc0a783c3118223324b4c1dd03b623be82a90c5042644ea466c14907d62332443c5690b211df615e8106891b088c7204285842e38ba0a4c8ef029e0f0c7b0824d02920774009801b03b6041c24693f301121df408c88870d420a124b2c2150442386a477c969020e0af447749518026077c00d802106ea0ddc1ef896d13fd0d461a8896512a125a60ee81db120e123460b93f292cb0d54459495b87ae485a48bc965116627bc4ad48e5938a245c5ea810705562392496c97712d218f44964907920e23ba4f9c9f311dd05260ef81db0292053a483d093120d305e223859498170f2460a4bdb817e3c625e1c36125f9255e49e892512c6255c11c83bd0c7a4bd4a0d48b1877a506c31e91ec86a30d441b288b0972f155c930920096c30d9c5f349598d8a2562557c65b24bd236e1ae83b318be3b6c1c091d2858707740ed82c311b631fa540c6ad0c4a1aba4f7c6df27721454a93498f83d225fa2f0c06f008617844c74331866e0cc41d449eb85b251724e6c469293e1a149f049a18bc601324bdc5570d8e1da43e9497386560c8c09b494f8346242c25a494d92be10920fec1fd000905de7c381771cb522861eb88a09297142c5b0426b806e09aa243c56b090d1e5e2b187969293050c60d44138076104a4a3c34d155d222e157888a928700dc7784941806e31e249fc03715011f9e02087e692770f0ca6f40f587c603d22dbc3d90b6d079e2e781e69273175c8c4419d8726067217fc1dd05fd24de3228cb4926b00dc662492f806e302a495c03719b5248e01b8ce691d700dc664431d869e0c7246bc3df2a21232e1e98b96917f068c78448a1855e41ea44ec3e326a522661e489ea8be70b142f9489787c2253a448c3bf28bd223601b934491170ef46dd42fb8ba230ca172c03705f509fe1f0893684fb15f4a664107820e237c0ee81df04fe0b941c583c307964f0413e42e58026009417281df03b609c444580bd10fb4bb443e488b93fe221e009802505cb239484b83db182e232a13fc10711be311413f877d13fe22fc49f82cd110d09fe1e18c4513fd09f645e893c83c303046f6410791be041c0f082b1056622320f0c10703be076c14b89fe820f0f0c7b08631011609fc08386a703ba077c0f081db05ca235c1d4410783b6077c1e18f6104e209fc325810707ea0f6447581dd03b607ec24690430d42088c13e81191c81041e318808b124609ec0ee80130042033408382b3113a228444588912a2609f4350848c91231d4444b8c811121041e08383d907ea1a9c172427f87861df415982b5113109f613f8f3504fa43e2491c1df03c21c841ee83a892430f8c1d4429787960a5a3bec5b50b4e077c0ed82710efa3d82246c1dd091a24748648213227d2476106822521e5236e0ee81db11b30b0c10682231c65235e1f581ae919b31ec0a7453d83ba077c29e48cb87b631ea464c5212549231671a82131cd114f61f1853c91833d8445182f6917f0f0c0ee840507b63d8463d93f105ed22f64f788c4916b15eca3848ab8dae4c0a44fc20d044a43c2449c55d0d8a143440b48898a421652442c2d12a051b3e28a86e50e2914f633882a08a7715cc39c414f829e0f7448b85b9029e0f741ec85af0de614ec1ed88930dc2077486381fb11c914ee0a783d911d50a06350905284ff196c142828104fe3c4a0a7c5a70b72053c1c9853b0d9e22141fa853d0b6a076c6728d3904a2374446482251b8d22160ed853b0b4e16e40a786cf139a339469c81dd041a344a29dc14f07260fbc29d836d029e22143908916910b16e439085af0de6169c30e81dd03b622044428d17041a33aa442c5b50b4e07740ef81db0d4a227c150888519c23314673827f0dc224ea442c1dd041a345468586e104a2248a440c5a70b6a07740ed8cc9108a3504222843f113e220229dc14f05ef07740ed82e51a5e33241098cee85cb07740ed8889110a336a0a7c5a70b720b9445582f711be14ec1e083c507da1b3c0a7853d117a11142238595119a076c0f288b51eb642649559074917b18c435788bd1f7e252c09e8c2b11b114ee45582e503be07841d481a11182169c2dc86cf034218c42a6801b001614ec009802101a6121449581a1029e) (q (ReplayFast.packedGroup 6 0x47f24bbc27104ea17447ec49758a5219a2442c37318b50d361a68884891b12348214971803200340aa496b80823a424b4d54317e629fa4b1c6c90e3125861b4835d14ad2576061802089a7146c26949598d92050464149578d7204cc263493197f61b845e948df92622e2235dc6710752490446f833386661aeca6249538b46462a02fcfd300bd254635e84c692971b1c3628bbe90834bcc420459b8ae6166a49ec0c5249d24ee36b838492671d34a3649318dc22dba492cddf15b1246e30b83610e3121fe43f8b5292332fb43708bcc8fe3155c30b86370fe1245e31b863916f922f633986ab117a1ab247fcb51145a08ec0e389b88b3b1c8c94240d981b2167237cc0d90df120ae06c882a847728b411d88fe922719cc638878d121b10ec35642ef85de05b2063c0c703bd24261ed83c3047e4d0483c48ff937206ec54f48bd8c62022c2e883c3127608fc96784050c86180468280250e4612ca32ec637268d096e3a7943c847722f4596927d117a24244dc9205210604e47998099289a2d4c5a78aeb01b218e416383bd11fe118c96985091686157436290b32982217c4328867070608ec90588050f5a135426b825b0a5212fc2e78c6b0cba1ce2484c8bd210604e479980990ad226e45a78b390ac212ac31b92a50a122d0c362872710ca51fc43349038ac253ea47dce8b09a923de1ac86c51a7620d4a47885091e305047d748e58a3a23861b1897a918f33c455548bd969a26e40e48a2c8eff48cc138877f05b609aa453c43d093d21fe3708b1e90db146c362903d215d1fc636293788fdb0af45d247cf90321f3c4364745829222f2341d0b30a6348ec9fe44e582820bc2269c141179111d63a7817288e31d441d3440187c21bbc1c240d98d0603621ffc3e10dd21d221fec0a1283d0e162c0874481b30e1406c890887f715ac0d084570afa303c243854f01c203942618020818b02cc062802081b3036428b88fa86ff1cdc39c86d70cb6245a144c23912b5036627288c708e2100448988a7120614c40e4887f0aae0fec1ff942501b20a2473d40d9a84a155c1fd83ff01b20a2604c80bd08e90366a1288f7027215cc38e83fd11f6249426980d9100a0dfc432842905123172298c1cb11e110061c2890881b310041ff855d01b2134e1fd84010aba134a238c8c71226246429888e10aae11c448d88f088e321fc1fd83ff284a23dc3f6890b121a18dc23887f1100a239447d490b87ba1d3493148e18a62242c478893d11f62394362880510ca0be42f488e10c6e481447b47458e8a1d24337875a8a630e144be8531070a24c4a48897892630e14498855d12e124c61c28971070a2394362880510ca4e0439389310c6e48144b5490b870a0734484428fa8360aac1474531921625c223ac8e108ea23da272c8a709ca23ea273c6df126513961c2890909ce0fec1fe84e5129635946ae843d0a6230624a5c4e709ca0ff44a885318aa60fec20083fd02fa0624298894a92a325446c28443183d254621a8439185113962a984e4924b154c1fd84011cf604e426993130b11139e1c283fb07fe24244638919039215c40e5855310fe23c4a1288f709ce1fb423889130c7a18dc49247ed870a2424253893c89cf0fec20083fd0fda1fc4406880509cd253e09c8be889cf139c0ba84d292170e14485895c863f07ec18f4945902253da49ed491121924ce1b1871489cb1c7420083fd07fe15d436f84e4925b1b143cb4925921a259c47048e587f61004472480b8d8e0aac1e7880a9237242c47d480f8a421d542ca438592260e1447d880f1215214e29a8bbc870b0e14341c91311f61a0c407c51b114d0e1648988f1070a0fec1ff887f118e15a49d7924d284a238404c88f70ac211d6a0d863d10ce1fcc23a4385870a23c440787c70ad2231a407c1bb114d14c6407880309a50e1647889130a620e12341c56507f6100485786c510a514c62b283fb080223ec85786c510ca2014268850925a6165447b87510d0624321c2c9190a620e141bf891b10be482c4924531918e15a446489030a6223ea494c75129ed2496463856911924ee4481491ba16623ea341c3fb07fe12ac34145318aea15742868530922f10a424a4915a4be1cec981490f8c6e233a341c6370d05242e1fd8401120f1b142ae8853185d24063a7859491cb1b142ae84d08a630fec20083ff0e361b1484d85308a4f0f047c844d789ae149c26c48df8b023b3a466c9a5191d230613182e4917b08fc1c682d904e648cc024802091670f2c05e9232915f0d4c1ac834f14a922b6034932b264e28f244cc0472a0a0542436c3af10d9225e2ab91b527f922062b487d68437395410d90c890fb085c11190408f1b15e49b040138026253a3c5c01316d5181600986048efb004c5c0467780261e2a32cc0130f19005600980148c83004c52645bb80262262179c01305e516e60098cfc8b6b004c4ba45af8026254a2d3c0131f6114f6009889686a3004c33b42f780261962161c013128909fe009827e83bf004c49941dd802624a20edc0131235053e00989148293004c487410780261902014c0131215009600985ba8043004c014401b84d607ca009c025118221f4161814f0292009408385af1146076c0ef88c106ee481c44088ad0c2207741a48013003600843a589f30a7a15a44b688c907be245c4728900829f) (ReplayFast.packedGroup 6 0x327a2c2c3af188d11f60ce8cbc88030d64367428382ce072c14185852a760e7c5108a33102e0f3c51a84010cb61ce4438920d185e28aa200c4291b9e520c96180e10b76318423e416785060e7ca9d85870b0a160c5138b2915f2129c5988401166a0f5c2c184010eae2cd45998b2b0d8a1fc458c816716121b441bb8c2c82cf0f245d883c918e231840db816715c910065998429080219bc5db8b191b9e520c07085bb16120d345954bb181c203942d78bb10361059e201816698771b145604ba58afa2e9260dc6372a352ec64f5867697430aac5224ad9827e2ec234dc63b0d350a0e14181cb2a760e7c5148a211466205c51a8573187628aa40bca330aaa15f42c18401144a0d4c1478a1f0796318405e81b114564c2c362852b102e28c436b866f18364c4496149d190ee13ce404930b0b1111f650f8a2306ba0a3e1d9828e87a70f2c05e81b1023e038407285ae863303842d742838b060a0ca9d839f13a21004a42875706322be45948b33166a14741eb88270b122b9440f882119c2482c9068b2b16621ce4362865b08fa17a218cc5830eae52144e88a6314da52bc4138589147620841e580bd100648340d88a6502721b142f48ba109ad059e2be87390e6e196c36b94830cee059c2618ad90a010a0e6648b350b0654ec5138ef713a22c6457c8b3307a60d6428e871b09e61d6c33781ed06e22c2452991671a921b1c16883b910be4e7409487bf02ea0a0c18c44f396522ccc2798b310c6e338432a91d499c30f2c2958b2a89e719bc84891c3290645b42798371093e4b0c07085ba8d370abc34d4cc993a233746648a5c99bb2c6466dc51d003b15cc00e4cc98ae64ff443b8809295e1622302d2e50c090b6e11f82da8e8b022c3a284b4998b31648ed4c1fa26a43b4106909c8437086c88790d3042e399210dc21b045a307a65bc22b20b132d6101857d0f0a4dcc1958506914b22940024cb18462085c8794c7d8462088c8534c199a62032460c488f911e304a281c69123a9130626085028c4b241413845fb8c4a17ec350867e914b229463e4ca78bb20c425e9c3d90b39040ea848bd3022a040c6f94c058786510216dc1ff05b602941d44bcd847e0f0c5e647458c62301216dc2db04021d12652c6c9169132863e985e90d8a2c3264fc2e504e1326637785b690731c8441c4c978ba25382217c42f0bfa140a647c533263d32361ce8137120932262bf8eea990f114422585d50f6931fe0b18d9c98f7168c91f4c79845e08cc72344c189821bca639cb0528c22bd213bc27717f6193a638c429265127ae0b389ea82d74c1c00b816a979b49245e68272919b233482690bd042644b2614d4ed04ed2efe5df92b1045a30a20b5d50502d53176864913f04264162322c7230c8a0672622c045258930ae6cc8e65185645da61cc23f07864ea492447a98b3e1ea2345c68b224510661ed823f078649245fd84190c9d1a2e61a91c50d16473a61ac6870d22471a3d1c1a30f4530ce8138274985706447c748e9810223a2539c5570aaa29ca13cc66b0291080e13c945727a6080ca319080911f223c61848e9a77e15b44748e1a9853085471b4c1f842a390260dc5350a0a47e427e4c1984e22fec0264c17a74a553c0aa4bfb84ee1774138472f8a96497a175c2eb0e5d2fce4b8926a97bf14d465846098c1217f42284bd3a2563c7407e8e54979b012495349db834634b228cca310a322d1a0f8c1f11346263409e89da9793114422585d508352486390823f12412efe72c90cb042e44025dbc66f25852eb61e581b4974b4a4428348af915e2e92529cb090fa62cca457c8af14a505a60b481670041294e1b4835d14a52e964578a5d06c62eb25c4cbdf176e1b145d84b819aae09c2282c5350a092df616983468c8b1934322802496df1b1426a4b6ba2ee3ff40c28e6496cf216c283495d8162257228bc5170a3a29f256cd3110a0d27fe11f8270912f1b84465483187ba48e2334d3d328c620c20a6c583029a502a2cdc6c515390aee295898c829b166c4ff859b057654ec83c823f07960684334814d138226fc44b84290ce654ac25984048b3754ec90283cb0b060724514859b25aa2aae519865d8a5628aa2cdc1c9145607245199205145212a42cd865d144514ae28b852a93e727cc4da4a4d96622cac59485170a562cca44bc9af112e26c2334c23f0afe0f8c33880f51dd61bac69042bbaa760aec334814d13ff48144da83cb13e726f498589b7137e14ae25385550d8a18dc2f4886510ce21a440287f310121624295852908e650c4641414d92ce3f340a649e9937e260c98589cd936e26c44e2c6c50fe30d6441a4669857626b490289b5135e19a43f884a71379269628e89e88fe348144da8555137e260c3f887d30a522194402897d92b226da334c2bb2a76259c4e087df12fa26dc1eb866892fb0aeca9d89670fbe26bc90289b50aaa1fc64df8c39130519a62c389af0aa626fc4c187d3112e0ee40a083630afa10a442f89b11b3e19a490586d709761ce4283865b02d2025215dd53b240a07244be8a21145228ac5198583039212a42cd92d505761fc22cdc9671f9a28d42cd8a2492fb0724a9d8a33240a07245148a23145619762aa87d310d2202443387f3095207242c18517284e14ac29485730cd228d4a48813925aa39ec04c865c8feb1fd443b497986c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d1c3f781392a0608dc178838118e2089414640d9837e2a94a488aa3094e036454b8aa30cd20ad40fd90ba81b3322432d8fcd197a0ad44314007800e0a4406c8afa8523001c5a040d9800e0364143c9b5039228a206cc0d9000e28a206cc167000e06fc54d83d70ae6168459f851d01b22b9c45c8b370d8a42cc3f8886516361ee47e6947d1615036663082870a6e217c90580d8850f02f473d8b37027248045858fcd16361b8447b400785222c1c1488325000e0a4451040078522001c58184a70ae62c141438adf1832209a143c29102ce06fc1438a92852313942038a8f000e2a340b38291078a14ac53e44078ae613940038545029a287c20386138b06170696a89bc8a8b15cc27285550b82129c2d9865f10e221d443b920d0ed6202434d85890a8a291c31b85e90e121a5a2a2c291000e15140b345c189ca001c518454588520f1463080bd024631c49618e7b010a010407092e50b5e07d461945318b061d4c8ea44e5800e1394148851702cd14662aa88090f9650da28bcb5f16ba0f142958b4a89cb15cc2aa84e5000e2d6c2b981670522160c3a9851924c62d1c1ec86c50fe22c8a148c007052228d42b985551462139625389d10b650a460df8290880f129c20342918aaa2a8c55384a70b6615cc4d24007800e0a44192ca21039226b2148c0071442059c00392b5160a2c1c1438adf077a506c42f886524161ee49fe8af707b23f3462d8af50692079436384e515f90a1e60c8573160a318429b8afd0d8a1fc457b83d91f9a316c6398af50692217ca81920b070203665578738801f06fc549400781b20c94007800702ce0fdc1a4828714922a3c5308239283621943b18a7d0a2e1b1415481fb0e3222c41159152850f03641928007050d0366192800703920364192800f000e0a445798b2704060aa466b4291864a059c00783f706920a44003854515e22c949fe86e110e61d8c838861115021abc35686570b4621241549150864b003c003816707b20c9493186d8864b06fc2c187f51f9a226c55287331529003e0078325000e059c3fa8a35050f28cc37c8a1e801f230c0e48007001e03664e089b10a624b5a007c8c3064a001c0b380d915e62d7c593863d16961b74362800f00fe080c15481fb19a249fc862423d82724f5a06cc3d70a8a2c944888cf315e24ff43708359047221cc43a87c10ec61ecc8388715085217045a486c304060aa40fd861311960a1c85c823d01b21fa4844454587ae15cc0d0857d12b6506c42f920b0e721cdc32d86d70e5e520c214925f1b9e4b0c2a28b6724d64eca4adc57327222b8c67787f091870c9400381670feb0f147e6952d11861fd45798ceb162e08e431e83bd10ce0aa40f2951c91872c5457882a903ca1b445a486c920a91fd61eb8573078a0f641f78fcd034215542be88c32836217c90587390e6e196c36b87f4918715f42b9834915c24e443e9897b10be1b5c90587390cb61fd6397842924be373c961862b0a8a4d045b3473384720aa40f288b0864b001c0b383250db2160c44d8a3514661be6512955d14551b6600381670b06226c7e68615940e28cc511879514550c9614881bf0b060f6444d8aa7154a15cc1eb941b0c7a3f3442f808b152a482c1b186c70afa1ce439b84290cb61b5c54e86d102a61cbc8ff8dcf19c605047c68cc3064a17361f683a8852306fc36c400782ce0a4400385cd029a02f473d8139145628cc51a8a2526161b142b993fd0fea32022e6c14d017a39ec63085370a6a0f0c1ec8fcd07de1fbc1a4839d196a048c020925f25b2196c1a38bbd0dae14242e6857307ae1ce44388a2b14662b3c51145cd951e25ec52d40078522001c5038a2b146628d42daca250a6242ba003c29102ce173412686810b063f343688153140e28ac5118a33146a4c2c3628143240215cc6048faf10ca21a498888050eda3e6426b800719990a460b386150522053405e8e7b0df24d0c0a58123023e4ab403580e10b691be60a687ef06e60e5c62d46dd96be2d2c58b834d164d0a460a680bd1cf6318429b85330a6a0f0c1ec8fcd07de4c2c3f78349046e047c06b81230852497c043865b25b2141c36b86dd0ae60f5c399895b10e621d43b187b30e2e086414846dd96be25ec58b4615837e059c2aa86150db32a9c54b8aa5153a4c2c330c573138918560df83c309b60f647e683ef154e230c54a8aa5069215cc1eb86c70a3a1f4c4bd885f10ca1b6436e920b0ec61ce438c86610c2a1be43f18429083e2a74368815302823e6256ec63b15b91fbe1e280bd052e1fbc73d4cfb86aa0c7a315c62b23fe330a67bc7e901b133d67c0936699e714745194cef8d8a2ba200ec01d15c5027604f809c99d72d7ca0d8af299d314ac57e4ce796b6506c5774aab955628c265ccb4715de518436280bd16261c9c73d8631197133960df8aa299c715f42148d2899bf192466f4cbd877e32f233cc3dd0cf133263038d76997b0ee454a4c9f837e2a9264cc6370c76291a623c6370c762bc261ac3dd0dde322433ccc9906da1c0433c8d76985b18643564c198a3a28825dbc3d714410a0e25384a91321059e0b38283039628a25d8c3cb1831006e2ee801a8507118c1414605a63a181245ec6931869205e3a888bc8a4f0f6429340278a1e009a2e6c0ef0299043e035810e8827173420946cfa0f208fc1ed84b50786) (ReplayFast.packedGroup 6 0x482425c69b11c22b841de88499b3e2c3212cc3c5253e1a6c1ed8aeb2ab22d44a0d83bd10ce039c33994730f5a4e0c08f8121272e0a8c11b93b30132318c8ba832d04be16b40f28b0e8387070c12c47ef8dca33020e1c5130b061fbc37a816f03862c9c0ae86e50fe7148c80c473982ba2c720e1c1c310e649442b88739164a0574372940f16911ce60e18871241a05bc2c1941b12b602f473d811f0246148c04283190e71070e62981c28e73144c39c817f17091fbe7e687ef16be2c5c0138b4a8fdf0f6462d83491f9a1ce639c887110e6200c90687630fde2c545a484bd12b11fbea3086df28222c3239cc739241e2c1239cc5130dbe483c4708af484b303ec5a9851d04b22c7c5a8851d138a2d0a12ccb5315fe0f5c07d858307b23f3462d8b0f06922d44a3083b90d8e217c432886724161d8c3d687390e32196c30886a90c621fbc5758239055209623f7cc610fde4b0c29182650f0a23323eec1bf000e1f7454f8513037e2a9c55286df11c22a547e686228fbb155434e81bf154e2a4c907887110e648343e087dd152a1f4c55247dd837e2a9c36f8fcd152e057467d469d837e2a7a34bc0e5010a047232ed20f15f114c63728b268a33057436f8b2689e7039442544a598a62a5a0e1d20f15ed001e0e18a290396001c0e18b28800f070c51481c3000e0a1a239c1e5058218e48284007894a001c1ed8c5b069211cc0e18b3d0d362b9c2798b41167e0be443287630c2e375483844f3800e160c23984a507b6498c3988752894b070c15d425983ca0962239c69d03860a1a22ac63b17c90b1e90c8822854f0d8c1da94448387070ca9d8849054e070c0038a351466289c2b9855509ca28c42538c1b09e621a20e1c2a7000e0b1c28c8473130628cc51881c308a911ce0038697058d115650383c50cb90b1e00382a7146a14c40a68983143e070c50383c508aa28c451982a7029a287c31d8983058e12a42b981c3140e155441382f9077a2134284885f0fba0e0c905865b0e6e1b5c2149303094a14d467c4455946612a404f85550c7a506c43386730fe611cc22a925e8a630a9c34e888b0caa28cc51884a70c6e14c2445c007110b160ca80486385820794828484b810a0482424c697000d17be3a99262854f0a9c00385ef0afe0724a9d905f12660f144f947df95de18f45ad45ef90920a9c309814d039226ac25387df109617ba424c849054e0534003953b078a19cc6e78429258633e2424c2a720bd1fd607393b68cdb19b461642a783960a9a375c3cb047e02f45fd4297847e0a5a153c6eb054e155400385830d3a2cc42538cdd18962cd23f4c7e916651bae0e586ea8fe31e8c0aa46eb8dd60a9c28e85550b061a74598875b094e0a64a4285888dd7072c41086eb054e1fc49068b332836338457247f1854e001c2728b308fd3506c57247cb81be038c010477f87be06841e5823f017a1dfc93442db806e0b6a399c3af17211be631b8aa48dd70a9c1cf46dd9666209c57246d986be4bf2148cb2316260a445ad401d8b420072153c2a70d3a001c1ed92630b061d4c34bc67d0d2d1b0e3b585a08d3f3f3411f87ee8d3b1394003469b847e19a43f7469781ce373a334c0bd0d9d188e073867328a90a9e1538c9e8bdb18ec2d0c2c127fd14be0df8aa68a3315fc49944e581ce19cc6e744bf86da5492153c0070b0612fc2bf893327ee14740df889b15462b74a0d84a710d214640738cd5054e53d404c811b0dd645d225fc0070b0612fc3a9933b0a3a06fc44d8aa7154615cc26bc4a7104d12fe003840781b20f6c145c0e70ce652240b3c11f024200fc06940d987b600d611f9472800f036414380d91452059c00384071216036457d88f5167a168459f851d09ca2b9c45c8239055e18e417c885f10ca219c43487b1100a1eb43b58809283e222c04c8e7b249a04e459b85370d8a320c26b852f0a5212fc2e78589006a497c63887d50cb6035c311828b0bda20aa272cb3f12162cf457d83dd0e42316c59b83490d8a1a5c58d834d161619a427246979f9a2c2c30b8679a07a1f4a203c0d9057728a40df8a9a81b3059c00380d920be0f140a68325080e287c51994910c260ab415d440783920f14a4889f281b3001c0b380d9144206fc5498b0512162c0c1e28ce881b303640b38007080e0f144858aaa8a8b08e415794ac880f52445198a071462129c487863710ce1dac11ec2b527fd03660b3800707ba1c8406c890b047a2d6c2038b250cf219a415a84e50caa311c2a2467982ce001c11e80d9080e0f74442440792161bbc6448679051b2d6c2538b1516b62d2436886c9056a449a11ec167000e036448583c507ba1c84146823d0cd2101c31b82b509ca19542a2852b163915160fd90c089cb0f140d080bd2686316c73d93670602052c4bb8905056a02149df44078cd2242c5918b470d8a07ec203865515de18f415490c0880f242c59183c507ba02f462d8e7b060a19a418081fb12ee43148788225207d08f648583c50aaa0f7420384a70c6e14ac11e8ae928360abc34f423d817a316c73d8b1d161a0d2411e440796462c4c148c34d168d0a363778c890cf2322432d890b0aaa0a3425386371942219c3b5869c851b0a3432a8aef0c7a2bbc58983c52a5a07941549050851b147458986c706c615543e988650ec61c643dc885f0f620ee463080bd1cf6)) (q (ReplayFast.packedGroup 6 0x185450f4317945e0c5c40f4813877e15d4a9847ef8a42112218bc825062e19c44f84317862e298c41289f10ad20f2c0da8139102629b42b08637104e4a9447f850914ca12f436288fa862f28a441289f10ad20c5c4f88569079606d409c882711fe28cc51585610fdd20965188825144d209e46485210a6a14dc48a8594904b28cc5148825076632bc42f920b146a0f449dc880f145920961d98caf10d61f449fb8a2106ce3102411c6d123012086a158982903f28a45188a27146632642b08c1b103e287c50382c501420d9c2c2481f946628bc50f85690ac2306c43387ad10ca20144648a2d14561b149158139246e327404c8c8b14450ff650f83fd140d1e761b3879c90274bac4c846718ad20c5a23bc477174229aa23bc2b9055e28ea123c3d90e9a19c412384768fdf30bc362884724551fa60b78fea8f2b21d43d988730f82225a35fd3010d7e0b0a3a3ca1b141e284c36288348ddb09c4091811f17f64fa4021806b009a008429095528dd31ab421d92c28ccb29245478a5b143a1e5453e41db8af61d2c1f08c4f0e8e076c37486ed0cca1abc64b80248fbb0e3c1228d188eff0f2464e814b0cee06da3afc4a1093e117c21685ae8e7307743a446e785a60c4236ec0e30cfa328a361c5211bad1a7e5088a650286295234ec4530bfe112a34bd1591d9211ac8b64669944a050c7e68a228bdf30cc1ce8ca6894b25743c942bb857600740038b390ae2119458d8b3f166e1b941ac9113102634ea232c15d16350aee00e8465094a0aec16383e106da316a252c01d000e2ce458584a5167d17b604c85178c720be49799458894b009c59b448389062acc0a08ac8890704f409f8bb888cb072c59442c7839600745a082c7003a2ca400e851d0ae62cfc59b89c51f9a2c6a163c01d058e2c2c00e846484b3144c12c44658a26096459f42c7800e2ce215dc01d05750a8602384828523057458c42578552095a123d09707ee0e3c19682a0843b0574373911283db217c9f3886482bf0af4577401d8396007207dc36d02bd00760e48007048e03ec59685130ae22b9400e8b330dba506c253885f1662203414881ed043a2cac84883e1097a1b5c6868b1885232cb45848b330a26160c47086d70dca0e141f08b1881f700740038583052215c428980fb058e148c1e085710aaa524432a84a50a2e129c6738b5b168e2194434871b0c7a12f436288051b6211943af45178aaa1624413882516b61dac2f644a595e22bbc2958ae8858f06fc2c1889b154a524441384a7154503ee003801d052215c42899491058e03ec253846796262d6c0138b4681f7144c2b885550b12209c4108b15100603ec5a442c78aaa2bc4570869f15dd0a8e253926085231a7448583c50d850a360ae89b0848f0a3414889b3073e2ccc1238ce11661091e003839f268602f45998b2d19be106c2f78b1902de05745958b2d048e160c29184671d3211ac7ff4291851a001c5848b2d1656009c599428d803a001c2c183dd0786259c14682910546550c29189f3078619a405e8c5b1cf60c0461989770b3e081446642a392ce0f0c1ee83ef069206fc2aa869d152e2a8c2b885130dca129c30b82c70b110a464b3855505460a444dc85710a2612942c488230ec6145c4ef84008523259c1e183dd049a155462d8291094e4c2c36185710b122084401920d0e722d2407d8b148547259c151428d9f9a00744b380070d2e0a344dc85710a26155430989af137e1a7e253926129fd0a3600e896707ba001caa183c30aaa1b0c2b8828d10ca21a440288090b12129c58980fb168d0a3662d869f049a31cc14687398aaa32e431b8ca08d872d3c5a8852b16851a5e00e8967000e0a8e0df85550d3a2a8c55285710a26129c93082a28cbb1c841f18da1047e0f1c5fb93c501be004c0148c4912dd17be00e85a187c20872297c3c3047e0a7c46b81ff0025070e1b189d881f71b245fe401d8396072400e89b3003a03ec0e489c081f7007407d8007038623fa28bc9d713ca009c4f144a5894e280c4ee802713f1070e0e489bf0ae6070c4d78fcd13d1070e0e48513128e26c41ec8c5b06921b7c4bd40fba0be00760e180fb003a145c59a43198d86209200ec1c3000e007418c85730aaa2cc42538b2d0a26162458c92e9103d0c6600e80fb0386001c2b985551662129c59685130b12207c412920b0ed616cc57c80e70efe2b9431d80e70efe1684572401d81f6070c18c85730aaa001c29784a7094a144c2c4881f104a482c3b585b318a62bdc34d8ae30c760072252c0070aaa14bc25384a48a5f2c8c5a78c530dce05744399251187a2d1a18cc0fb0386160c18c44a599b62c7a18cc3d90bdd03ee297800701f6070c34e839f0aaa144c0df8aa3094e162440f8821241648342528fcd154a0a8e65e8cae84b31b7c47041c3800e070c12c8b2d166a144c18c80e70ce63074090811f05464e0c24f8ae5015601bc2dd843d16120ddc97f836303ca418218cc5550cba21c490687e9079602f460e81b10d2e0c645294259873e070e3ee83c5000e160c0e1869b253e0d2412c851310961bd40b785230e722d7c59286df02ba406239cc739164e2bcc3f78b4a8e73144c4ad86df077a40646cf873890970f1434d8fcd2a5a212c58a888b15e1212e7e6869b078a54b4289929f0692212c36f8af3162e222e0f280e70066) (q (ReplayFast.packedGroup 6 0x258e2c189232a751cbe1fd8bdb0e461cbc32382c292bb0aec516495b981654ea4acca9105f22a924a6ca07143e206451949498aae154c5a4494781c21272192caf5128e288419282bb284a003a093c127173d251ea9d893305762882499c5831247302c77b46bd858a28da151c2a3121d0b7e35e82de88031cac83584008f8b1b941ab831f0f8a1c5a48ac35727b524460fd870a91f70d64a1048f78dca2f6247ac13f13f923ce46f86e516e123865f686e5179d23763728892901b12b42548a708e6700fc977471587661cca36ad26118350786060864b129a078208dc6d5008e010408d42e38aca1c6c1da80a111ae506c42f886902521db417144e98d8e1c544278851101a483427448d78c7a0284a5d941a919f0f14a9648c38c2a411430887a51c1600e245cc75303f1225e90086cb0286490a42ac40b24e5212e3188c5e906b1e141038075093d208672f81891f15207e03d816c90272bb40f28b108f2b021c04280208ee304ac7b9476f824e0cf23a3c74705960ac45d4474797360ad45f147378426430a24ccea7056a126210ec57504391c4633984088e174324a3191508bfb17f44514701a5fe1e9408d46ed8dda06540bf8e128ddb39840be8ff68b6f0db41698e390c3a332c2fe85b68d9b146c4b1431d863a1cda332c36b0c2e27ba317c515067518568828f572089183e1bd87708a8b14544b442ed92921dbc176452f8b02039c33e9362897f4dd41a3433b8dbe42ac907431781ca0082176c3b705d9090e1218de685330f84941870119921d2213cc3af103d097e1ae8c40812309049f4406f945e0c5c037809104f228a4515855b0532097c51986c50c6e1c9c433876b10410a662b488c90123024451440958aea1b7ca0792532165024604a927d0ea2024440b909707821852048c09528ce1424519927d01220f9411d8299125249941ec8349145615d43a386df1a390a665db8298812b28a404a833b04bd0f362ba86df28d6503a19dc8ff079a025419d93010aa223fc51a8a2b14662e7436286370dae1c9c432876328220d241fb433b91fe097c19d83cd9456156c28686df146618dc362872710ca1d8c388433b8e9e26545478a1d095618dc9c588ce812b15a49808a311e66420ca26852f008e0f140d0833b033a02541ed9079047e11f43f8409591fe51348418139079a1b7c04a8fcd097d02562b49083182e25c447f944d02720f344c184ab078a1b7c98c85790b2218bc42a809508761a2a25fc6f50a8a002224cc65f0f290cee7999083289a14bc13388ff02720f3402383c503421b7c33283db20f2183c0aa895d093212fc9b39435067630fc69e82231245183e096860f0f464cf446e864f0b3e1bc469e8dc90d2a369a332d44d210615a4799852f04da099c05881cf0cca16ec0518579182211743af842d0c9e01ac2e8844c8ccb51340e785791e66420c02383c50ad206844b88155182e04bc0968ddd0a9e0ea422e83d907d6193c2cf85d124de06ba297c8ff02720f3402386550cce05542978c99146114be7e686f50e150f365468a8f14fa158431b86c51d1648aa12fd2d1132101be18b8a2f00de097c13cc7511111097e12f8a2f062e01bc3988279079a28a213cc7510b2a13cc980853524fa0fdc1e18929072a0e5c1ec86ed02de1bd4014813702a60c141808d5104e609e437443cd8ea249f430a83c107ea0f345198a2d0533100c50f425f862e01bc048d491146901be5188a290532097c18b8a2f012201bc29785458c6e28ca297ca3314421cc42978a2a87fb10a496188c8812328bc12f857707fa039c08f841902ce0244214849c87fb326420c8a330a8a32bc43387ad07fa28822a2c3bf077a282214cc25f062e28bc14c884300de29d45468a8f14fa294431b852f8d8a10a446492c325ca4c740e786cd056a450a14cc29914e22a34545874f289a05cc2ca8d430a12151214cc299104e29d214cc41905320f6c23a80e70cca047c0b38fcd1c92023c75a42998a5e1d3c14c90f5211e0fda297cc99151e292452882af0ac229f45248a51143a1b1411c8b8e883315a4464425f862e28bc41a825f145201bc4098a3080df4ebc1ed907901ce4b3c20c8861024219ec05c80ad00de412c99980211f9a14bc191815328f1204e9d78a33140e28b44098a2084bf28a418b8a2f109628cc41a8a2d1462287c5038c471456206405083bd0806143436288670706512c3d6825d0442097a425c569254a142451990830272212c445c4f30efd212e2b0884b10ca1ee4402888b1482252ca168a5691171e745154835862e28bc41a8843146920d65178317145220d45198a350e9e16542848173111615162a28a7b142628fc5278c99121e0efca144545973a1b5c3a783dd0d8a15143628655289242bc1a4886907e61db41e08ccd0da2238c8fd45459416158450c8a0919321512445c6551a8632648ea846b234611046114835a89a29d45428a49210604e4a268569254a2a3c2848561283621944028a7d0f3b12f45b74317862e289a201c40327710c5e18b8a2f0f3a20d2425c56128361f4c51c483593e215a43eb8a33146a28ac4f88569104a232447f482587a223ca3ceca2f062e1e745108825146a0f445198a2b185e217c90593b909ca28b23ceca33145630bc43587d107660ac43ce48258e961f5c9ec866f0dd1207e15e93f48c2b) (ReplayFast.packedGroup 6 0x101e15d8a21000e28b448584d084870aec0038a29145a32ec5038571080e28c41218a32880f0aec0038a2d03da101c5038a2b0546154c51941ed8b063bdc0f6828b85760a2c51183d304890a2e15d800705c2039c0908c1d143e1c0462141ed857628a40038a2d145632ec151801d097a15c42c18a330a461b443638db703d9036606c828a87ff01b409042a3803a288a121c5590545053e3378581029e0ffc12186a90c3614f2404c76105b91fce1ef9454862f024418b47c587664f7a26cc55d09b1082e2b0820a876f0edc44b47b1877a235a366c3630d9916de1e085b68f3b15743ce40a7a576029a3afc6c711b50a0e141806e875b157c9f1425f875a097a199c0e528b50b7e539806e803b0b8400e40a9826a0b7a048c0ad0121029e1ce8332800702a400180a68e3715c42a4470b81ce1c022aac555253d1b2ea488b4a836f15f40db468392ea2e5a12ac68304aa094c7424683a12a25548974651a3323eb426791de8aab0e3c2aa45c198ea2d222c4c6e103f60aa4385455581ce422a2a9c143063107b636485550e3651840f68b968a630d844bd44558c7a1152289c225044639b226fcdd5135903164ed80c489b31b2c900884709b1135e05089c2895b404c8e084df23590b8ea599460833f067c17144a98952152214dc29b2585116e36f86e5157d0c6628588ec848b09142a985550632116c605849d945607244db445b95aa091218cc2bb14dd09160ec953b03b2160c12283191ded09e63e8827886330b8400e80e70ce613cc9c1877e848b116c00382bb143e28c45168245063228a222dc1d912650c662b8831887e71b7c29842f9965207344da423b815e1ec20ecc2e1003a08ec7e68623078208ec0ec942505762aac51441d983b20b8400e823b0b06226c4e8823d05f2166c2b8852f0576091426b8a2885f30b8400e852f000d0766170801d0782076484b423b934a0b8400e83c1261608eca928775132a0db44c883bd0ae60be40e48a2b0d06289217cc9cd130508ee98582e1003a26942c185c1058208ec1b683f3132a18e466a82f90a4633b4a638651225d0fce1b6930b0b060be429188ff0dea144c22d913285f3417c170801d000e15f417b845701d610cc24e423b8b06170482f930b05c200744d283db07820f941f989950ea60be443288690ec6202466a867d0dae1f1411d85710b1212b43af89b706d634ea3e2c2e1003a001c17b845701d651d23b4c76927011d7e1e08775132626144c683bd216621a4404942705c2007414182f70ad6160433e80eb0ebe4eca18cc63b094e0c642c447c188ae504a3d9cc79224208b4736445b8dca2892122c0070a22257206fcae5077a42cc59540af848a037c22d80af012d1ec63ca81210246038c32c472d81ce303a36ac28d13050bd662e82f5123a3172330c23f176117a62f48c7d1cfd17a689f8cb71ca916be0218cd88b434d24658951f227d14ae71c8d4a8983402c27191a4864b1b7c4794283850620344c541b7898213fa00ec1b7003a0c920d8c5af0361082e25386d4803b0074295820b146a28cc50383d727720efc438920d216628aa295c01d04160d4c268c4db2a8615c451a8a33145625241eb93b9097a0c4c362887110ee04e4401920d10124ecc26885e9284e15ac2348a2886f7182c0ab4353946a0c7e5138a2b104a28ca105c01d0416524400e820b146228cc18f8fcd14490c7e2ab8617056a14442b886e506ae1c5c427885110ae1ec43df920d1012232c5f585890d0a0dec396420b8b0654ec1cf8a2712460f245148a2b041628c418f85a114490c7e51586e506a6224c519420b8a5628ca00ec01d04163f34163801d037e144ca128aa7152e0f5c9dc86df02ba0d6443987c1063d144e26d86f502de144c0e48583132226c436f815d0fe5082e00e83c10eea00741e08513039206fc26d8583057619841b6820b284a16dc551836b0c2e148c8b7420b8b06170482f8995240a493c10589aa8cc30aec00e8513037e1984a128aa3152e185c0ae87c48cc30aec0e4905f132a26c490286e506b226dc66089aa803b072c2c1953b1246007459445b58aae156450d45b398aa383a251c7210b02128a0dbc1b712c6257447f94250b372a7c0df8a2c8417026442041b792c60c940db820b2616001ca12823d07821dd473b8fcd0b3628ac2da8a068b3715cc0df8a9d138a2a5a11ecc9f1465082e00383c1064a160c0a6940b132a493c0d0856b0aae02cc0da930b0b76082c4c8857307ae15f422b843318224bec32d80d70a7621c443a8877241a1ecc4048589134a0ef497890b3022e26da105c3c10e420f743a6857f1e4a33d41f941b7800e06dca1289d1047a1adc0608fcd0b3606fc5198a25077e15f408f8a2b01ca1b14341820b1469166e003942513a208f435b8fcd01822a945038a970a3a15f408f8a9d01ca1b141058661154d082e7e683dd0416185c15a81fb218a2ebc85f423d800e5094126859b037e28cc4a6863910be2194433920b0ec61dac2d98a35186a08f4512858711aa1b14515459b849a001ca128aa5140e256428e88650ec60dac30b859b0e3127466728a30836f417c0a680070782160c2b581b7013226542e08841134b287c0e489aa908308e4157884105f1265651981c9137d26464e081c91469258e4c88963132a007451649959322258c59c4991800e)))) (q (q (ReplayFast.packedGroup 6 0x15dc9fc44d989261d22268c5d1041112a639187250049129e2eb861c893b0e2c4084111800e2d6207cc11101f10b9e0038b0084a70b9c12882531d4111f624884ea87c715a464e439f85460eda1aec0c118d90c669fb8afc85f3001c55042e38052048a16dc2db161a0b7e3628b1485b71b1c65242c7858e0b6a07cce5101f23c6a16dccc518b245ec38391f2858f1b044148c5923ba1c348be42a7a2d2045c88542a3800e204a145c0071171044608880ff1bdd08f611e94a6850f053433980eb28a90a0e0038b3a84fb001c57642598a1a08f461742458a1a08f6423879c84174c243954201800e26ea0fcc007168907b60038bc083b3001c5908d5b11b907360038b1083972e1c31c863716f507261a78da8838b18e431b8b72837f14343ce41598d6a131a09dc007165d029e00381f8803b001c5ab400f800e2814a268a00800f001c0e281cb140e003c0f68c150726007400381cb09a1007600781ed000e072c1f280a70b060a2c5188ef7146a256c90283d1144628cc2f98a1e801f001c0e581cd1305001e00381a7003a04ec00781ed051609f42cd413b800e069c09d86b713a206fc00e800f039207645118c75040104ee00e813b03910076105801d000e06fc0d382a3001e07b42ac859b176e056442f920b0a76196c9be420b803a001c0df82a304020b8c510401d800e06fc11e400f800e069c82f40078402001c0e4800f20be007416f81d983da129c122401d940e029c553800f20be09642cd872d03d9003e2ab905f03b2281c00e800f014e2a9c1eb82c70b06518436382590a3a217c2cd920b0a76196c22b922902a62a74368931111e107261cf80078402029c10582870ae6001c16381c9240a09144d78007014e0b1c2b593b3027248142b989a528c21b1c121c8650f720a9a003c007240a091451180070ad64ecc09c9205143e51843639452800f0a0c2b9800711fe090c053858314463f34291954325921bd46de8245078a4a7c1ed81a1047e4d0c3678c9319e211f4058883301d625b2121c57304850a0e2b980a70c260a0c16381c9240a493c4d582450132145c4d742838ae6184c16d8283240a493c2f68a1e85b7029c2c195010b690a0e2b98282850f54ec0f68c0b16122fa409c8c1507260a1c1fd8b2c850f080418c8b2a8417082c10080a7050e0b1c2b593b30ae6007416d80a71322072412c89ae850f0a1c2b593b30ae6007416d82870ad615cc9d9813905460c6424e42db91fe305c60742878ae60a8c121c287014e001c2a988ff0aae12a44c1423d814e28d2105c01d2a76082c2888a54841754ec0f68be9027215ac05f820b0b0e2caca9d81ed0402215426c420b803a029c10085830eae1b1c36891d8840308040e48a32840308f41ae8573137d05663e98a32829b0f2c0d08bbb0ce608fc1ef859d2482080416d814904e504ee053888481db069407640a78e42029c0ac8243048a0f1c10583e30cba08fc09d814d0d75082e00e824282b3090c053858302b2248c0f64159848609140538583029a056447f92050a7a15c40e682f9137e26f44db850b041514f62c18159048a48141e38a4c8487090c29e81cb144514f612180a7161113461fd8a2c86bb134453642bb825e0552121c35d0486239436b82bb014e160ca9d853d07160e121aec243014e1342121c0a704860d7490281ed2a750d76053839e848728cc12181ed0a5e029c2ab835d143d090ea9d80a78486029c29781ec85bf186c51140a785be090c0a683c319aa19f42a484050e8a029c49042df85be16d40e48245135d16d61228a2285bf524416f82bb0392184c82f924f137e481404c851713490b7ea4885b50507001c51982df05061c6c47f45b5848652442a48613146631d44d24549847e0f0c39085811806335433e80eb080a24dc44e8641206a193441b42438a920aec00e85b5284a090c30dc1bf1529090e341861b0a920aec2da942529222a8c28e82428d0706fc2a4461b8a9206fc15d85b5284a2a922dac5b50a9200740e489ae8b6b152482f85b503920aec2b581a128c2219440284a3097625f22dac9bf039215262da861b0ae6053447f8571003a524451992050aae0a0c2a48a228c3708f400e85b507860f7430d82a320be07b406083ef0692518436388650ec6054c3688a0714564c2c45d81430e321a54341461ba92227422dad4910b6a28842b98a33143e28c44c18841055a026492782868b6b0914a488a230d6e08f463a89d08ae750940f645538ae215cc542445b88b624920dcd2ff1f7606e20d9d2ff1f7606ca13ec0e704f914f660a8ef68a631a7c56c8407827a0504560428b8516101c288c1ed039606fc288855703b250946058b0883b307b42c18ef7152a076400e4511847a5094268440783da14c460a838b0a22242c14584070b0624ec47245318a22160ca488ef68a23101c145802703da072c288942516551446145840704b239da203c1ed080e0a2c268c1cb1665101ea12823c851707b41458407284a16d41518a2303b30764253c0c10d9d101e0f685831246288a145c4db080e129c3a6828b1465129e5198a350a221b7c298440783da0e7c5f4813914660c64515435d9442289c1ae880a85170b842c186d12a86148c36391e684871b1c4bc946083db07b4121828b0576001c5168571197628ac51482a3080e28c42538b971465) (ReplayFast.packedGroup 6 0x1d4405b81cb097e32f4a658a9c897f0e9c03741cb95721b1c50c81530da22b4c496851b004e3ebc56b858d119102de14e81ef0ea202bc5ce83491f9a1a6c79994250a76195405b806f0272072c5898b3d07721b1c2b087d310ca1ee43b182f10e8a1b4496c9143204a060490441cb815e5094037869b053a07bc3a88349097e0ee42b894cb039515c625f86c707720a740f78751015e509434d865506923f3439488650ec621e428486d10e32450c34a91d0897f12fc057456f858244dc43c8447267d12fea12806f0d360d247e68ae1077a532c58644738f96218a1d3c0e725a6421c21e933e8723158447241ef815e0d247e683df074e4cec1fa8a91075611cc38581ef15722834a658ab483df1b1c368856e808707bc97f804302450a7614e839108e70f7ca0b83f487230a741d38fcd109a4cec548429d853a1a0466a8752853b3f3414e857116261a6ca1288cf0d8e211c41486550da242a214ec2f91f9a1a6ca1288cf00de139436888370a8a148c151909884a702bc7e6944f01c612fa057c555015e0fda0b0c2531d61046e32e859d101611cc2f640af82c226441ef8fcd253e0e341c8839307860cfc1a0829d023602bc2d287010242047c01f8169054600ca2d2c11f0cb204cc110c56708ae1c1208dcfcd07be4a7c1c6833f053a0f0c380898f023625642d28221087e111c4374959a53e0f0c08d87510d071f2c3a242218d060884828822f213d08861148221226d046e08d8cd526a1046e94f83c3131e3f341ef838d067e0a7438086810d4a046c4ac8683a20e45e41129064823704847e6870103fa256408d90691df6411483185a920ba1c0c21e927082373f341ef8c5b06821c04090895903fa03bc08d806f0d06441478a910d10aa10f487f468384a208945488683027a3e224c8c3df2779058614a8160931f1a8c32a44bf87be12fa4c5c18902fa3d22298ce0502ea3862203c531080e2ac24c1c6d11306277c8b449838da2260c8b44985a202062c7ba492d962604f44964983838e2e224bed2c3260114f6368853c83db04fc0f6448d891a43222e1c4cb0b85127613894ef093917be1e382750bde09c21adc35b0cb925ee7bc81891c9525e671181630e9125d634e861c843f087c86d821120f9087e115821f206525be02b896d9f8212c24a6cb2b037a2a722abc94d037a185c55145538aae06340c5855320c1155e2ab81991e9d258e1bb86d90f011b9e1e386e692bb0f3c230473987c21ce24adc73d0f0125661b5806e929b185c4a643d387a63bda4a6c94d15892556551894d837a2cc24a4d15522ca11ac762493b965206f454d446588ca2ce23c3cc87258514de413880e88c315745b043318a6e1e1a13bc537273d02b61989442812f0904056809708c209da307c51b0c1d24de1b6816e926724cc51881bd154524ce07781a702be28c2233cc0b00dd057e35b89bd15460da49d78467182a381c04c8aef16b61d1459e941b02be1612233c3c908cd24b6589814115a52496261815492470b2c16085868573248c2c382b90e59248e15782c50ae524768a39529227d23f68a5869323ad23e6310943e91e704fc496484f8886048a307c3590dc20f5436288fb1b3e183c42748f18aee1d4455e48b78d8a07e2426c57118ea160a175c56505d5181631c801c89d7115c2bc8604898f13ac2634605a10e181425044e78a2a139a41ec59f296d16ce2b39418880721341c1840283271e049578c6e832306442d9819b032637d20c8ce091fe2064479c47df955218e456647cb988e2b9c31c8b3e8e8b1f7c59e41d1955a2b7456540c782ba2c8a006c1a307220f6c06387cb01c622dc00583ef008e19640378f5d29460db4195800c818f068c0e88745018e12d20e8c3a307220684187883d11da074404586311802271a41ec1a12815003641e8883001a0292476c751212d0e8e00580a507460e440458631180d220e41e94e911062662184c3a1006e0c22472d03d0e4d23767bd81891c99236e362859a91af0c040d948d58a1a1c6a465ce5302fa3fa2410c821032a062c70048bda40a502a45dc5d50bb61aba392c3c7075225bc4c780b911090dbe2b981fb0e490a7e11f80e710c20a7c1ef836e917322f4345868d0d2a47a244ed039042e389a44bc61d0f6a4e5a449c4c328ba32341c68272910b0e34910487787664f7240ac0c10c9610922e1c5c30a3f205428f4007800e358a43ac00715a11d1e003874680df001c0374873800e23e242bc00716d9215600388fc908f001c5c54841800e5322079c00701e520de0038bc49067001c5d54829800e2dfa1a5c0070695204e00393c89023001ca1145a9800e16a2406c007145d202e0038a428e5b001c5b244b1800e12c228fc0070a3d12e600384b8896f001c25b4725800e2f2a38dc00714f11b3e0038b4c83a7001c0e946bb800e2c8235bc00716a91ad60038a688d07001c5b4465d800e2962320c0071769186e0038bc68c27001c53f45f3800e297a2f6c007150d16d60038a168b3b001c544459b800e2e322c3c00716ed160e0038ab6895f001c2574573800e2e6a2b8c00715b515660038bfe84f309e443545579f563d9c1098f548aa745bc10990cc8a931524112822b1825152661882231a5d14f64ef815303e23efa29dc75521061d4a28ec08d023253f228bcb330a2306f4552450b8a42)) (q (ReplayFast.packedGroup 6 0x8f6799806f017e15a446488ff25a6142411e9083027228ac519831386261e74362855d06f220149c6423d80de481479980bf210604e42b4944d14924b4c464850911fe2a3c11e8a7c8ae3027c35b456f88ee1af2217c12104010a1645c868b085e0a122aacac3119110be34586890d1e45020e1c36903850d3e0e0834f1365064e0c5817f1e81060e634806e82ef05dc0c18192832300a43124185885e521a0bbc19102ee05ec0c28dfa8aa325d4229447d8c1a1804226415990b611f40ac418382f2061c0c18dfe8a7711b46e145199ce206247d1450591ba14143428e4703123dd2282ce4f03123df225fcba50a0e130c18b4001895e215c3fc8001124d12563a8829e876b15e43e0435f86e6054c3688837047607b47c6435786d60d9c1ab8a5c86b70d7c1ad86b484af252476084691d85091e09d801d18c207e4408855105622f9a04fc27d1f9a1aec00e81f9077a0d5ca65880c80c33f3404f82e7048e0184100409f84fa08e40e682a30552007404f942511620a0a04fc3b50402027c12b87ad10ce48040fc406184fa027c1e282a32a5a203415f80811d3e38740878060813f0264927809e863b0f5418e447387aa11ca105c6c5041512361b594ca88e70d6437088fb288e2144292948e8813319403743ff8c7e3cf21afc36506be19020f6c1ed0b6a19740a1871a83db21d40f68582869f06f44cb431b8d2a47ba168d04b26f618343058607092908de03c8de91c461d0ca21412785a60f6409341c98dc22442094c6e107aa1c741a782d124161efc0e481290e6a0c6c173823728c903ee1e080fa8397072c58943b780261c921d3c3b3077a161a1cfd0a5046238b210ec21d0f863c0204fc09f05050e1e1b18b12815f02bc037428b847e0a2a1b0c51925910c9636f88f685d7002447e86870d0a44a2167c32511bd0a7e1ed803511f10a2e01a83db01ce460c99f41ef9e8a05f4701411b82fa3802071c165209d02be0a98c68806b00d4057907901c6046c7e6804324ca1b440e5836104a6419a0e5c6c7059d02be0578fcd065a0a7c1a4803501c60a2c08d80af0dae072c5488af10d8e512428485950ea22bba0e5c39f02360e1c3638349006a038c14580af0dae3f3403781ef167a15843b485090b2a0bac0e5438782363f3401a80e3008602bc197828b03ca0e1c5ad87511fae054c0ba8f5e83df3f3401a8043015e0cb40f743879f9a00d402180af065a2a2c0f7c75103de165422382f481c70e7c7e6811b070e038c83c861706c22bc416081e50c29038e1c386170d023f341d3865515e2038c3e582c11eae44da1d3c0af065a3f3414f4387870e0e7e1d38034871f44ec3449148870f02bc7e6838720f20cb414f438782360d8405786d702360e1c34086550d8e3f343e58822870f1b1c1a487cb070d0bae09e87968517046c1ed8035015e1b5ca128c5b0d360d2414582eb0d8e1f2c76d887910ca14243b343879db621943b1871285d70a2c34d83c51f9a54b4a1280e2851700d4841813907b6316c1a494250d363f34238811b167a0a2c5ad42cf8d922fe2145c3b90d8e158439588650f72094c178411b9f9a0a2c589811b0c2e3f3414580350d3650944718655162615bc570411b82363f3454a428b823600d47e684711529046e7e6811b14460d2458a83bf015e1b5c42440dd8952037208dc03507b63f3483c83ef24ca0e3c5898b1515c2206431c88670ed6039c152865b0c2e0b0434c4035806a3f340e64035848e046c167801d1f9a00d40f0839f05f100d6141811b07b600d413e8247059e00747e686c70c7a0ee417c82a305d60e1c3d84247823602bc1ed8c5b065a1c4208dc11b1f9a0a2a08dc3b707ee091c1db80af26761bbc7e6832d03de1e9417a93770ba2111c08d8545183d0ede057873b076e0cb420443b7815e1cec2aa42ed8d4a1d4a167cfcd04770d841b5865c816f24d44758217125d02be05780b7003902be05780b707b62d6ca0b88ec815f2e7405b8fcd015e010c11d88c90ace038a11dcb5116be2c5457886df03ca0b0482b40e38d02195458a847315e102be0578b9d016e038c30b83491f9a1a6c009823b00de0b3c5528b5f162a2d444f7838105da2d22167c521119214e44848504847708ec060801118710a1689b86852271094e58981e515dd038e07183ff04a507be2d08f5701b312349f9820d050902de0f780d91f9a1b4405b81a702a60b3c1db813d1f7d0ede3688fbf027e2c32167cfcd05b507be06c8fcd016e01bca1e86d1034e054c41b865d23c21c6a06ccfcd015e1b4405b81a702a60d241ef83ed03de20dc77f88650f72036432e871b076e050c44881e5195632b416792a91015036605780b703de3f3441b83ed0da2069c0a9834907be036411d81a305b214ec1d481cd047e0e7e1cf81f881b302bc1a480b703de03643a684be81b302dc0f781a707be03643a9453b995a04f40e644bf849e0a7643681f8849f185c35b41ef815e02dc3a883ed1f9a1b440d381530aca0d241ef81ef16261b1c3e9886510d21ee43b68b47076e22440a18ccd059e3dfc6568cab07520894127823f10da29120f7cfcd0da2069c0a9834903de12fc7e686d1034e054c14e88650ec62c3416d813d18ea246c6568cab15d206044848f44853b48c458641ef897e1b14436813f1f4a1a547bf40b7815e0d247e6829d03de) (q (ReplayFast.packedGroup 6 0x14840028281209e08cc221843d0066411c82481af021e058c74f816508d60002119d0450502413c1198e1c8213059442b409782fa01ba011c097209210f470e80050502413c4758cc7277e08cc82280231df203f421740238f120cb43c283df000a058c01181650d6e1ab41f683850ead025e0849047000a0a0420e844d012e00cc1d783bd821e3a7a1d7c281209e11ac1d78163076b059400043af8502413c94c87d5257217ac0c8d02d00d2108a04bc10905021074226904f208e00141d78ef9032203bc04b816510a906460808200812f0424140841d089a136c8238005209e0ebc77c806327423a7c01f950b0fca1fec077808510aa12c4340868f08c64164828898f0ea6261c1378097017a06442c0873b097e05a41af80d52a8d0ebe26d8281209e17ac0878e9f25321f541b3d2b9083d0426221843520920a04827852302120d9c1408163277d0d9e70e80051df203f41008855023a1a3c05190508213110c70e843520920174140904f0bd6136c21387e50ff600140b286b70d5212dc05181091d3d0a0614084471c390a0600283671d3e042421d90490882411c2358281075e18742f28c771d3a12c21d7c3671d3e0424220904708d600c42de85c506cb0d943ec43838ff6020425b4367887641241408441208e044c1b3817d032a06247e190451e9a334c3c5902d1df217e44b7846920a2174444b436780620174041806f0eee118c1b2c7fb09610a0621d90490882411c08986810bda0d9482885f105010d9634084b71d3a31da1aac65f0d310cee09f8244863312340e4430f97de4e4a177c2ef203205f473c42ef832e060470b42ad839226fc4da899711e626aa147c73d061e0bba13cc4591ea2122a12fcea327860e643de425d84fa072435d83bd06aa52c211cc13f037d081621487ee83f307ec39289b6839328ac0e481fb136e071c59541c9969207ec4db81c915d20afc11c8b4704ba2d0c36581f90ea207ec4db84030409097611c8b47039228ac0fd89b703f20974799825e84bb07e44788ae903f626dc0fc8b3701a20ab42388afc8473072457483bd03f626dc15f8a2b03f2185c31c8cb303762cdc54e944d1e662d2c04c82390a162d0a11cc61706d61b7c332851507061c5c12e87af10b107260fd89b703f207245a382cd0c2e2d2411c8afd07b608fc83c8279153a06848419205166e158431b84ab26f20b6c693936684f307ec4db81bb145508e60e48b47169228ac0fd89b70472097e0dd8a9c847307ec4db81f9289a3ccc9028b4b0132240c59b41c983f21d441e181fb136e259c49488ed16960f6457e8b1d05660722102d43d166d07ee0cf8b4703f62c3410285c115d108160cf81f9040a210c5958b49275e2a740fd8b0d168e48c443587d104be0c62102c1f9275e2a740cf8b4b0e3a2cac1458afd168e0ad432f81fb05b61b4430b913b25c645220fdc1fb16560d9c0cf8b4704722ba416081f9169218e41028b372836161404c80a1248e2a72102c20515fa14bc13c4205833e07ec5958b4906ce08e45748b47079e0a3c3e78b3718162a720fdc2790472067c0fc8f2d173a1d3c12d8603053e0f9c32a8683040a2bf458e81fb21ed09e65a4833b153a07e413c8b2b169608e4574819f168e2064450885f10ca2bf49058763006a2c743708c53122a2d0c07385090d150cee0fc82ab8ad2222a13ccb4b033e2d1c11c8ae9058207e41f283af0e3a2a742338365101e2f545a1423983f24ebc54e823915fa0a2c13c423983f24ebc54e823904f31c745954239833e2d1c0fc88431f9a2d2c24c8b1c833f07e41558b4b033e2ba49d78a9d0e3a2cac145875112522bf41ec8b1d03f61b8478790fb11121bd20cfc2ab169607e40cf926504f1067e1558b4b033e0cec11c8b2b053e0f9c57e8589163908e6155823916950cee1558b4b067607e20cfc2ab169607e40cf833b8ea209e20cfc2ab1696067c13ccb2b047309e41da8b36833f0d240fc829f15fa16542848b0d05562d2411c8b4b07ae07e4363833b168623c4a068b370ad2067c54e42ab8c7a2ba41559491165518f60fc88b515fa1d2c4218b2b056254bc1a481f910862cac45a8afd11020ac41e78a9d169215943a588770c624fea13cc2ab04f22d2a155c1f9116a2bf415583cf11022a74126863d28722cda13cc3d1169209e4a0d43b583f20ed457e871315d20aac5a483d10e3a2a746058bdb10962c32389c5670182192c9c9463d96921594574863d0e251c960e38a2a8e3b06f45154719850609f414782e6848b0914859471386ce21da385c6b70c7209f2382c3bf077a2a42380c6c516651af69dc83790e551ad63fd84ae893b0e5c24e46a190a64a9234fc4ab0c6e4e1a34dc5610f891a2e63892a48c8315e44a3463f8da220dc47782e9913e0ba2312d09921d60834898450da1aa4454106907288c311840fc43138a1a0c4a30ac3c71701082e2ae820a81c74c34071412786da049a298c98b0a61181e11f87dc880f101c34f42ed8e760bb20d8c3c9036117b601892128b6b046439944d18d421342253c601094d13e627c895686130e4c18445a58ad248dc020885c8a5b481403742bd857a0ac4396429d901a007430b836b053a0be40fc86c50a3615744728637063b4814141429d901a00741b58617053904a618e85250a5a1cac094885e8b0708fc1e183db0751) (ReplayFast.packedGroup 6 0x2ac0a5841d08aa2d3c59692650ea20c043ca812100ea0362121cb4f24fa0ddc22a8459169e090c13d927d176615a46308b7506c609c2203c1191e45090e5a782c508aa090c5f08495174d090e22c8b4f08aa11dc28d824317322e4c3a883c502821b241fa847307b22e52121c45908aa2d3c2b48c6108e22dd42038bb302822ccc12194a688ef2f7424a8ba288ab07ec2b48c6108b22d3c22a8aeb16a20da41e8855d17e9119e24b844c88b3119c162856918c228d411e8a6714822a0c1e88a5712c21fb453b42c588b22d44a26856918c211dc5f48c0b027212145758639058a1d7c587448596ea31d45d94477a89a15a4630848508ee2dd2242c2ab0ad2318444086550ad2318448b894b0da20b2c8a1447798ea0aac587445991022d3a22ac88116a5113e59681bd153d10be8d1846d232d10762b4877e881706f44ae8a92880f2ecc3648bdc8807101c0a98b891f1900c6018893084af252429d825683a30744548863b0fbd071659981c508062de208dc11b031205d4708411b82363d0a201c63908aa2cf21dec13f02822a520e0c1c113650e961428954870b0efc6cf894c86f70ecc468894c8643062c0c681751fe10c16299853506090c3e981832f17790c1695e84fc85530af42b982a90b0d07fe1ef80e70e2219cca4481ff270616ea147c6551052451a138c1e50552230a094c6e10d8e0ee4094425ba9560722105c51b08e507b636881ed02a620dc7c641438da207b409ac1531f5d03b63a68620816b2034037943d0e9e28d405a823d145a281c51981fb077e082c3348244816b1d4405a823d0e6223fc5198a07077e28ac10582450286289409c8a23173e16b41bd830c816b203411e806f0ace15e495280b501da05bc01a828f18da49d46268953107a4b7475984a926c6003419040ed816a01bc2b387c7047a096c2b3828f18da0c3c275878d274a207a05ac06f016a159c3e3825b026a159c952838500e603b41de413584b601bc05a85670f8e4a941c28037074a0f0c138808d123d02d603783db051608fc47f80b5060a191205ac16f00de159c3e38a35254a100c12d823d02b60f647e6873d081605c414783c3016a0fbc1958883026a247c1c2440b9302264c1e6898c8807096c037806d07460ef6110813302d90ed62b38121024601cc32c857908ae068ca8b425b847a05bc01a806f04b6159ca1e92a506a213cc1c280c10cb216d40d1813304423c4419580b7816e21ec422402d805a300218dc69306350ebe23b856f14950e2611f83df24461fc209ac583044204d44a843858af2159c97d84eb086a50621c1c75112250d464279272860b19ec93b878c85930b040f2802e8567045434985ec850317c43468096846704cc956417b81de0b220b2c4ad0982138426e90068213148434540fd83be08843c684c506a1020e02392d3254d016e15982e680b353dc1e183971851015e2bc92fb27563ab2018c6e50dbe2f5a017c03102123874011904d032e00ba018c1091c3a008c02c805b1f8640b401882d1208900c60848e1d00b640b402e90490c1a01647e18023209a1c343839055251a415a017c1091c3a008c8268057209e03f482b87070dfe411482a81650062411c21b800520921f843f58779005d00c6037846300ae413c011904d01fa415c37f90550ba6042470e840b006200140bd80ef01061ddc3fd84b90d0215420bdc165040204240898e1c82cb0594824806f00ae413c21b85ff0ace008c82c88a304ee12120b2c023209a03f482b86ff20aa416402b904f083a01bc11a878c81fb03f4824806f08c6015c827816502f617549bb80050d02108435a87e482f70424011844a81fb015c827816502123874011904d086e411c07e90552672132428f40fd80ae4dc482740578212008c82686110e1e1c0c822905701fa008c826870320ae1c2482a86110212015c2274097812e108a084c10900464134119828102f611148278023209a1c243819055265e415a140c109004641340cc9044821305ec222904f004641341c482811f8605ec21c9049088a413c0028023209a0b44037902d08c601a4084870920b241543819057065e4b6a140c17b08724124222904f008a0014011904d00ce1c2482a870320ae4d64962905108c61a3c42b417b80464134140843f209e1c2482a870320ae1c3c8228165208e3f247e1817b270a3d320bdc17b0b850a068238165000a008c826904908920a0420f87e324b20c1482a86ff0b8e415c82c85fd20a10c16824802308920a040b2841f0fca1fec82385d3060a1a043b24305800a12bc25b846b077a3cba140c023209a17d42f885f920ae414c81687a7208a1c3482a823520b108ce0c68f4c82cb0594011904d0a2a0646969806e82cb008c826851511a903f692b93be812f3a7425b40578bbe496a017c02f02260802017c0ef01061b4401783051e99008e140904f0c2e008c70e8165000a0a0482780971df203f402b8855209210d48238031032212dc3ff877924f24d547e1419185024efa04bc191012e41220c8c281209e008c9df816302ca34242f38e1d000a01740848463084601bc1c187e4812f008c14093bf1c3a0594002904f086a49e48238fc30062025c2318f69273612ba011c281209e10f482485eb004614840198443208e00140878e9f08d64a643ea92b9076a058c0c841658046))))) (q (q (q (ReplayFast.packedGroup 6 0x92e02d82010c460aa2080cccf0cda45d2079d0b704223912062c04506cd027e3c285b1093d016e2cb880d0496027c96083c50eea02cc07781cd0222007436381290d760af40a6805b0da2449c72886fb02023c6a04fc09f00de115c96080b50afa03cca0a825d05c2165c9f6924f0ad625c4062425d839a03bc12e940a813f1adc07781bb05f2007404f8355039a0ee41668c750c2e09f4659831c813f06ec17c801d01de027c47f88410d76145437283590496073427483b90d8e1494200424b81de097204fc6b7257e027c35b80ef039a21cc00e83b904961aec644865b059a31d4943827d117a0a0a125c01d039a0d340e441ff83fe383a0f4c17f1cb107960ae8b27164a0c4c58e40b38166020405a41b9832e3f92059c0b307561424077825d049608ec1e280810b3a01bc32e871b0aba15ac7bb81e9037207941188022849708ec35b80810b3a197438d855d0c2e07a2059c0b307560204037920510164fb42b583d901de0d5462d88d7049502ce1e281a10afa105c2b593ed1036115c05992fb086610c417b893d24d624944ed88390a021c8c37940b3882e118420b924f01664fb41e2881b002a115c2b5857d034214fc473854e88c30f1440d93ed075603bc12e8924882f020403743ab810208f21d3c19718a10e762ed921084ab095436d8ae6851f1d64162828e86ab3f34a0141ab80de0d540d589bd04b60efc1ce848d13f90e764218200835726f44da890f10d21db431b825b077e158c0d382011356034432a80a11dda06ac3a788f486ab096ca4889c084b70d541df806f13621b8412d4355861e26f41008751034e0f9c29e430f877e26d41008caf10be21949058763073a0e9c1d58355135a3f344d786c718ea246c4d5850920f24c6c1874355936a0efc31b8caf10ce1dac30b82b506a90eae4da83bf195e217c90589b107aa3c1a1d3c81d13710e764da83bf195e217c905839d074e26e462989b0874f196c1fe8200873b196c4da83bf195e21943b1820107fa26e47e6806f135e1b1c27343678096048a1a9c4d713390d2e4fa89a70142273a18bc34f00dd0afe141827d0d8e1e5a15ec0610d7509ee419813a8497079415f802e83ff05fc72d41d985b21dba0dfc521016a28b4037943906a5053e3ca81be81eb50e40778681034e302ca1280bf17d2048c09c83770886111c97c863101ea053c51983130391053e36886d905b6455c8b4917b09ee3b1a07aca35039220540a794390f7a03d419883ab0e2a1d4460a8ac6829f0be40038c0b0ab2272430d40f5a8722d7c122813917d22a9a076c0ed000e500a076c00704021dd41e28596800f00740a780ed062e160407a8007057a1182076d4911dee19bc12586a926e207642c09295029e09eca4880ed03420f24463839d0a560dd400e814f04f60c5c07681ff0a4607b415e88b72261092e0a7827b0cde1604a4880ed0c62022c77b83c906964f3c0ff86290496330c998434ba98e33b432b845726c215ac2d341d9803a524407683e103b10c5ea48813a84f7053c00e827b12160e9c076831703921b3c01381cc862f184c38d806f129e091213dc0ed028720dc29181ed0285091e2b693ac829f259c07681ed0a46053c0b7884110220dd47f841ed8a8a23544b441d9839204ec0ec86ce81db00740f680ed062e0be412e813b048e09ec9fb82e684f707b418b82f9079230540768811076615fc03781c90e324a4c6cf424783da0c5c17c80ed102209ec1e7824684f709ec1e48c150e310c5e07681a71ded03b60f683dd01d9082e36281c883db5244846820b069601bc38d865d0be60dc42ae93d703da253ca01420b906e1b4495f8811211a0dc48b484db0d0219bc21484b7230e45743fb85f106cd06fe32c8122828b0514805411d8efa1a94268924501821eac20b8221023a131418b41459fca03bc0a285bd0baa175c2e88fff1f96405c234803d0d2620ea007c201210604e4037800f136e26fc362820b1f9a26c2007c201289a27f44fb855b040249f44de9083027215a400786c50c6e1c9c4328805037e23244dc448b891609741f181390ad207244d988c911fe09644df448b80de071c599825d00de071c59481c907c604e40e3855b0ad21b144648b2d037e2004403880524161dac432869f0d7a4bac3eb8b3484bb097410083c9258201bc0e4801d1f9a1aec245877502221b1430781750415122e96086b7013f0a7404f425d84024b049028571101a0f24960877502223f3412e801c83cb19740f2880a890b208472f878b02fa3fd223bce5703123e0a239c6d91bc2277c885445988b206540c58df888b3390c0c48f6e88ab0b2c4de4385814611321bdc89b055e0b9a164c6a9050a1ada162c9230d6d0aae6ab852685330e2c8a242718a321a1c28242438c6e145a120d00f02fa39ba0f4c6c70cf1077636f88e083b70b4c9fb83c707c215ec25a8123023e4f3c6df806b03b607ac0f4873903ba241414c877d09de13146a841db84ea0f1c25a93cf0482048c08f81db27ee4ebc42183e10af6090c4bb8c330bde1764020861500de005463f853716fa09c422781fb0a1e2332138c2750a121b5c1a4806f0c624ebc28b838503f624ec1bd855b0aae30ec47242438ace0d449fc40ab855615a46308aeb029615a463080ab161e233c164414b81561a041628670815715a41218c9d248e) (ReplayFast.packedGroup 6 0x2f4c02d950d10c2005400e938f068e0b640ef405b800611c41e59205047e00f402f8f33018641e49d7823d210606843cc84b326fe015616d8cbe807b0dcc83c401d8832000e0948002800f05d47d04003800e1adc02d8201000618c44148bdb0c0a226a001c03d000e1adc02a875300061954611400380aa016c00e820101ce047c02d8201000e1d4c05f8111000650cc053411180b6080401a8ef680ab007402d8201007a001c33e852f0caa0b2200ec01d000e1adc13e805505f20eec18c880c80ab0154003805b04025094414803d0caa09f4088824f226d044600382c10d6d03b6344914c80ab001c3ad803d0d6e0ae430b913e807b001c02d803d0ea60804076860100aa41b436e933280ab03b4300805500b6080401a84f3040d00f60768601000e4d3c25380550492001c07686010c3a17542de934f094e016c088802f228e4464414803d08c617141b2912a822303b43008055000e129c944934f02221adc15a813b0b6e0f0484b906c8277016c1008373006a0b9a088c0070d6e274c11d910f230a1a4c8b6405581da1804003805b04020154088835b027618743ad910f1dee1bac162413b82220d6c02a80070e8e1d6c887411180aa03b43008007102218743ad910f05f60b1202ac05506ee0b8400380ed0a86044400e8601094e18749a785d5027632a4162413b800e1adc02d82011dee453c017914722320a5c31b863911b61e8202ac0ed0c02412c00385430222007435b82070f0a1d1c9b98055223a453c7f59151094e18749a785f50d62138c01785bd228e109c0eb863319ed03b60768129800e0a7435b40ed825203b478f800700b608040e6843f088a02140a2816f24da49ac0a7802f0276050c3a983dd0afe4a5c2e981d506e6316c1af41d587820c420a7c0070d6e0b0413e414581da111c0e681291e3e053c0a281d5000e0b1435b805b0402509447c83db06f50516003814f058a03b4223805b0402111421f81cd02523c7c3a983dd03aa323c5ef929709fe33b4420874903da05120eac00710520754874820d212907560378007105206047ee820d1f9d053e0768007088e111421f81cd0252053c414806f225e06047f3414f8276323c5ef84ff108202d42a28fe48287446486491472256075488e413b800e1d6c4088375221d04a60768f1f000e016c1008129039a111409d875b058a3bdc8a38d7f105104ee00386b700b6080401a8b9f05ce0ad4151802e8253016c100800702521d6c3a980ed1e3e16dc21f8087088e538c09d883703da189209dc05b040215fc377816909fa038494841298252001c1f380a68253001c3ad801d039a0b1438591468223001c3ad40f381e600bc0948c8481e72364116896481db001c35b805b040203cc088813b01da048c08580c10d26073471e820d00c104ee00386b7028604ec71e820d1c52175c3da8e810d1a39ba09dc0070d6e0a0c31b801c822303cc00386b7045a088c10b811102761a1c3498005000e175c3da90e28277050c868903b0b323dac0c4806e822303cc10b8223000e1adc02d820101da048c08580c10d26073481d40f3800e1adc02d820102220364017875b03ae04ec23194250246042c06081cd029e084486085cb0d0a430c11a82ed0f6a234c86385d50d621bfc079948b18d610ec3ea90b90bea20ac31a889a829f07340a78e4c839b001ca5c414f9c6200bc0eb800701b21adc2e586851c9e08d417687b511a6394c2ea86b10bee03cc63587d5105618cc31a859a8277050c0038111005e1adc08581cd04224304342813b2186053c85b41cd8286001c35b8e4d0d0a04ec7278e45029f10dc2208c868287001c09ec7a9269d04ee23482828253083c1138e308223001c02d82010bae03b43da861d0f52048c688811104361d4c418875a8223001c35b85990a0a01ba076c1230182344205ec1af29de00e2030ce29042e40ea003c05b0402001c00e80bd01da018400e88650ec62034088813b0d7503b61058efe817b0184001801d00b6080417c9425022203b409e820b050604a42b0941b0e4e09f431880bd105e39ea09ec0610d7621943b180ed0222007409dc3590dc234ec0e441298d7604a40e640ed85f20184001805b04025094037406181da3f3409d806105f207340a1801d00de04f415f414380c2050c030805b04020ccc0a98c0f13d603840a7406181da018409dc05b0402001c09d805b04023f341e9413b8222016c10080ed03c201bc41b83d9047648e401a82e7003a0a0c0e6862f0ac22fc41dc86cf10ca1ee44028763039a07240a084d30d9a0bc425d861103c632d431f40ed8276080c07681108407080c00e86cf104a07e2101c3e50e6200741d9875707a21a04101912b10220fa43e6920b09b6016c21484b7223a1fdc95c841f0be217d439a420380b6080427282b105cd000e77b875700b6080410186231e1e000c1258813003a0aa4864836f0e5e1c62101c00300b608043ac828f058a350415483fb1ded000e15e87590d6e204c13d801d1dee000c88782cb0275000e02d82010006039c37588b30cc20824a2a400380b6080405e81a7049a204c3a382a91d7e136c10190c906de0974001877b257235ec214911c857b0af477b431d841a4eb215ec05b040202f4091805b04021d5c05e8f7710260a0c1ba869711764842154c8410fd109762b087c50d6d)) (q (ReplayFast.packedGroup 6 0x6247de447980b2103c0f1843104f6048408d828306de02340b78c0501a50166207847903a209ec18d86af0242110402c808d06a2034a23cc40f06ee208223ac40f03c61cf408d44339c9a05f446e84331fcd11c65e1844f82460484242841c881f111c221840f088e10f4227440f8232103a230c61709ed103e36882db01de47448a191eb233e103c774444f85b61b448e89143236647ac2d48f3088631b4402f812308620b6c0c4817d1f724094219c04725b10846108802e88631b4474181cb039a04847268e6f0d2a1a3473e8e81083f039c971441d837e017a04bc069012d096e4e089bf04b6265a003c65500de054c003811b083a3d0c0c6892d202e111c80e86951fcd1076037817503023eb42238fb30da23dec7dc86950395001e003900e832701bc0bf8199032a3cfc6fa8447032608bc79b4417942a105c55d441986ee2df41ba440189da1002121c683049224ec1218954882f057454f414b8296113a0aac0470cce0552208c54f09e21006099938887fb062c6fe43fb9f3e062c8b143e9831205d470a43e78d121a5488b43e3a22a1a348cd43dd839624b47d243d383163e721e5c38b09390eee9df887d0ada38b21dcc6df14690d3e1a789f0876b07fc0c882f90892082c63d84fc84ab09d412a43af89724e6c635406180c2088c1068e3c8757175419943a78b561782001c5b30005076e0ed80028297052c00140ab8156000a1cdc41d00050816102800281eb03d400141bf837e000a084c10900050e3e350800284bf097c00143838706000a041c0830005015e02b800287131a2c00140fd81fa000a1bdc64100050dbe1da800286cf4994001435f8a16000a1aec49500050d6e478800286ab16940014351a786000a1a6d2cd00050d06756800284430884001433d92fa000a19ac88700050cce2aa800286632224001431b8662000a18cc35d00050be698d800284ef09dc00142f187c6000a176c90100050b9e1fe800285931b0c00142c5904e000a15fd44d00050af635f80028577205c00142b99252000a15ac47500050ac6a33800285531e3400142a7a10e000a151d3f900050a764648002852f49f4001428f973a000a144d43d00050a1e55e800285071504001427d9086000a13dd083000509762c78002849f381c001424ba7b2000a124d3af000508f69138002847748dc001421b90de000a107d3210005082e561800284134a940014203a4ea000a100c7bd000507fe2bb800283db162c00141e38a42000a0f0c5790005075e3a5800283a31d4400141cd8e9e000a0dac5950005066e2c980028323164400141878b1a000a096c569000504762b3800280bf017c51840c9923a0c6c28191cc8177169c40440779d121a3473a405f800602ec037850b016a04b409180c10242035c03b857925a6039c072878d019228b4510805f0cb2196c2268d251a4e061c20a847f098a1df205dc00300de02ec21d92d28177000c037850b016a04b4091812100ee039c02f8617224102a600180bf0246159c0544077800601bc2b38077017e048c054d273023a4b4a03bc00300de142c05a806f025a048c060812101ae039c5168a2100be01dc51a865f030d01de001806f015204b40908191089a125c05a812301ce017c03b865903460a1406080bb0ace118c34080ef0946486c81884b1071e1fe430b9259222a104c7bc4191800602d403780a9025a048c060812101ae159c2408479050a196c24b80e701ca28b4510805f0cb2068c0c384a30f9219d426285b8830f28d42ba8289143d053e969800282771a2439b412d80de030c221843d0006159c9398119210d047600185670872421c08c8350815302a406181230886000c03792750153000c0378567254a02a4064c1210d02039c001806f0242159c072943d0a16196405a81a30f22110421d94190f1a174408e85fa8187064400140a9800601bc2bc844727f1017e340806f01820eba02dc00300de09dc12f94b480ab000c841836d03e100f6001804702564e24464856901a900760e881bb138d006615d854e802b000c2b483cb036a000c00a805b079608fc00c83df0f46129200cc003275e016c1e59319003a08fc999859f079648149ea847c802b000c9d7801506ee006402d92e707964c6400e81a107420e6c95d803d06820324999806f0da6015202dc97100bd006600183cb0ad206d44b880030032129201ec23f075200dc4ff40198006007400a93af07960684008801929ba130c096812b00b64ccc1ef8389006e51ec1968521007a27fa02dc0030aee182c3068506807b032402d806e803b14b400e801506e204ec061803d18562fcc0a7403d803a00541b888af0276030c054803d18d20074143926a8153000c00e801506e222bc09d80c3079606843aa857b124200f4054816f066a20b4936414fa0362dac0cd81871c3105169e6800282872ca431b8b308277000c9d7801d002a0dc4457852111fe1b4409d82db054d04ee368816f13be1b547fc4129a602000a088d43b0005030e00193af079615a44b581b4816321e4001405f80060f2c9e6401d80060f2c2b4801d0369016e02d805e814f492c208405f874e07fa02dc19900790076001801d01861e4a00ed2d9002a0ddc0d083df0796007201ec3a71ae5007619e83a10711005600183cb047e06848418f3307b64cec05880c3007a) (q (ReplayFast.packedGroup 6 0x39401480b907ea0e5c03b80a31e0609ca03bc3f507b20e5c13e81290a6a06d403783730126125c4cd86e9053604dc1808299027a0cc403b817d057a091c07642bd82fa00c41fe407780ee0a7e06383dc80ef01dc076429b89ea05ba049c1290a6a06d4961844d09a2107c13985990bae13bc09b936d057901d6094812d0a3a023403a809329ee0344069829f009611f4103409387b2024c14d400d801a08fc1e18406881b0034254840789663412201c4d108cd0ff643e8fe887e70c6c1a043ef852e034415d93e487bb1bd40188e16837305f40dc43cb80060e6410140eda25603b489f43b987e621fa1dbc3c307960fba1d5c5a3299d0e4e3c3820886c703440b8434b825e40c47b9804704050c7e28d8b42862310fc10d409b86960c4404e809b15990c461a5809d17050b4e2dd8014854713b40b641f789160c5a0d3ce1710fa232a0b0c27502c2069a0f9c0e50681070e1188fe8837f385c0c48f46815b078c02580ad0bbe10540df878b024106fe0b782f10dce02fe0698e49250102b60b782d30e7a106c05f80d506de0e4c0df407b82461cf403d9365018207ca03dc03702de1cf421a807b18ae207c1cd801f0006034c91183c704c60edc0568329007106fe44a8310833f078c021873d04d607da086c19f021a06fc0a58bc302460ddc34086d10386110c21e82db088e057a0e1c6d1038614545c4917283871b440fc82db0a1e45ca0dfc19f03ae28d418f8a2c821b043403781bf029d043608681c3038e0d8c584410d869e08ec09c819f11fe0ddc0eb86d105b6260c763810d136607e44df83131381067e14e812d02a61b440ff824b06ee0d3c5e1819f0805092e03781bf0545075e12581d70cde243419e43878ac2156c4fd435da6ce054a053c5cf014e079a10fc21f06b90dc60e886ac86cf10a4228844b009e0eaa0c7c18f06490d461a8800486bb231471043518a26391c115912085bf2eb4067823a818f031c5a740ab815623fa0c9c06f0316064a029c31b00a50ae6025804f04750a1e0dd92d10df22a6a13cd00308d2404a138c5d103a21eea108c03102161a143498e4f0422430a120cc6b2496079a0e5c1e109350716339954e836707140d9814a838b0ee453341b38dbe2cd20d3c25715cd067e0de81fb05b653c454a418f8d8a1b9436f8bd082830744144405382320d02021c05300b2111c02186d105b605043478691224d050689d86932391010e02c8443088e10f4029841d00861abc0c381d10da20ddc5e1814102be0b7c0cf415f81de442c8ab916922f6457427b85a9080e3b1a0a0cbc306ee1b44077815f02821b247c6915722d2054c23483af049206cc833415f8da2057c3638b4882bf03bc8ab91690b9211a425c939b0819010e20e8b1306c6078c02c841d01b2072c3688443010a014c021837302be2cf4341824902a624b41ee84691f25057e01a83d9023a109424483512406323c32c828704f215342a582d90b99010e077915722d209042349067167a122402140d9966224cc5a7405980b2014c091840f038a016402f805303c603bc0af80d9125a063c02f82230da2069c0e5895f070d057e0e2812100b2017c02981e302be0d741bb82b882bf07140918121011a016402f805303c609ec13886930d1e057c282873d12f6110420f800304fa034a138c1210246016402f805304e2125c0b18371089a257c08541c580b2017c02981e3086210cc0e2827b0242048c1b38e4704e20dc41fe436782421a4c28283671caa073420f41c586ee2f0c0e286931c8510ce06c892d0da2072c701443182460164029840f82a6092405f868287fb1a443498e6c86cf37e47238e4b0d1e24b215cc69308b107161fe8e58834f24b436883dd03960acc7c9415f82fa062479b40d981de069c055827b04922fa40af81c480b3016406c81210572110435786a903a20d9a1c3c1891eb50d9e0b1837727310ae620e812101b20164340805303c603bc1c385ed05720d9c5e1817d08ee09847f642b98242048c1bb837303a20f64355831b05720fd40b18351181a062410b8f62870f0484091835d03a21aac357837182c653ac085435d86ee2f0c07a826102fa3fba07ac189032a3e1206cc123024203d41ae81d10d5e53ac2d880d8848311a41d740f586ee1b445e182db1cc50166368805905b6394202cc05902a604440e8868100a603bc07a844106ee2f0c87e85ed06e103d602c81530242048c08881ed008e078c05580f5025a0684354849709264d9400c802f045634ba02cc68100a603bc02c8df9031f3dd42f68f7108823de4115895f005d0166340805303c603bc02c86af0882063c12085ed06e2062405a437186ee2f0c8804241831202d41bb8bc321f9063e0778e471c8a11a42e4803b107501660e8841d06ee1162029c40f00a601640c788dd0839016602f84330245014e02c8153025a04a402c818f12e2054c20781230cee04bc0d68121049204b402981ed08621d54390854f04820dc41f087a30c5a039c7a8424180b2054c20781230242014c0f689710cee04bc096818f08621d54390854f092610740f182610482113c376868d070d063e0a9840f022207441bb847080b31074207812308ea016208dc18f2309016623c8059081e014c0908821023602341b8921500e60084194813308fe061c3aa81ed0f2213642a7447f9d0e) (ReplayFast.packedGroup 6 0x86486e841d0d2a078c01e84012712388c7cd91b90316457c4b98237020200c209bc425167a10bc27b846f23a904560fd86c50a2d0176025806e800340540da814d200a0174223843d2046402408a800108d63a6c7f585a9021e3bd202ec05d087604dc81141158d2a3faa02ec14d1fd6113470c900900ba40141598115050240a49f8902a829b110c22090231c320a24781822b1fad04de70c82311fd503f64ce81ab13c9037e4e081bb154d0276359820e812b02741a940838766020c04a8a9e8107004c0de841c80270ac40418a27166604dc594856101fa2cb40ff83351532004c572941b014221a40fd876d027e16fa009c083056203f4596814d03ae2cd406f83d516320f5c57c83811666289c11f8991002607eca818b09053a14e491140fd8562020c59981d7166a037c1bc80fd144d0536158808306d6289a09bc2b10106075c59a80df06f22ccc513835f165a03f659580958dbe025418981791b3d037e15880831666037c59681ff066a2a642b281d7166a289c07e885f10ca482c40281fb0d8a146c09f84d50a520dfa07ec2b10106037c59681ff066a2a6459990af1655037e0eb82b101062cd49dc887110062ccc51380df153208e459540df83ae0ac40418b35277221c49068b330492037a041c0b101061444519408381060ac41d981fb104a03f417c81ff04960da44558d9e825f04e4178408383ae020c0588aa68107075c0de8a34804701840a6843b026e03cc030809f029a1e241ef8155025e1a9c01180b102ee09d493480e70106060a0bbc061086e03cc011806f06d601bc0b0842901a6011c39e817682ab03a4a44414d826e0784961819100c203cc09b849f0f6e027c96187f5025e07443538023069e03ac07487f500de05342dd8bc303720ae40b082c902aa256a0dcd1250882058209bc0f300c21a940b186730f0a0fca097c061067a10ec0da412586ee53a4079411d83a2097207ec14b145903360de952108162a9205ec031018e3fa205bc37701790236452808d019a02dc1b28c6a81db3fcc7f786951fc103962ab89550596441206ecb3303f62a6419d814a81b71c141d88b32816f02dc28640cd844a0834160824121a9032e4968a30816f084c85b40a987ce0f8a046c3af0a1a084c11290b680fb0b3416089aa80d71d542d04065865205ba025c1e10096019408e84350321019602581e1023a019421e819080cb01ac01183cb08a6000c318808b009610ac03280a9083a02dc9df836f044215b4123834b02ea05f46fb4065809601ac229842d00460f2ca4a80030c62022c08e828908ae078405b93bf00ca088403e81d10c96041c1ba8377056e1d8435c82dd07be0a8c5be406b823a012c0f0843b0321012e154804b00064fc4066404b829e110c144804b0146048c15486a3088201ac0118457007205c44de806512be097c1328edf05c901964e593bf0ada1a5444e404b85120aa40a78441088601ac011845708c6012c077835f063202dc1b7825f044201944e5821f277e4f1c4b6856d0bea0e7a025c14f0886008c05b82a7029e032c154828900d608840a7811d2726012c20a8333278e23fc15380fd011a110c011845701b6257c12f826313420bc417283eb069d036e10f93bf0776138c48f824680d70a9c0d181a5011618c4001811d2726012c010806b00e6077c1548289068a3d7406d81cd016a0d6c972833281b704740d0808b0c624e4c22b81a3034a000c025802103e60d3a066c2a7023a49cc087844c8197008c08e93930006043c220803880fb26f44748a3080ef068c00586590745008e08e81e1032201dc21a80770c1a036c3c483230f0a0f7c0f0811d000618c4045819100460bfc0cd807d03a2160c1f6895301b901f608e81e1033601dc03e80db0c1a000c3c2932d19aa032c0838754819704740f0807700fa036c9398191000618c4045802305fe08841bb82f7098a19641a74023800619342ec86470b4618c4045811d24e601dc06d80e50f0a01f49968cd50f120334076801f002210f40118221025e049406580350eaa17a2092c27b05e60dda076c0030c62022c08e927300ee0394066807d08ae196478b8023098e0882011c549111e008c118892a81b7036c03b80e58876053a06dc0cd00c201dc21e814e819b01dc06d83ca80c30184779802f044e08a4725406180c2387c017823120c501de1538163055101860308e5d044a390a030c22329cd00a616d88d2801b00340728013078601d41f58dbf017200a428e933f039a07440378061130e1b449c285ab2512224c7e6867f024a0a1401880c7037d018603a83eb001a039400980b90052147499f81cd03a201bc03b815320623f34a2b80cd01da0e4c1c784970dea0bbc108806103723932076c19d28ae04e4072801300de07840c3854f0926078c37a80ed018e079443f82ea81db1bd40d3821100c23f9a066c3eb04ce02dc1ae4077878604dc20481d50a8e4c94021400d8786147403a81d100de0234066801727ca4a6c0258047009241e45e684030f521014006840d16c60e842ec80ec80eb0fdc03a838d072a0fd203ac129025a1474046807507820f0c6068e4901a6004403b833102d901de368809300dd01d6094812d0a3a023403a80d3054201dc1fa40ed83aa024e16d83e903dd01de1ec93070a6201ba03ac075025204b428e933b27ca)))) (q (q (ReplayFast.packedGroup 6 0x4b7a056c019006e01340568e6b010a0f4a056c199006d023e7f7819920150216043808525ce07fc19a80d480f73c7c751844a80f300ec222803700f2146c456820d222101e603c803b006e146c03485f9084e1f8c92c844500f628f48ca407b80d217e421387e324b211149bb85bd041a03dc88840798a2a00da02fc2f90f1d016e00c8012806f030c00cc41d0076013401b805b1c1a01e402f8e5903c600640ba8dfd00f6040200cc03b009a00dc02d8e0d00f2017c72c8c2703c601640f68187024605d46fe804700f6010c0a9801908f60e142e882490c4e1a9c329407b82ea37f47e683010296138c739832d021501e61a481e90839017e20e8e591c1a04840ba8dfd06e60c041a887b70215016e01b805b00f2002c20e8447010a078c03d839b00fe10740eb81cd06ea017a03fc6f5011e45ac8949013239605d4112807f1f4d01ee223804306e601ea047c39b08b6072443f813f03ca3cf47f1900d1fde089403fc301000901e61b5841c80b710741b58037083a00ec03c808f00b6111c04281e30a1201fc1cd8115029603240fd80ad1fc64034808822507f20012056c17509c60964052d4491531023e7f781751f0901fe223807e80f3016c223807900ff010c1bb807ba9de07f203cc41d088e02141cd807903fa0454183916880f302141cd841d088e4da41808005022a4724112912680bf155c8b1405b80163f340e88035008653bc22388a5186e012c3d44037806e013402d800503fa111c149405b806e078c026805900b6017c0428087088610749c48c63026226141fd822f0432432c0b783370036067c8b28fcd0d22029c1d3815e80bf1ecc72c405b83c6111c5df873d128100de0f1804d00b200dc2238cd300ca042c0918051821a53aa01bc03703c605bc19588a4806f107477e803703c6013402c806500a2048c08f823b0016021404381ed030e1c7c00d84110086124c14286a9126e2552028c1e300ca3bf4134814500a101660d281a30f2a3092028c3990086012446082e5011e012c069404d80fe013402f80510246016c03c8059089901e603f812100e6048c669807900920c54a7580a511820fac41f407980fe042a02dc05b009a03047f181891e7a01e42cc94b480f303047f182312019014602d80c100a2065c8054051809a01fc228844b00fe0b442ea810b00a2012c20d405f80be0134060807b015a03d403c837506ee01fc19490e50216085c692810d9182344207ac07f01ea01e2080c11102a503d6141812106de01d2056c0c1009a017c669800080f701fc09140799fc6085c7ed405fa25608c48e64059814601640f180ad0bc601ea026c0f500be01bc03c8101009a45b2080c0f500fe040203cc0f500fe01e4080c41d08a101e607a841d020201fc2258bbf045a089c03c8d25128600ba080c0c11fc608b47f740f5832a03047f7807f0242048c3c580f4818305f402dc41d036a017c037807f08a2013635282a8807700ec733911b0242048c026841d00de030402d404d82fa0624803878b1f2d00ee88d803b088e469c026915b0432089486c80050f4e0fe48d686fd2355013601d841d03c6062c0bf8f9718c6401a01dc03b234e469402687032359013601d91a7234a021402691ab02024cb41fc88a482031c3c8ad404d8076469c38491a4807746940058445231e04340a68f970076436409b8101000a1f6c2eb89390606497417091ab028e401c37f91ad26ee0cbc0e8837480774694222918f029a3e5c265803b021a021c042800b2236360494788a90c0224fc01a88a3000a46a4128804c829b04348d280850b32001409b87a7251e22a48d6803526d21bfc8d54137a236083486c410da2b604348ad91a50e1a46aa086d1a526e21c1c8d64101a236083410a800522b624e42cc83031f2e4ec48d540d98a2a233206bc121114e08f2064c5171465029e16d839b0229025e0f1810d01b1018e8908eb908d64452029c4fb26d5013605382e106ed002e0da844703c60134005912b239a014c7948261083a4e247d4818b22da055410c90e480a7013406b811f007a110c00591971f52035c22391cd225604040f1841d031645b402987d518ce47641fc82250065014e03185eb0eb9002e21e8053010a002c02681010886078c22380870636107408f938904020984064823b012e46747738fb708d6062c0d48ac922fe133c0aa91f507f20bd204bc11f04c204c407785eb026e053488c8f950d2a062c8ac8155012e435a0aac13312e605ba0a6c0ef08c104de08f82611d7e3a540c58ec9044a3aa4032801a809b0404221844701de0004033815502320c6c20e8201029a03240268ebf050205d40bf8eef02ee04dc764404d82c60c6c10080c902f244640ba817f02ee4564026822520ed05e62f5806701de11ac4b6416386360804064806701de44fc140817502fe47c47db917f026f058c02682f4819303bc35780c9167a05e42358137233905e676984691dd905de7ca8fb7091e3a520a6c41d225647340a681751f5208940028301008601362ee804c82ab10f41f9414d82fe45b2080c43d0886078c2238085235e364c88e8d95232246c424786951dae107410c90dd029a00040ba817f1f36457c3d391b902aa1ab4080921d20de0c9c14a81ad06b905560638b4f28ee1b7c5ae414d887a111c8d8911d088646448d7848f1dae) (ReplayFast.packedGroup 6 0x1bdc3a0401f8096006c0058121024601d40da800b00de0d5c1ba8243089d006e00c800700a2012c03781cd0036048c00f813d0052017c019835706ea25543c082a1008e0bec30e87b5083610ac376869d000a1a142274033803e078400c800707c24a5c2eb801b0242039c63f8051009604f4014805f16fa4dc40e6806f09e600be05388d280530064003801b0242039c63f801f02460734028804b03c213cc0b7873d25ce05b405f83e102624a5c2e985d70ee60ddc079401f8032001c00d81cd00a2012c03784f3003e0d24053814b0a2e090c49d81fb0aae143c1c8401f8242039c63f80388037006400381cd00a2012c037801b005e00a41f08375003d00a60178019000e00a40738c7f01c21e5408c801b039a0144025806f00660dd41bb841903b61cec32a83a480670064028804b00de13cc0ec801e805f0064003802901ce31fc08c801b039a012c0378447087e111409e83ab069a1df49c7873f0bae106412a819902c100a600d8019000e0734028804b00de035c33e873f0e763aac20c8343003e111c188401f86ae2554076835702960394148401b8032001c0e68051009601bc279816f25ce05b41f082d9003e068c00d811f01ae059c33e873b1d560cfc1a4837711820b843b980330d82311411a814b0a2e090c2ab80d901de14241c8808c80370064279816d0346001c0b783e1039a0144390804b00de07844bc801b030e111c208845d09261ce419c83a50bba4db40d7401b8032001c0b783e103c225e4279816d03460b649738087039a0144025806f005210fc24b833900a60e9400d855280530064003816f07c207844bc811901ce13cc0b681a305b20734390804b00de0d3439d833f06ee076c32a862b117e0b947e38029088a095428a814a8053006400381cd02de0f840f0897909e64b9c025806f014e016a00cc1e3066210a4173838f07120be413b80190f1e0dec073808702d24b1a003c4f3000e002c0da812906360484073804b024601d4006806b25c610ec0e5400d8f0a487496140078eaa012c03784f300a2001c0b792e702da04c47e683d9006a068c368800d0caa1ea47e881cf078609ac6df8207269e009406b85db0052046445282db192a0ba4241892d005e04ec03140298da200a2006c1e1000e05bc7e686d109e605b40d183d902621cf4028804b0086064429c800d024600dc05780bf24f20fb41d48263005100360b78fcd008609dc368803509e64b9c39e8051009601bc00682db009a016c032c7851d56072a02dcc95031a1892026c0431e0607d422492e50f0a0a140658c94801b10fc97181ca800f0144025800d009a016c0a9804305f201941b993a30f2a0244341800680cb1b440a9806f06420b6c0c98f8c80b70144025806f1f9a1bd4034805b018e00c405e8fd5041a2d1c5ae8b4f16460dac10e405b8dea012c039806500b6116c0338099014209d41674073809601bc23280730dea01da034c6f500a2012c0378f0300b201a4232807300ef00240ba863703ca2d42039c36110fd01a60258f030dea01bc032805b08b6026403381a900d20ffc1b583011b8501a6236846b2001019e0ee891880cb00247f486932025016637a8b3d018e00c413c8008809b003402581e10c620e7432a89870f523f4409e808b0516024461b86f1039e1e5406b8119009a3f3416a805904d617741f5864f1ea610f41634059849a0144025806f0c2a0d2402c80c7006202f418e8fde80b30b84025806f09e601fc05480e3048211ac30b805b1dc901361e1849d076e53bc1b98885068d0036028804b0242048c02680590146100c138800c80b3048c04c804b00de017c7e686f500b6016202fc04b02a6010c204405b80de116c43f818f039221fc2af813f075a0c949dd85be80b3048417580091196125c3498004809b4cfc028804b00de13cc02685ab0da2055c7e680c7053e00c493781951ff60c0c0d34051809613cc0f0812d04920cd43bf865500850136025806f009a3f340638b4716ba2a8c5a783cd16b5003609080e10246012c03784f3050a19544c3826d04de092405c804d12fe0034185404d82a6024a01ec0a703f6052c28b83e9048900ee39184c5044100de01b801980be114422585d500320314105401980320a7401bc73d1791006609084510896175430484a909f201cc03b8220800b00dc01e818100320014224803d006e447c8dd817f02ea45840288f9c800b006417c803d02b614fc01d8067006e013402c8e6b223e11140bf8175232645847ce8599000a016c0b287a7041a437a02dc005015610843f192590f3e31ac231815305c2079c12682a10999016601e8181006d00f600c82f9006e0134042803d1c1a14fc805805b031a3cf402c8599000a01e47ed87a702ca0c7a02cc085007a00dc00c900b031a3cf47f18449201a01464d08662807b0064168803d223e437c768803d00320134735808700b6023c9c4812b1f3a00ec16890df00d217e421187e324b2447c02c844500ca014408c94a123260fe403d8939111a46fc36d841280a3447c08f8051294100f601b818d0079023e17c81b5053a1e3c1828375039a47941da403d809a00f409081230f1637f201ec08f025600f49878794811f016c00c82d11eea3d941068219000a3e7c2eb83f926ee3e9437f8fa6810b006401b804d011e02b472c9161010a)) (q (ReplayFast.packedGroup 6 0x12c0378369137a1a6c4da402d800a07c400289df0da2054c7da402b800a26fa014c28700dd00961b682aa80470efc19d40218006094a00fc1e30309006e0f18bbc8033078c9814013800a26cc1e889c0801b0514786824e80030014000815d051a06ec54b400b800a0252004c009016a05d40f28005015626e40dd8416801300140b780b50dea3fa4809800b13720024231800d1c2e12c43fc92590026400c63583cb1fa9004e28a90190882070c810400d800a1bd40b78fe9001600240f09013001a0a9c21f90210d2a10f408e89bc801b001437a816f1fd2002c00489b9016a043c10184430a2a4062004c00502de1bd47f489b5202600248108695000626f2005c1172025002637a816f2026002c0028003137a04f400486931fd1002e001816f016a002c2558445027a0162005c0030dea05bc05a800b001a00c4255804b00cd00360898e16801702047064007800a4d72001c007001a0e0c002800d000600b400381e1299a03ac07484570ce64d840058011090e10ec2158021269600ec083400d800e19cc00680130fe649a2009c005000e003415d80e901d60d3c003812d05a5003600280070ce600341b8834f000a001c00c80eb01d2003400d8013036208ec3c18fbb00c1004e002801b025a0684003801901d219cc006837100de002c08791252a3234042268013000a199c18481592565006e0968007003203ac0748673001a0dc42dd83768033001c339800b093e10f40028007001619cc0f084a108be00341b8806f0032340406880cf05e2004e0098962803300140038673270600341b88011049e181c1c582a4802300141a7400d800a002c0038673001a4e0c24f85ff003e51541ef82a50c0e0d3a006c00b000e19cc07480eb001a006400d802b000a05ec223806f030e05c400885bb01a1006e0028019001a001c07580e90016111c33983770056061c2dd83628033003400c802906ed0066002806f136a0064353800b06d6111c22082571a22008a00cc00b000e19cc015401383c61cf2006c1d1000e19cc355800b0036004a001c0070ce6078417e864b000610dc9b0400b829e06d40e8800a800f012c00c80070cde00940e883c3005e00cc2fd843b001a2514002829707de012402b400d800a00cc0068019004a0a5c0e880070cde17ec13a83ef0206096a019c005003200940e886af0c92001c3378297001a00d422680a3083607140788032806b001c24b802503a219bc14b800d020600ce002825a805f0ac4012c00500de00341a7848b06ee3adc0084007800a003401282e704120d3411e812d2a9e4e940a88006804b00140198025106a00bc006834f09160ddc01c4033800a00bc21d849f2a9e027c0068029024900be0e88371056200ae21d833c805300140fb4025800a19ac2cf800d272e534caa7841a803719ac30c8370803300640a0801a803f07441b880130d55006e0068019000a0a5c068806f02e20ab200cc005001a0adc025806f00320344245837700210066002806f03ee00141bb86d108e5004e0f08c9b0ba2009421d8f528023001436886d92216390c04089de801b001437d8011001a10f41a0845f03c24bec9948013000a53f401f848b12d60b7a009c0050df60044006843d03c24beca6e8355000a0c5a008c0050df6003421e81e1265207440cd400d856200140068439085a3c5c101800a801b001437d821a801700140588316800f207c2044005800a0034003833105ce1a941024005800a04b4003804b00de006400581870025002e002812d009601bc0058121024601d4008401983ae0f9400c400583c2001c0eb804b00de13cc14e819b0322074400286a700860e6c0088019837a07e4015851680232ccc06e83bf153100160f081910036001c0cd81d1053a0034025806f09e6001400880870e7a0b8c09180190cee1aa406d927f0079006e0f080e108be357c0904005800e07840cd81d10322012c03784f3003600a421e8005003e035c351804307360dac053829d000e07840cd81d1009601bc0a581fb097a24ec28b868101de12dc3fe879b032214240eb802f08d2241c0d980a4803f001c00d802909260464354801f000e07840cd84f303a2012c053806e803f18c4003868101de07840c8843d000a12dc3fe879b0336074414e804b003e0924017c1d700de03bc0a5851703f652944328805075a074c015c083154d007e00381e1032210f43fa819b03a20a74340804b00de13cc04b839b003d00a600681210922113200dc4f30042001c0f0819b03a2064402594130036072c354843d0856048c01480d30efe081c05b40298346052432486430175006e0f08007282613cc010819b03a2064414e800d009601bc3518043073625fc00c80650036007e06d814b0a2e07ec19d80cd1531006e35181a303a207840ce83c70a9e40c409984c5278e35bc16181eb0532106200cc46702410036003804b03c213cc0628f03258a106c2ea802b0bb61aa400681910886010c090812307360384249802101a606749af91a0801b001c062804b083622ec0c385d50bb64d2c781806f09e600340fd851b1199001e025801b001606d400384411e0617a2003c1e100960064003801b0016048c090801f0c3e125c13f807502e601bc279844d0ba6175c63f802e803f006c005812302420064003804b003e1ea47e880a30806) (q (ReplayFast.packedGroup 5 0x4ab40f18023006201c40db814f0392146c008801904f6106c02980030ca1008e01e80110092010c020815100a2015415f8b9f0212002200cc01900464dc435995390409008e0088019013a0f6435986d10782008c5cf836d253a07341f8402380220064368809d00da318c01d80fa803300640038011051e006400485ad0da1006601181e3192208cc00c402380220f647e286d080130ee40044011804600440e48b33165200ac02f86c5294a219c3b580588023004401481c900462ccc5848027006900a60148023240a016a014c0110792093c04c82f1027207240118b3300520df4122803586be02aa014c1c9004600d45998ae50d8a00da002c00501bd002e002807c8007000c014800a80c302cc005405f8006050a00ec0050006007202dc0050381016634f800a80af03e40054055800a1e62029c0030f51014600286e2809b001460b404b800a05aa024c00512d5011e00288fe808700143f3403f820a002a01ec00529b900ee0029450807300149d24037a982002a01ac00325d6002a019c00325a2002a018c005011100be0018654805b0204005402b80062cc2012c1bb0015008e0e3800a802f000c5514013859a002a007c0ff0017000c002800b0026012c4de802b061e003c4cb812d005d003e00180050026012c037800b136a26f41c3802b0c6e0c3c00789a30d8a1c9c432876311f603f47e686d103e2005c18981e31371003e0018005009626d44de802b0c6e004c1c3806f001604b400789df0e4e21943b1820903c626e427389ae802f00144ef81348027001400989b2801700140058023140a012c00b800f035626a200bc0050006002c502804b136a26f431b89fd0d8a5294432876300de146c48d89e0801700144df800303c2008c0e6800b04fe012c15f8f250e42005ca0284d10bba000c002804b136a26f431b8617011600940164017800600144de804b136a18dc01181cd001601bc14786ef1372145415f91e323aa00c48d1846b1dda005c44c8f171f7a3a1c02a811a8063012c2218f0308823a1c856822b23dd002e002800300460a3c36b82bf039a012c03789bd006226ac4e3865501a20ad400589d501360abc75d400b800a012c06889b528363bb4432800b01421d8c1ac8d3b134500c613e8023800a004c4f68005002626240028013166600c44cf800500260b144dc802313cd00c60018005009626d40098b330ac226f431b812d00de279c380872710ca201414e89b917fa48ac09789d8805f1424104401387ca00c4019802b002600ba019c003000a1152018c003000a26f4165804b00de0da401583b3005e0f3c00281c909be367a017c0050006) (ReplayFast.packedGroup 4 0x17400281e3001600040018011001205bc0e68530800b0044000800318ca056c003827d00160044000827b004a001454b8aa50c1e0722003c011000209ec005800318ca053c0258006801700447e681c900160094008800104f6000c00b802d002637e2005c011000209ec1de4001802200040e6800b1f9a0024001800e8017002c00883c300061b4416d8153001a005401c80568017004400186d105b6054c03083c52a5a38ac728800b0041003e0f18366800f00bc001801d007d000600081530002000c008806124c639541ed800f009a37ca000c111000e0064023801106da30847958000803300440038c2125ce54940938001008d001e00180070ee20b22003c003000e013c1644007a062006a001c03d002200640118003051e001c1868009255a078c648400780220064011827b00660b6c00f844703c6001c30b901f02ea3ed2001c0110032008c13d80330006001c0148447004e0b6c30b80132275009e0118003000e0064023801104f6009a014c019008e004413d801f004f0c3400481cd0001007e008827b0392146c00c801e80070044011827b0392146c00c81e30006007e16d83bd1f5d000e0f1801105da00f4008802300320c3495683c1000601142d782d7003e1bca001cc7b007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35652 : (runProg 6 (evenMask 217) (s35652,get4 s35652 0) p35652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h76 h79 h80 h84 h88 h100 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z7357,(R u1 Z3 1)⟩,⟨Z980,(R Z4896 u126 126),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5954,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6759,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z3984 u15 15) u79 79),Z7537,(R u20 Z158 20)⟩,⟨Z1158,(R Z5043 u76 76),Z1158,Z1158⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨Z2840,Z6874,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4230 u15 15) u79 79),(R (R Z7635 u88 88) u104 104),(R u16 Z362 16)⟩,⟨Z1347,(R (R Z5230 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2238,Z6422,Z2238,Z2238⟩,⟨(R u60 Z3056 60),Z7088,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4733 u76 76),Z7724,(R u16 Z572 16)⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6570 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3382,(R Z7236 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7386,(R u65 Z29 65)⟩,⟨(R u20 Z1000 20),(R (R (R Z4923 u15 15) u76 76) u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5994,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2682 49),Z6797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z4046,Z7553,Z267⟩,⟨(R Z1196 u88 88),(R (R Z5068 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6208,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2867,Z6948,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4318,(R (R Z7661 u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R (R Z5253 u15 15) u79 79),Z1385,Z1385⟩,⟨(R u100 Z2273 100),(R Z6458 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7122,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4759,Z7761,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5555,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R Z6618 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R Z7267 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7499,(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R Z4960 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1858 100),(R Z6026 u64 64),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2763,(R Z6817 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z289,(R Z4118 u76 76),(R Z7573 u88 88),Z289⟩,⟨(R u20 Z1214 20),(R Z5141 u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2121 109),Z6286,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z6982,Z2946,Z2946⟩⟩,⟨⟨Z475,(R Z4414 u126 126),(R Z7678 u88 88),Z475⟩,⟨Z1409,(R (R Z5284 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,Z7182,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4783 u15 15) u79 79),(R Z7801 u104 104),(R u16 Z791 16)⟩,⟨(R u93 Z1527 93),(R Z5633 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7307,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,Z7515,(R u1 Z100 1)⟩,⟨Z1121,(R Z5001 u76 76),Z1121,Z1121⟩,⟨(R u109 Z1917 109),(R Z6070 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,Z6835,Z2802,Z2802⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4195 u15 15) u79 79),(R Z7606 u104 104),(R u103 Z330 103)⟩,⟨Z1307,(R (R Z5209 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2199,Z6388,Z2199,Z2199⟩,⟨(R u60 Z3006 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z534 u15 15),Z4538,(R Z7705 u104 104),(R Z534 u15 15)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5420,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2337 45),Z6536,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3322,Z7216,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4837,Z7825,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5742,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6720,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,(R Z7332 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R Z7369 u64 64),(R u1 Z12 1)⟩,⟨(R Z986 u84 84),(R Z4906 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5974,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z6768,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4000,(R Z7541 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1170,(R (R Z5049 u76 76) u126 126),Z1170,Z1170⟩,⟨(R Z1973 u104 104),Z6148,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2846,(R Z6880 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z366,(R (R Z4235 u15 15) u79 79),(R Z7639 u88 88),Z366⟩,⟨Z1354,(R (R Z5236 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R u60 Z3066 60),Z7092,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4740 u76 76),(R Z7729 u64 64),(R u16 Z576 16)⟩,⟨(R u29 Z1483 29),Z5498,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2456 u64 64),Z6580,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3413,Z7242,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7391 u64 64),(R u65 Z34 65)⟩,⟨(R u20 Z1004 20),(R (R (R Z4928 u15 15) u76 76) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6001,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2714 113),Z6801,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z273,(R (R (R Z4056 u15 15) u76 76) u79 79),Z7558,Z273⟩,⟨(R u20 Z1202 20),Z5093,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2045,Z6218,Z2045,Z2045⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6958 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z420 1),Z4336,(R (R Z7665 u88 88) u104 104),(R u1 Z420 1)⟩,⟨Z1392,(R (R Z5259 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u45 Z2302 45),(R Z6466 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3180 u64 64),(R (R Z7151 u64 64) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4767,(R Z7771 u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1499 93),Z5577,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3512,(R (R Z7271 u64 64) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7503 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R Z4965 u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6034,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2773,(R Z6822 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z293,(R (R Z4124 u15 15) u79 79),(R (R Z7577 u64 64) u88 88),Z293⟩,⟨(R u20 Z1218 20),(R Z5158 u106 106),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2150,(R Z6356 u88 88),Z2150,Z2150⟩,⟨(R u60 Z2962 60),(R Z6991 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z485,Z4450,(R Z7682 u88 88),Z485⟩,⟨Z1413,(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z6501 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R Z7187 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z795 16),(R Z4806 u106 106),(R Z7805 u104 104),(R u16 Z795 16)⟩,⟨(R u93 Z1532 93),(R Z5648 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),Z6668,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,(R Z7312 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,Z7520,(R u1 Z104 1)⟩,⟨Z1138,(R Z5007 u76 76),Z1138,Z1138⟩,⟨Z1936,Z6080,Z1936,Z1936⟩,⟨Z2817,Z6850,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4202 u15 15) u79 79),Z7613,(R u103 Z342 103)⟩,⟨Z1323,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1323,Z1323⟩,⟨Z2212,(R Z6398 u64 64),Z2212,Z2212⟩,⟨Z3038,Z7028,Z3038,Z3038⟩⟩,⟨⟨Z558,Z4598,(R Z7709 u104 104),Z558⟩,⟨(R u60 Z1432 60),Z5438,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2359 109),Z6544,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z7221,Z3333,Z3333⟩⟩,⟨⟨Z926,Z4854,Z7833,Z926⟩,⟨(R Z1628 u64 64),(R Z5798 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2577 49),(R Z6736 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3649,(R Z7341 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7374 u104 104),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),(R Z4910 u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1736 u36 36),(R Z5982 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2628,Z6774,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),(R Z4022 u106 106),(R (R Z7545 u64 64) u104 104),(R u65 Z227 65)⟩,⟨Z1174,(R (R Z5058 u15 15) u79 79),Z1174,Z1174⟩,⟨(R u103 Z2016 103),Z6178,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2853,(R Z6905 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4245 u15 15) u79 79) u126 126),(R (R Z7644 u88 88) u104 104),(R u16 Z370 16)⟩,⟨Z1358,(R (R Z5242 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u60 Z2248 60),Z6438,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7101,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z580,(R Z4747 u76 76),(R Z7740 u64 64),Z580⟩,⟨(R u93 Z1487 93),(R Z5508 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6596,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3434,Z7251,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,Z7491,(R u1 Z39 1)⟩,⟨(R u20 Z1008 20),(R (R (R Z4933 u15 15) u76 76) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z1808 103),Z6008,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R Z6806 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z281,(R Z4074 u76 76),(R Z7565 u64 64),Z281⟩,⟨(R u20 Z1206 20),Z5116,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6238,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u49 Z2895 49),(R Z6971 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4351,(R Z7670 u88 88),(R u65 Z446 65)⟩,⟨Z1400,(R (R Z5264 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u45 Z2312 45),(R Z6474 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z7164,Z3211,Z3211⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4772 u15 15) u79 79),(R Z7786 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5601 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),Z6633,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R Z7277 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7507 u88 88),(R u65 Z71 65)⟩,⟨Z1108,(R Z4978 u76 76),Z1108,Z1108⟩,⟨(R (R u100 Z1869 100) u104 104),Z6052,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R Z2782 u126 126),(R Z6826 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z297,Z4156,Z7583,Z297⟩,⟨(R u29 Z1255 29),(R Z5173 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z6368,Z2157,Z2157⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6999,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4470,(R (R Z7687 u64 64) u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1418 20),(R (R (R Z5301 u15 15) u79 79) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2329,Z6510,Z2329,Z2329⟩,⟨Z3310,Z7206,Z3310,Z3310⟩⟩,⟨⟨(R u16 (R Z799 u15 15) 16),Z4815,(R Z7809 u104 104),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u29 Z1557 29),(R Z5692 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),Z6680,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,Z7316,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,Z7524,(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),(R Z5025 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1945,Z6094,Z1945,Z1945⟩,⟨Z2822,(R Z6859 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z354,(R (R Z4211 u15 15) u79 79),Z7620,Z354⟩,⟨Z1333,(R (R (R Z5220 u15 15) u79 79) u126 126),Z1333,Z1333⟩,⟨Z2222,Z6406,Z2222,Z2222⟩,⟨(R Z3046 u124 124),Z7039,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4655 u106 106),Z7714,(R Z562 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5453,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2383 45),Z6552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,(R Z7228 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z931 u84 84),Z4870,(R Z7839 u64 64),(R Z931 u84 84)⟩,⟨(R Z1654 u88 88),(R Z5809 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2587 49),Z6746,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3674,Z7346,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,Z7381,(R u65 Z25 65)⟩,⟨(R u20 Z996 20),(R Z4917 u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1754 100),Z5989,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2660 100),(R Z6778 u64 64),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z247,Z4034,Z7549,Z247⟩,⟨Z1191,(R (R Z5062 u15 15) u79 79),Z1191,Z1191⟩,⟨(R u103 Z2023 103),(R Z6188 u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2862 u64 64),Z6925,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z380,(R (R Z4251 u15 15) u79 79),(R (R Z7651 u64 64) u88 88),Z380⟩,⟨Z1381,(R (R Z5247 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2255,(R Z6450 u88 88),Z2255,Z2255⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7112 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),Z4753,Z7749,(R u16 Z584 16)⟩,⟨(R u93 Z1491 93),Z5536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z6606 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3471,Z7262,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,Z7495,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R Z4953 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1848 100),Z6016,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2749,Z6811,Z2749,Z2749⟩⟩,⟨⟨Z285,(R Z4100 u76 76),(R Z7569 u88 88),Z285⟩,⟨Z1210,Z5123,Z1210,Z1210⟩,⟨(R Z2056 u36 36),(R Z6262 u104 104),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2933 113),(R Z6976 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4366,(R Z7674 u88 88),Z459⟩,⟨Z1404,(R (R Z5279 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R Z6484 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z7177,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z722,(R (R Z4778 u15 15) u79 79),(R Z7796 u64 64),Z722⟩,⟨(R u29 Z1507 29),(R Z5618 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6644,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,Z7284,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R (R Z7511 u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1117,(R Z4986 u76 76),Z1117,Z1117⟩,⟨(R u109 Z1905 109),Z6062,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),(R Z6831 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z321 u15 15),Z4174,(R Z7597 u104 104),(R Z321 u15 15)⟩,⟨(R u93 Z1292 93),Z5182,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2162,Z6378,Z2162,Z2162⟩,⟨(R u60 Z3000 60),(R Z7009 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4526 u106 106),(R Z7696 u64 64),(R (R Z511 u76 76) u106 106)⟩,⟨(R u60 Z1423 60),(R (R Z5306 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2333 45),Z6524,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3314 u126 126),Z7210,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4827,(R (R Z7816 u64 64) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5707 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6704,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,Z7323,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R Z7531 u104 104),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R (R Z5037 u76 76) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,Z6116,Z1957,Z1957⟩,⟨(R u103 Z2830 103),Z6867,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4220 u15 15) u79 79),(R Z7629 u64 64),(R u16 Z358 16)⟩,⟨Z1342,(R (R Z5224 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨(R Z3050 u124 124),(R Z7083 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z568,Z4695,Z7718,Z568⟩,⟨(R u29 Z1468 29),Z5460,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6560,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3359,(R Z7232 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z936,(R Z4885 u106 106),Z7846,Z936⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5848 u106 106) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z6752 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3690,Z7350,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7360,(R u1 Z4 1)⟩,⟨(R Z983 u84 84),(R Z4899 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5958,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6761,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3991,(R Z7538 u64 64),(R Z163 u36 36)⟩,⟨Z1161,(R (R Z5045 u76 76) u126 126),Z1161,Z1161⟩,⟨Z1970,Z6130,Z1970,Z1970⟩,⟨Z2841,Z6875,Z2841,Z2841⟩⟩,⟨⟨Z363,(R (R Z4231 u15 15) u79 79),(R Z7636 u88 88),Z363⟩,⟨Z1348,(R (R Z5231 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2239,Z6424,Z2239,Z2239⟩,⟨(R u60 Z3060 60),Z7089,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z573,(R (R (R Z4734 u15 15) u76 76) u79 79),Z7725,Z573⟩,⟨(R u29 Z1474 29),(R Z5479 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z6572 u104 104),Z2435,Z2435⟩,⟨Z3385,Z7238,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R Z7387 u64 64),(R u65 Z30 65)⟩,⟨(R u20 Z1001 20),(R (R (R Z4924 u15 15) u76 76) u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5996,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2705,(R Z6798 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z269,(R Z4050 u76 76),Z7554,Z269⟩,⟨(R Z1197 u88 88),(R (R Z5069 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6210,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2868,(R Z6951 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4322,(R (R Z7662 u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1388,(R (R Z5254 u15 15) u79 79),Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6460 u88 88),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7125,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4761 u106 106),(R Z7762 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5566 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z6620 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R Z7268 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7500 u64 64),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R Z4961 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1859 100),(R Z6028 u64 64),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2764,(R Z6818 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z290,(R (R Z4121 u15 15) u79 79),(R Z7574 u88 88),Z290⟩,⟨Z1215,Z5143,Z1215,Z1215⟩,⟨(R u109 Z2122 109),Z6350,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2949 60),(R Z6984 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z478,(R Z4442 u106 106),(R Z7679 u88 88),Z478⟩,⟨Z1410,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z6494,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,Z7183,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z792 16),Z4801,(R (R Z7802 u64 64) u104 104),(R u16 Z792 16)⟩,⟨(R u93 Z1528 93),Z5643,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3578,(R Z7308 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,Z7516,(R u1 Z101 1)⟩,⟨Z1127,(R Z5003 u76 76),Z1127,Z1127⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R Z2810 u39 39),Z6836,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z332,(R (R Z4196 u15 15) u79 79),(R Z7608 u104 104),Z332⟩,⟨Z1315,(R (R Z5210 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2209,Z6390,Z2209,Z2209⟩,⟨(R u60 Z3007 60),Z7017,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z536,(R Z4546 u126 126),(R Z7706 u104 104),Z536⟩,⟨(R u60 Z1429 60),Z5422,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2338 45),(R Z6538 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3326,Z7217,Z3326,Z3326⟩⟩,⟨⟨Z883,(R Z4842 u106 106),(R Z7826 u64 64),Z883⟩,⟨(R u93 Z1594 93),Z5743,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R Z6723 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,(R (R Z7335 u88 88) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7370 u104 104),(R u1 Z18 1)⟩,⟨Z988,(R Z4907 u76 76),Z988,Z988⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4002,(R Z7542 u104 104),(R u1 Z195 1)⟩,⟨Z1171,(R (R Z5052 u76 76) u126 126),Z1171,Z1171⟩,⟨(R Z1974 u104 104),Z6150,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2847,(R Z6889 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4236 u15 15) u79 79),(R Z7640 u88 88),(R u16 Z367 16)⟩,⟨Z1355,(R (R Z5238 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2243,Z6432,Z2243,Z2243⟩,⟨(R u60 Z3067 60),Z7093,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4742 u76 76),Z7730,(R u16 Z577 16)⟩,⟨(R u93 Z1484 93),Z5499,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,Z6584,Z2467,Z2467⟩,⟨Z3417,Z7243,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7394 u64 64),Z35⟩,⟨(R u20 Z1005 20),(R (R (R (R Z4930 u15 15) u76 76) u79 79) u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6002,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2720 113),Z6803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z275,(R Z4062 u76 76),Z7559,Z275⟩,⟨Z1203,Z5096,Z1203,Z1203⟩,⟨Z2046,Z6222,Z2046,Z2046⟩,⟨(R (R Z2890 u88 88) u104 104),Z6964,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1394,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2303 45),(R Z6468 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3181 u64 64),Z7152,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z696,(R (R Z4769 u15 15) u79 79),(R Z7773 u104 104),Z696⟩,⟨Z1500,Z5580,Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z7272,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7504 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z1091,(R Z4968 u76 76),Z1091,Z1091⟩,⟨(R (R u100 Z1866 100) u104 104),Z6038,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2776,(R Z6823 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z294,Z4130,(R Z7580 u104 104),Z294⟩,⟨(R u20 Z1219 20),Z5161,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨Z2965,(R Z6993 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z491,Z4454,(R Z7683 u88 88),Z491⟩,⟨(R u20 Z1415 20),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2325 109),(R Z6502 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3298,Z7202,Z3298,Z3298⟩⟩,⟨⟨(R u16 Z796 16),Z4807,(R Z7806 u104 104),(R u16 Z796 16)⟩,⟨(R u93 Z1534 93),Z5658,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R Z6670 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,Z7313,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R Z7521 u64 64),(R u65 Z115 65)⟩,⟨Z1139,(R Z5008 u76 76),Z1139,Z1139⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨(R u103 Z2819 103),(R Z6856 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4206 u15 15) u79 79),Z7615,(R u103 Z345 103)⟩,⟨Z1329,(R (R Z5216 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2217,(R Z6400 u64 64),Z2217,Z2217⟩,⟨Z3042,Z7029,Z3042,Z3042⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4603,(R Z7710 u104 104),(R (R Z559 u76 76) u79 79)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5439,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2364 109),Z6546,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,Z7222,Z3335,Z3335⟩⟩,⟨⟨Z927,Z4855,Z7834,Z927⟩,⟨Z1639,(R (R Z5800 u106 106) u126 126),Z1639,Z1639⟩,⟨(R u49 Z2578 49),(R Z6740 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,(R (R Z7342 u64 64) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R Z7375 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z993 20),(R (R Z4914 u76 76) u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1737,(R Z5984 u88 88),Z1737,Z1737⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6775,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4024 u106 106),Z7546,(R u65 Z232 65)⟩,⟨Z1186,(R (R Z5059 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z6182,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2856,(R Z6909 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4247 u15 15) u79 79) u126 126),(R Z7645 u88 88),(R u16 Z371 16)⟩,⟨Z1359,(R (R Z5243 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2249,Z6440,Z2249,Z2249⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4749 u76 76) u126 126),(R Z7741 u104 104),Z581⟩,⟨(R u93 Z1488 93),Z5515,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6598 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3456,Z7254,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,Z7492,(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),(R (R (R (R Z4935 u15 15) u76 76) u79 79) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z1809 103),Z6010,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2736,Z6807,Z2736,Z2736⟩⟩,⟨⟨Z282,(R Z4078 u76 76),(R Z7566 u64 64),Z282⟩,⟨(R u20 Z1207 20),Z5118,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6242,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u113 Z2921 113),(R Z6972 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4356,(R Z7671 u88 88),(R u65 Z447 65)⟩,⟨Z1401,(R (R (R Z5266 u15 15) u79 79) u126 126),Z1401,Z1401⟩,⟨(R u109 Z2313 109),(R Z6476 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),Z7165,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4773 u15 15) u79 79),Z7788,(R Z719 u80 80)⟩,⟨(R u29 Z1504 29),Z5602,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),Z6636,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,Z7278,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z87,Z3860,(R Z7508 u88 88),Z87⟩,⟨Z1111,(R Z4979 u76 76),Z1111,Z1111⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6054 u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2783,(R Z6827 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z298,(R Z4162 u106 106),(R Z7587 u64 64),Z298⟩,⟨(R u93 Z1281 93),(R Z5174 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,(R Z6370 u104 104),Z2158,Z2158⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7000 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4492,(R Z7689 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u60 Z1420 60),(R (R Z5302 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7207 u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z801 u15 15) 16),(R Z4819 u106 106),(R Z7810 u104 104),(R u16 (R Z801 u15 15) 16)⟩,⟨(R u29 Z1564 29),Z5694,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6682,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7317,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,Z7525,(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),(R (R Z5027 u76 76) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,Z6096,Z1948,Z1948⟩,⟨(R u103 Z2823 103),(R Z6861 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4212 u15 15) u79 79),(R Z7622 u64 64),(R u16 Z355 16)⟩,⟨Z1335,(R (R Z5221 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2223,Z6408,Z2223,Z2223⟩,⟨(R Z3047 u124 124),Z7054,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4666 u106 106) u126 126),Z7715,(R (R Z563 u76 76) u79 79)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5455,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2385 45),Z6554,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3351,(R Z7229 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z932 u84 84),Z4872,Z7840,(R Z932 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5838 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2588 49),(R Z6747 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3675,Z7347,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7382 u64 64),(R u65 Z26 65)⟩,⟨(R u20 Z997 20),(R (R Z4919 u76 76) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1763 u106 106),Z5990,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u100 Z2666 100),Z6793,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z261,Z4036,Z7550,Z261⟩,⟨Z1192,(R (R Z5064 u15 15) u79 79),Z1192,Z1192⟩,⟨(R (R u103 Z2024 103) u104 104),Z6190,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2864 u64 64),(R Z6931 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4252 u15 15) u79 79),(R (R Z7652 u88 88) u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,(R (R Z5249 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u60 Z2258 60),(R Z6452 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7115 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z585,Z4755,Z7755,Z585⟩,⟨(R u93 Z1492 93),Z5537,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),(R Z6608 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3472,(R Z7264 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,Z7496,(R u1 Z44 1)⟩,⟨(R u29 Z1051 29),(R Z4955 u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1852 100),Z6020,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2750,Z6812,Z2750,Z2750⟩⟩,⟨⟨Z286,(R Z4102 u76 76),(R (R Z7570 u88 88) u104 104),Z286⟩,⟨Z1211,Z5132,Z1211,Z1211⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z6977 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,Z4374,(R Z7675 u88 88),Z466⟩,⟨Z1406,(R (R Z5280 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R Z6486 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3242,Z7178,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4779 u15 15) u79 79),(R Z7797 u104 104),(R u16 Z788 16)⟩,⟨(R u29 Z1508 29),Z5621,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z6646,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3568,Z7285,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,Z7512,(R u1 Z91 1)⟩,⟨Z1118,(R Z4990 u76 76),Z1118,Z1118⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6832,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u39 39),(R Z4182 u126 126),Z7599,(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),Z5183,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨(R u60 Z3003 60),(R Z7010 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z512,Z4530,(R Z7697 u104 104),Z512⟩,⟨(R u20 Z1424 20),(R (R (R Z5308 u15 15) u79 79) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2334 45),(R Z6530 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7212,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4831 u106 106),Z7820,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5723 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R Z6708 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3637,(R Z7324 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3976 u76 76),Z7532,(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5038 u76 76) u106 106),Z1148,Z1148⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨(R u103 Z2832 103),(R Z6868 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z359,(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z7632 u64 64),Z359⟩,⟨Z1344,(R (R Z5226 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3051,Z7084,Z3051,Z3051⟩⟩,⟨⟨Z569,(R Z4702 u126 126),Z7720,Z569⟩,⟨(R u29 Z1469 29),(R Z5474 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),Z6562,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3372,(R Z7233 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4887 u106 106) u126 126),(R Z7847 u64 64),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5859,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6753,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3691,Z7351,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z7361 u64 64),(R u1 Z5 1)⟩,⟨(R Z984 u84 84),(R Z4903 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6763 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3992,(R Z7539 u104 104),(R u100 Z174 100)⟩,⟨Z1167,(R Z5046 u76 76),Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z6144,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2843,Z6876,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4232 u15 15) u79 79),(R Z7637 u88 88),(R u16 Z364 16)⟩,⟨Z1349,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1349,Z1349⟩,⟨Z2240,Z6426,Z2240,Z2240⟩,⟨(R u60 Z3061 60),Z7090,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z574,(R Z4736 u76 76),(R Z7726 u64 64),Z574⟩,⟨(R u29 Z1475 29),Z5480,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u16 Z2444 16),Z6573,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3386,(R Z7240 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,Z7389,(R u65 Z31 65)⟩,⟨(R u20 Z1002 20),(R (R (R Z4925 u15 15) u76 76) u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1789 u36 36),(R Z5998 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2708 113),Z6799,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,(R (R (R Z4054 u15 15) u76 76) u79 79),Z7555,Z270⟩,⟨(R Z1198 u88 88),(R (R (R Z5071 u15 15) u79 79) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),Z6212,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2871,Z6952,Z2871,Z2871⟩⟩,⟨⟨Z406,Z4326,(R (R Z7663 u88 88) u104 104),Z406⟩,⟨Z1389,(R (R (R Z5256 u15 15) u79 79) u126 126),Z1389,Z1389⟩,⟨(R u45 Z2297 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7126,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4764,(R Z7769 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5568 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R Z6622 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,(R Z7269 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z7501 u88 88),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R Z4962 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1860 100),Z6030,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2770,(R Z6819 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z291,(R (R Z4122 u15 15) u79 79),(R Z7575 u88 88),Z291⟩,⟨Z1216,Z5144,Z1216,Z1216⟩,⟨(R u109 Z2128 109),Z6352,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2958 60),Z6987,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z481,(R Z4444 u106 106),(R Z7680 u88 88),Z481⟩,⟨Z1411,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6496,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7185,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z793 16),Z4802,(R Z7803 u104 104),(R u16 Z793 16)⟩,⟨(R u93 Z1529 93),(R Z5645 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3579,Z7309,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,Z7517,(R u1 Z102 1)⟩,⟨Z1128,(R (R Z5005 u76 76) u106 106),Z1128,Z1128⟩,⟨Z1925,Z6076,Z1925,Z1925⟩,⟨Z2815,(R Z6838 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4198 u15 15) u79 79),(R (R Z7611 u64 64) u104 104),(R u103 Z333 103)⟩,⟨Z1321,(R (R Z5211 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2210,Z6392,Z2210,Z2210⟩,⟨(R u60 Z3009 60),Z7025,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z537 u15 15),Z4550,(R Z7707 u104 104),(R Z537 u15 15)⟩,⟨(R u20 Z1430 20),Z5426,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2339 45),Z6541,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3328,(R Z7219 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u20 Z894 20),(R Z4847 u126 126),Z7830,(R u20 Z894 20)⟩,⟨Z1606,(R Z5748 u126 126),Z1606,Z1606⟩,⟨Z2575,Z6726,Z2575,Z2575⟩,⟨Z3645,(R Z7336 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7371 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z990 20),(R Z4908 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1733 u36 36),Z5978,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2617 113),(R Z6771 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4006,(R Z7543 u104 104),(R u65 Z221 65)⟩,⟨Z1172,(R Z5053 u76 76),Z1172,Z1172⟩,⟨Z1975,(R Z6168 u64 64),Z1975,Z1975⟩,⟨Z2850,(R Z6893 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4239 u15 15) u79 79),(R Z7641 u88 88),(R u16 Z368 16)⟩,⟨Z1356,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1356,Z1356⟩,⟨(R u60 Z2245 60),Z6434,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3068 60),(R Z7094 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4744 u76 76) u106 106),(R Z7731 u64 64),(R u16 Z578 16)⟩,⟨(R u93 Z1485 93),(R Z5501 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,Z6588,Z2473,Z2473⟩,⟨Z3422,Z7245,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z7489 u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z1006 20),(R (R (R Z4931 u15 15) u76 76) u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6004,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2726 113),Z6804,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z276,(R Z4066 u76 76),(R Z7560 u64 64),Z276⟩,⟨Z1204,Z5098,Z1204,Z1204⟩,⟨Z2050,Z6224,Z2050,Z2050⟩,⟨(R (R Z2891 u88 88) u104 104),Z6965,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4346,(R Z7667 u88 88),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5262 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u45 Z2305 45),(R Z6470 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3182 u64 64),Z7155,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z714,(R (R Z4770 u15 15) u79 79),(R Z7774 u104 104),Z714⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z6630,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7273,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7505 u88 88),(R u65 Z69 65)⟩,⟨Z1095,(R Z4970 u76 76),Z1095,Z1095⟩,⟨(R (R u100 Z1867 100) u104 104),Z6046,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2779,(R Z6824 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z295,Z4138,Z7581,Z295⟩,⟨(R u20 Z1220 20),(R Z5163 u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2152,Z6362,Z2152,Z2152⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6994,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z502,(R Z4462 u126 126),(R (R Z7684 u64 64) u88 88),Z502⟩,⟨Z1416,(R (R Z5298 u15 15) u79 79),Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R Z6504 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3299,(R Z7203 u88 88),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z797 16),Z4809,(R (R Z7807 u64 64) u104 104),(R u16 Z797 16)⟩,⟨Z1553,Z5674,Z1553,Z1553⟩,⟨(R u49 Z2530 49),(R Z6672 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,Z7314,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,Z7522,(R u65 Z116 65)⟩,⟨Z1140,(R (R Z5010 u76 76) u126 126),Z1140,Z1140⟩,⟨Z1940,Z6086,Z1940,Z1940⟩,⟨Z2820,(R Z6857 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4208 u15 15) u79 79),(R Z7617 u64 64),(R Z347 u79 79)⟩,⟨Z1330,(R (R Z5217 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2219,(R Z6402 u88 88),Z2219,Z2219⟩,⟨Z3043,(R Z7030 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4608,(R (R Z7711 u64 64) u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨Z1440,(R Z5441 u126 126),Z1440,Z1440⟩,⟨(R (R Z2381 u106 106) u126 126),Z6548,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3337,Z7224,Z3337,Z3337⟩⟩,⟨⟨Z929,Z4858,Z7835,Z929⟩,⟨Z1645,Z5806,Z1645,Z1645⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,Z7343,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R (R Z7376 u64 64) u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z994 20),(R Z4915 u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1750 100),Z5986,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u60 (R u20 Z2643 20) 60),Z6776,(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,Z7547,(R u65 Z233 65)⟩,⟨Z1187,(R (R Z5060 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u103 Z2021 103),Z6184,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2859,(R Z6916 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z372,(R (R (R Z4248 u15 15) u79 79) u126 126),(R Z7646 u88 88),Z372⟩,⟨Z1360,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1360,Z1360⟩,⟨(R u60 Z2252 60),Z6444,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7107 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4750 u76 76),(R Z7746 u104 104),(R u16 Z582 16)⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6600 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3458,(R Z7256 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7493 u104 104),(R u1 Z41 1)⟩,⟨(R u20 Z1013 20),(R (R (R Z4936 u15 15) u76 76) u79 79),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u100 Z1846 100),Z6012,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2738,Z6809,Z2738,Z2738⟩⟩,⟨⟨Z283,(R (R Z4094 u76 76) u106 106),(R Z7567 u88 88),Z283⟩,⟨(R u20 Z1208 20),(R Z5120 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z2054 u39 39),(R Z6246 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u113 Z2927 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4362 u126 126),(R (R Z7672 u64 64) u88 88),(R u65 Z452 65)⟩,⟨Z1402,(R (R Z5267 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u109 Z2314 109),(R Z6480 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R Z7169 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4775 u15 15) u79 79),Z7789,(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5603,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6640,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3543,Z7280,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7509 u88 88),Z88⟩,⟨Z1114,(R Z4980 u76 76),Z1114,Z1114⟩,⟨Z1871,(R Z6056 u88 88),Z1871,Z1871⟩,⟨(R Z2784 u126 126),(R (R Z6828 u64 64) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z299,(R Z4164 u106 106),Z7591,Z299⟩,⟨(R u93 Z1286 93),(R (R Z5176 u106 106) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R Z6372 u104 104),Z2159,Z2159⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7007,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4512,Z7692,(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1421 20),(R (R Z5303 u15 15) u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2331 45),Z6514,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7208,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4824 u126 126),(R (R Z7811 u64 64) u104 104),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1566 29),Z5701,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),Z6684,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,Z7318,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,Z7528,(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R Z5028 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,(R Z6098 u64 64),Z1949,Z1949⟩,⟨(R u103 Z2827 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z356,(R (R Z4217 u15 15) u79 79),Z7625,Z356⟩,⟨Z1336,(R (R Z5222 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2224,Z6410,Z2224,Z2224⟩,⟨(R Z3048 u124 124),(R Z7067 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4668 u106 106) u126 126),Z7716,(R u16 Z566 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5458,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2394 45),Z6556,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R (R Z7230 u88 88) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z933 u84 84),(R Z4874 u126 126),(R Z7841 u64 64),(R Z933 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5839 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z6748,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3677,Z7348,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7383,(R u65 Z27 65)⟩,⟨(R u20 Z998 20),(R Z4920 u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6794 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z262,(R Z4042 u126 126),(R Z7551 u64 64),Z262⟩,⟨Z1193,(R (R (R Z5066 u15 15) u79 79) u106 106),Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u104 104),Z6194,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2865 u64 64),Z6946,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4314,(R (R Z7659 u64 64) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1383,Z1383⟩,⟨(R u60 Z2261 60),(R Z6454 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7117 u64 64) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z589,Z4756,(R Z7758 u64 64),Z589⟩,⟨(R u93 Z1493 93),(R Z5552 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R Z6610 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R Z7265 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,Z7497,(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),(R Z4957 u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1853 100),Z6022,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2754,Z6813,Z2754,Z2754⟩⟩,⟨⟨Z287,(R Z4106 u76 76),(R Z7571 u88 88),Z287⟩,⟨(R u20 Z1212 20),Z5134,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2084 45),Z6270,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z6979 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z471,Z4378,(R Z7676 u88 88),Z471⟩,⟨Z1407,(R (R Z5281 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u109 Z2318 109),(R Z6488 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3245,(R Z7180 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4780 u15 15) u79 79),(R Z7798 u104 104),(R u16 Z789 16)⟩,⟨(R u29 Z1509 29),(R Z5623 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z6648,Z2522,Z2522⟩,⟨Z3570,(R Z7286 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z7513,(R u1 Z92 1)⟩,⟨Z1119,(R Z4991 u76 76),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6065,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2792,Z6833,Z2792,Z2792⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4184 u126 126),(R Z7604 u64 64),(R (R Z325 u15 15) u39 39)⟩,⟨(R u93 Z1299 93),(R Z5188 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z6382,Z2197,Z2197⟩,⟨(R u60 Z3004 60),(R Z7013 u104 104),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z522,Z4535,Z7702,Z522⟩,⟨(R u60 Z1426 60),(R (R Z5309 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),Z6533,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z7213,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4834,Z7821,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5732 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z6713,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,Z7327,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3982 u15 15) u79 79),Z7533,(R u65 Z130 65)⟩,⟨Z1154,(R (R Z5041 u76 76) u106 106),Z1154,Z1154⟩,⟨Z1967,(R Z6122 u88 88),Z1967,Z1967⟩,⟨(R u103 Z2833 103),Z6869,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z360,(R (R (R Z4228 u15 15) u79 79) u106 106),(R Z7633 u88 88),Z360⟩,⟨Z1345,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1345,Z1345⟩,⟨Z2236,(R Z6418 u104 104),Z2236,Z2236⟩,⟨(R u60 Z3054 60),Z7086,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4707,Z7721,(R u16 Z570 16)⟩,⟨(R u29 Z1470 29),Z5475,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6564,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3373,(R Z7234 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z962,(R Z4888 u106 106),(R Z7848 u64 64),Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5864 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6756 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3692,(R Z7352 u64 64),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3712,(R Z7362 u104 104),(R u1 Z8 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4904 u15 15) u76 76) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5966,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3994,(R Z7540 u104 104),(R u100 Z180 100)⟩,⟨Z1169,(R Z5047 u76 76),Z1169,Z1169⟩,⟨(R Z1972 u104 104),Z6146,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2844,(R Z6877 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z365,(R (R Z4234 u15 15) u79 79),(R Z7638 u88 88),Z365⟩,⟨Z1353,(R (R Z5234 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨(R u60 Z3062 60),Z7091,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z575,(R Z4738 u76 76),Z7727,Z575⟩,⟨(R u29 Z1477 29),(R Z5490 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u16 Z2453 16),Z6578,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7390,(R u65 Z32 65)⟩,⟨(R u20 Z1003 20),(R (R (R Z4926 u15 15) u76 76) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1791 u39 39),(R Z6000 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2713 113),Z6800,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z271,(R (R (R Z4055 u15 15) u76 76) u79 79),(R Z7556 u64 64),Z271⟩,⟨(R Z1199 u88 88),(R (R Z5072 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,Z6214,Z2044,Z2044⟩,⟨Z2877,Z6953,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),Z4334,(R (R Z7664 u88 88) u104 104),(R u1 Z408 1)⟩,⟨Z1391,(R (R Z5257 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u64 64),(R Z7150 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z671,(R Z4766 u126 126),(R Z7770 u104 104),Z671⟩,⟨(R u93 Z1498 93),Z5576,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R Z6624 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R Z7270 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R Z7502 u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z4964 u76 76) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1864 100),Z6032,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2772,(R (R Z6821 u88 88) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z292,(R (R Z4123 u15 15) u79 79),(R Z7576 u88 88),Z292⟩,⟨Z1217,Z5147,Z1217,Z1217⟩,⟨(R Z2133 u106 106),(R Z6354 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2959 60),Z6989,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z483,Z4446,(R (R Z7681 u64 64) u88 88),Z483⟩,⟨Z1412,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z7186,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z794 16),Z4804,(R Z7804 u104 104),(R u16 Z794 16)⟩,⟨(R u93 Z1531 93),Z5646,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,Z7311,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,Z7519,(R u1 Z103 1)⟩,⟨Z1131,(R Z5006 u76 76),Z1131,Z1131⟩,⟨Z1930,Z6078,Z1930,Z1930⟩,⟨(R u103 Z2816 103),(R Z6848 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4200 u15 15) u79 79),Z7612,(R u103 Z336 103)⟩,⟨Z1322,(R (R Z5213 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2211,Z6396,Z2211,Z2211⟩,⟨Z3018,(R Z7026 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z554,(R Z4596 u106 106),(R Z7708 u104 104),Z554⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5434,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2357 109),Z6542,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3331,Z7220,Z3331,Z3331⟩⟩,⟨⟨Z908,(R Z4852 u106 106),(R Z7831 u64 64),Z908⟩,⟨(R u16 Z1623 16),(R Z5797 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2576 49),Z6735,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3647,(R Z7338 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7372 u104 104),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),(R Z4909 u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1735 u36 36),Z5980,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2626,Z6772,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z4016,(R Z7544 u104 104),(R u65 Z226 65)⟩,⟨Z1173,(R (R Z5056 u76 76) u126 126),Z1173,Z1173⟩,⟨(R Z1976 u104 104),Z6170,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2852,Z6901,Z2852,Z2852⟩⟩,⟨⟨Z369,(R (R Z4240 u15 15) u79 79),(R (R Z7642 u64 64) u88 88),Z369⟩,⟨Z1357,(R (R Z5241 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2246,Z6436,Z2246,Z2246⟩,⟨(R u60 Z3072 60),(R Z7095 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z579,(R Z4745 u76 76),(R Z7733 u104 104),Z579⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z6592,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3427,(R Z7247 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7490,(R u1 Z37 1)⟩,⟨(R u20 Z1007 20),(R (R (R Z4932 u15 15) u76 76) u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z1799 100),Z6006,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2731,(R Z6805 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z277,(R Z4070 u76 76),Z7564,Z277⟩,⟨Z1205,(R Z5100 u126 126),Z1205,Z1205⟩,⟨(R (R Z2051 u36 36) u39 39),Z6226,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6970 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R Z7668 u88 88),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5263 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u45 Z2306 45),(R Z6472 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z7156,Z3183,Z3183⟩⟩,⟨⟨Z715,(R (R Z4771 u15 15) u79 79),(R (R Z7775 u64 64) u104 104),Z715⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6632,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3534,Z7275,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7506 u88 88),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z4972 u76 76) u106 106),Z1107,Z1107⟩,⟨(R u100 Z1868 100),Z6050,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2781 u126 126),(R Z6825 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z296,Z4146,Z7582,Z296⟩,⟨Z1254,(R Z5172 u106 106),Z1254,Z1254⟩,⟨Z2156,Z6366,Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),Z6995,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4464 u126 126),(R (R Z7686 u64 64) u88 88),(R Z506 u76 76)⟩,⟨(R u60 Z1417 60),(R (R Z5299 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),Z6508,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3300,Z7204,Z3300,Z3300⟩⟩,⟨⟨(R u16 (R Z798 u15 15) 16),(R Z4811 u126 126),(R Z7808 u104 104),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u29 Z1555 29),Z5679,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z6674,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3615,Z7315,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R Z7523 u104 104),(R u65 Z117 65)⟩,⟨Z1141,(R (R Z5022 u76 76) u106 106),Z1141,Z1141⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨(R u103 Z2821 103),(R Z6858 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z353,(R (R Z4210 u15 15) u79 79),Z7618,Z353⟩,⟨Z1331,(R (R Z5218 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2220,(R Z6404 u88 88),Z2220,Z2220⟩,⟨Z3044,(R Z7033 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4616 u126 126),Z7712,(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5448,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨Z3339,(R Z7227 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z930 u84 84),(R Z4869 u106 106),(R Z7836 u64 64),(R Z930 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5807,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6745,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3672,(R Z7345 u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7378,(R u65 Z24 65)⟩,⟨(R u20 Z995 20),(R Z4916 u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1751 100),Z5988,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6777,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z244,Z4030,Z7548,Z244⟩,⟨Z1190,(R (R Z5061 u15 15) u79 79),Z1190,Z1190⟩,⟨(R u103 Z2022 103),(R Z6186 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2861 u64 64),Z6923,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4250 u15 15) u79 79),(R Z7648 u88 88),(R u16 Z373 16)⟩,⟨Z1380,(R (R Z5246 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u60 Z2254 60),(R Z6448 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7110 u88 88) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4751 u15 15) u79 79),(R (R Z7747 u64 64) u104 104),(R u16 Z583 16)⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6604 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3469,(R Z7257 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,Z7494,(R u1 Z42 1)⟩,⟨Z1042,(R Z4952 u76 76),Z1042,Z1042⟩,⟨(R u100 Z1847 100),Z6014,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2748,(R Z6810 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z284,(R (R Z4096 u76 76) u106 106),(R Z7568 u88 88),Z284⟩,⟨Z1209,Z5122,Z1209,Z1209⟩,⟨(R (R Z2055 u36 36) u39 39),Z6254,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u113 Z2928 113),(R Z6975 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R Z4364 u126 126),(R Z7673 u88 88),Z455⟩,⟨Z1403,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z6482 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z7176 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4777 u15 15) u79 79) u106 106),(R Z7790 u64 64),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5606 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),Z6641,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,(R Z7282 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R Z7510 u88 88),(R u1 Z89 1)⟩,⟨Z1116,(R Z4985 u76 76),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6058,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),Z6829,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z300,Z4170,(R Z7596 u64 64),Z300⟩,⟨(R u93 Z1287 93),Z5179,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2160,Z6374,Z2160,Z2160⟩,⟨Z2999,(R Z7008 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u106 106),Z4518,Z7694,(R Z510 u106 106)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5305 u15 15) u79 79) u126 126),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2332 45),Z6518,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7209,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4826,(R Z7813 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5704,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z6694,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,(R Z7319 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R Z7530 u64 64),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),(R (R Z5036 u76 76) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z6114,Z1956,Z1956⟩,⟨(R u103 Z2829 103),Z6863,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z357,(R (R Z4219 u15 15) u79 79),(R Z7626 u64 64),Z357⟩,⟨Z1337,(R (R Z5223 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2225,Z6412,Z2225,Z2225⟩,⟨(R Z3049 u124 124),Z7082,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z567,(R Z4686 u126 126),(R Z7717 u64 64),Z567⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5459,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2409 109),Z6558,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3353,(R Z7231 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z934,Z4875,Z7844,Z934⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5845 u106 106) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6750,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3689,Z7349,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,Z7385,(R u65 Z28 65)⟩,⟨(R u20 Z999 20),(R (R (R Z4922 u15 15) u76 76) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1786 u36 36) u39 39),Z5993,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2681,Z6795,Z2681,Z2681⟩⟩,⟨⟨Z263,(R Z4044 u126 126),Z7552,Z263⟩,⟨(R Z1195 u88 88),(R (R Z5067 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6202 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2866 u64 64),(R Z6947 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4316,(R (R Z7660 u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1384,(R (R Z5252 u15 15) u79 79),Z1384,Z1384⟩,⟨(R Z2264 u36 36),(R Z6456 u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7121,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4757,Z7760,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5553,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z6614 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R Z7266 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,Z7498,(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R (R Z4959 u76 76) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1854 100),Z6024,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2757,Z6815,Z2757,Z2757⟩⟩,⟨⟨Z288,(R (R Z4114 u76 76) u126 126),(R Z7572 u88 88),Z288⟩,⟨(R u20 Z1213 20),Z5137,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2089 45),Z6284,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2942,(R (R Z6981 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z472,Z4406,(R (R Z7677 u64 64) u88 88),Z472⟩,⟨Z1408,(R (R (R Z5283 u15 15) u79 79) u126 126),Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,Z7181,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4782 u15 15) u79 79) u126 126),(R Z7800 u104 104),(R u16 Z790 16)⟩,⟨(R u29 Z1510 29),(R Z5632 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7291 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R Z7514 u104 104),(R u1 Z99 1)⟩,⟨Z1120,(R Z4997 u76 76),Z1120,Z1120⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6066,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2796,Z6834,Z2796,Z2796⟩⟩,⟨⟨Z329,(R (R Z4194 u15 15) u79 79),(R Z7605 u104 104),Z329⟩,⟨Z1304,(R (R Z5208 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2198,Z6386,Z2198,Z2198⟩,⟨(R u60 Z3005 60),(R Z7014 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z533 u15 15),Z4536,(R Z7704 u64 64),(R Z533 u15 15)⟩,⟨(R u20 Z1427 20),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2336 45),Z6534,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3321,(R Z7214 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4836 u126 126),Z7824,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5736 u106 106) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z6719 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,Z7330,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3983 u15 15) u79 79),Z7536,Z141⟩,⟨Z1155,(R Z5042 u76 76),Z1155,Z1155⟩,⟨Z1968,(R Z6124 u88 88),Z1968,Z1968⟩,⟨Z2835,(R Z6873 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4229 u15 15) u79 79),(R Z7634 u88 88),(R u16 Z361 16)⟩,⟨Z1346,(R (R Z5229 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2237,(R Z6420 u104 104),Z2237,Z2237⟩,⟨(R u60 Z3055 60),(R Z7087 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4716 u126 126),(R Z7722 u64 64),(R u16 Z571 16)⟩,⟨(R u29 Z1471 29),Z5476,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),(R Z6566 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R Z7235 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z979,Z4890,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5868 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z6757,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3696,Z7355,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35652 ok35652)
