import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 9297933715856727310360) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 891797948303196180) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 6789149498030877360148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279761125512) (lf 109963377180726) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 138001057775664) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 129753513033766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 15033983072) (lf 87420906365063) (lf 87420906365063)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 16846258284) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 130855172161606) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256632915856673923078) (lf 7822131135164449013776) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 10402988040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 108860778528776) (lf 1827027) (lf 1827027)) (lf 210014640652350))) (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1297089473536000016) (lf 83568118726680) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 46734143692805) (lf 891797948437413910) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 134150351650836) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3473789) (lf 13490004103) (lf 13490004103)) (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052438445024641036) (lf 1130512370469748792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091597) (lf 16509747248) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854089) (lf 95668450885678) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 918829986595995694) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577618119) (lf 1130533264412213352) (lf 16577618119) (lf 16577618119)) (node (lf 139104664461493) (lf 135255500439656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282224791) (lf 8855220860888101011472) (lf 12282224791) (lf 12282224791)) (node (lf 101717107974297) (lf 85221546786828) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369933) (lf 1153055654153191432) (lf 8389369933) (lf 8389369933)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 3408207) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 138549069316126) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 11007123492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 130851950936086) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 10200834072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 138553498501216) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 972885282054144068) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210991) (lf 127555697705016) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 131952334995534) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 1135006070465888308) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 140754334695542) (lf 5973385241) (lf 5973385241)) (node (lf 7986815065) (lf 9076897090125446414440) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759285257) (lf 1134986279256702992) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 1130537656284774412) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 134149814779916) (lf 1826975) (lf 1826975)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 112161863598126) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 882796796832153638) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 135250937036836) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 12080930868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 9298113863140357341214) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1130522267014070342) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 7969885260326791331908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 95667175669776) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 9298113886230101524552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008925627771322520) (lf 7969669054559328321544) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1711436585663037500)) (node (node (lf 119309428007049) (lf 6346391613663047041048) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107765) (lf 1071941932995690510) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 101164599672846) (lf 843811) (lf 843811)) (lf 3162407)))) (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 4362330137) (lf 7527055291976643887128) (lf 4362330137) (lf 4362330137)) (node (lf 11806208975238779568176) (lf 972862741596012564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 7305739396888977145876) (lf 7047258181) (lf 7047258181))) (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 123157516910646) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 2056240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 17181229094) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161333661712) (lf 900814488709169196) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8117540287063797563540) (lf 16846323828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880275) (lf 8560262136579375169606) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893331) (lf 774698305040252944) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558581) (lf 1098963530357309448) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 118756383326216) (lf 1728715) (lf 1728715)) (lf 141304157569248))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 1008889885857792024) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1130531059885998102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1153056754470141972) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 95119232770189) (lf 116561923440716) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1130531062167699512) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1099005860212703280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288473613) (lf 95668451000366) (lf 3288473613) (lf 3288473613)) (node (lf 64324987297813) (lf 900815588220796974) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577519767) (lf 140754334580840) (lf 16577519767) (lf 16577519767)) (node (lf 1135041812513849524) (lf 135255768875116) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677910037) (lf 9297969740255699828752) (lf 1677910037) (lf 1677910037)) (node (lf 516157) (lf 882790748511567884) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 90169349013516) (lf 14832804045) (lf 14832804045)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 11543248940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43435608825863) (lf 1130533259848810532) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257831) (lf 91270471270436) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 878300893584719896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 783713201815928862) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339945998) (lf 1130533261996294212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 135252279214136) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 5829855753602429288464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 900819985864589366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 8707502788712033533960) (lf 5973286937) (lf 5973286937)) (lf 7852597305)) (node (node (lf 5972893705) (lf 94568200896536) (lf 5972893705) (lf 5972893705)) (node (lf 1466539) (lf 698140415144149006) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 1153049057351761932) (lf 141302345490649) (lf 141302345490649)) (lf 3359007))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 11208532105) (lf 131953073193006) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 11141341222) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 1153052357497307172) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 548928) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 783720897457799212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 1130534361642156102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 127556503011396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 954846693886673028) (lf 109960827043856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 9298167936022699835476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761883) (lf 9127198728) (lf 761883) (lf 761883)) (lf 141304224719085)) (node (node (lf 972878684850667656) (lf 7822131139562495524888) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 698140415546802196) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 118756785979406) (lf 1990885) (lf 1990885)) (lf 3309863)))) (node (node (node (node (lf 155659) (lf 3309881) (lf 155659) (lf 155659)) (node (lf 6510092319) (lf 810731500105793560) (lf 6510092319) (lf 6510092319)) (node (lf 680003) (lf 1130538756333289492) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 9002839851673342902292) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 639040) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 130852286480432) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 12348489776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206245908618) (lf 783720904101576748) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 92487031301390908245950482) (lf 9298113870836938735660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577667283) (lf 2097403) (lf 16577667283) (lf 16577667283)) (node (lf 7852679253) (lf 129756868477016) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615582834823) (lf 8855211853688846254096) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 698136016963354636) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 134149546344456) (lf 1663131) (lf 1663131)) (lf 17248944352))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 100066161770526) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 140747891458070) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 10066722838) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846771849111306380) (lf 14227767374) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1130537659237564472) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 140753998102576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79724123619464) (lf 107214463828020) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568007182266614972436) (lf 8855392014166615818286) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108004269683425430) (lf 1130537662861443182) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 974963) (lf 17181818990) (lf 974963) (lf 974963))) (node (node (lf 1677910025) (lf 1008885487811166224) (lf 1677910025) (lf 1677910025)) (node (lf 516139) (lf 16845471756) (lf 516139) (lf 516139)) (node (lf 6510338127) (lf 1071933684510490636) (lf 6510338127) (lf 6510338127)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 116559775957036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 1130537657895387172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 101166076067876) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743115) (lf 954870333587488792) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 8264952079822667284510) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1745107) (lf 1130537660042870852) (lf 1745107) (lf 1745107)) (node (lf 131957436268774) (lf 9076770962947600744504) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10182836929063844724740) (lf 6715299469142098378768) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 1008906378532208694) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 81372987424776) (lf 14564368537) (lf 14564368537)) (lf 1693418338862694456)) (node (node (lf 101715094462613) (lf 10201071640) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 85221681004558) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 90169483231246) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244321))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 15637733513) (lf 109963242962996) (lf 15637733513) (lf 15637733513)) (node (lf 119310502125765) (lf 1130531060959739942) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 140748628820006) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 13691805772) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695688749) (lf 8855220876281263800364) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530437) (lf 1130538759688732742) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363565) (lf 135253084520516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087250813060) (lf 123154966773776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669479) (lf 698136016694919176) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 7305739390291907379208) (lf 680011) (lf 680011)) (lf 141304224653501)) (node (node (lf 1269907) (lf 6420241640352802766872) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 747682760227078164) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 134149948997646) (lf 1990887) (lf 1990887)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 6510092305) (lf 819738700300075032) (lf 6510092305) (lf 6510092305)) (node (lf 1728707) (lf 747682760361295894) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 118757188632596) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143287027277828) (lf 3375485) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403964965) (lf 16912449600) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 17181138992) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 15570108464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 900814494413422636) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 7379517380278345973806) (lf 12282388627) (lf 12282388627)) (node (lf 14967054487) (lf 1130537661385048152) (lf 14967054487) (lf 14967054487)) (node (lf 68727329169461) (lf 17181638744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546515) (lf 7379481334988652527632) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 738675560435449868) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 8781623031379431981064) (lf 6510321741) (lf 6510321741)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 10603839518) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 1130504672546062372) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 107762206408726) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 123159530176596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 891820488761327684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 1153029269094957112) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 109964249595968) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 8264961099116549947444) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332425) (lf 1130538762775740532) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 9076843038133824847960) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346057) (lf 918813494055895056) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 1130533258238197772) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 118756651761676) (lf 6375989279) (lf 6375989279)) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 98967723868206) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 140754334023716) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 127554355527716) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552868493) (lf 11544059948) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 86866653610014) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 140754334285892) (lf 1744981) (lf 1744981)) (node (lf 131957436235950) (lf 9076897063737167347768) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10182981059645284720644) (lf 8855121781696298680336) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65424767508503) (lf 1008922871206674496) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622493385) (lf 6124994647185017716744) (lf 123709622493385) (lf 123709622493385)) (lf 2056435)) (node (node (lf 119309428007063) (lf 116558433779736) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575925) (lf 891797947900542990) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 9529851918) (lf 843877) (lf 843877)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 15637880969) (lf 123157382692916) (lf 15637880969) (lf 15637880969)) (node (lf 119310502125705) (lf 1107976778201088038) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 107763280150566) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 14227767363) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 9297969755648862617644) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 16846094424) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541484) (lf 1153049061109858372) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84022336846697872777953286) (lf 6641539514444890226704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 85221278351368) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 107761266884616) (lf 1810643) (lf 1810643)) (lf 9445872513900345000124)) (node (node (lf 86441664369572064459407374) (lf 7527046284777389129752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516151) (lf 828747553519894548) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 6789077440436839301140) (lf 1925315) (lf 1925315)) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 90117) (lf 90117)) (node (lf 999903581552459918) (lf 6715398552731947221016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1130512368053829652) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 91269397528596) (lf 1876069) (lf 1876069))) (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 127555698213000) (lf 112162400469046) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668906121) (lf 138001863180336) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 130853024677926) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387271) (lf 16107462768) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835161333678124) (lf 94563235004460) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134705007206549) (lf 15973179502) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 134153707094086) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256632915856606773254) (lf 9297870661063897497616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 16845438984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 7969885227341442498568) (lf 1827019) (lf 1827019)) (lf 210014640521278))) (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 954846689523925016) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 1130512368188047382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 135249863294996) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 131954818023496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124496039062568972) (lf 12349300792) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091565) (lf 2097200) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288473615) (lf 107214061174830) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 95662746632238) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161600663) (lf 1130534363923857512) (lf 14161600663) (lf 14161600663)) (node (lf 139104664330421) (lf 17181769832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159239) (lf 9297942718657935556624) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 137998104920076) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 1153056753664835592) (lf 15101305045) (lf 15101305045)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 16845668388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 134150485868566) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 10939990040) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 138554572243056) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879339946054) (lf 1130522266879852612) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856700463) (lf 129754720993336) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 138546787237955) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 8265096207105371308084) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 76974940848136) (lf 6510288969) (lf 6510288969)) (node (lf 7986815033) (lf 1153052362329145452) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945329673) (lf 9298113855443775946768) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 1107970729880502284) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 17181016076) (lf 1843297) (lf 1843297)) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 11677581358) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166964745) (lf 1130511269750145062) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145191) (lf 17181212708) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828891648401546) (lf 12215148598) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855780147877691534) (lf 8855446048566051340318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1044943975603830854) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 8560181070686570725444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 98965710602256) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 8855446073854818779212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 90169080578056) (lf 778333) (lf 778333)) (lf 1711436585662906428)) (node (node (lf 828746454143238280) (lf 6420178589958019465240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 1130534357884059662) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1153022669206519822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)))) (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 6509813785) (lf 783709903281045528) (lf 6509813785) (lf 6509813785)) (node (lf 565315) (lf 1130522263658627092) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 101165002326036) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133852209159) (lf 3375481) (lf 40133852209159) (lf 40133852209159)) (node (lf 11745468587) (lf 131953610063926) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 138003205521456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 8781623047872106397734) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6420178585566483398790) (lf 16913031292) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 16510050422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 1153049061244076102) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301511) (lf 7527046280379342618640) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 1107970729612066824) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 127552476479496) (lf 2056403) (lf 2056403)) (lf 17249042672))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1071941933532561430) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 90170020102166) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 123158993305676) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1071957876786708536) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 140753326932016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3288473609) (lf 1080959579020197934) (lf 3288473609) (lf 3288473609)) (node (lf 93089501971846011145191444) (lf 8855337970971087274030) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568621060294) (lf 1130534364192292972) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1103514964915290292) (lf 17181802604) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13745439023113) (lf 819734301314039824) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 1130511268005314572) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 7969732107153134878732) (lf 16980353237) (lf 16980353237)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 1071946881670430756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16577847527) (lf 11006246948) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270329483274) (lf 107212584779800) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 91276186993368266130636814) (lf 8264925058224903012382) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879339913230) (lf 1071964473856475204) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110620845065368920025317422) (lf 17181376568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 6346364587667236257808) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 100060793143350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210304249880) (lf 9002650693891923230728) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 7852466233)) (node (node (lf 5973155865) (lf 95667712540696) (lf 5973155865) (lf 5973155865)) (node (lf 1466523) (lf 738675560569667598) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 1153052355886694412) (lf 141302345474265) (lf 141302345474265)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 15637733541) (lf 138550143057966) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 16845684774) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 11140464678) (lf 16175145161) (lf 16175145161))) (node (node (lf 25840603766799) (lf 1597504) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 7379481350381815316524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 1098987171132375110) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792662171696) (lf 129755526299716) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 954862087250813074) (lf 112159850332176) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957927) (lf 9298239993616737894484) (lf 101717107957927) (lf 101717107957927)) (node (lf 778323) (lf 1098953083654111240) (lf 778323) (lf 778323)) (lf 141304224719069)) (node (node (lf 972878684850651272) (lf 8264852997332330070040) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 1130485979774369812) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 127552879132686) (lf 1876163) (lf 1876163)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362280977) (lf 8264952076524132401176) (lf 4362280977) (lf 4362280977)) (node (lf 1614019) (lf 140747891441684) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 9076626827968315326484) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 14227767360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 138004682096688) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 13153894448) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206245908614) (lf 810742501865848876) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282405043) (lf 8855446056262632734764) (lf 12282405043) (lf 12282405043)) (node (lf 14564352151) (lf 1044953871208480856) (lf 14564352151) (lf 14564352151)) (node (lf 8389566549) (lf 130856380121176) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 9297933711458680799248) (lf 10268893319) (lf 10268893319)) (node (lf 3825655833) (lf 698139315498287116) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956932425629850) (lf 135249057988616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304157569248))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 10603724830) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 747687708499165220) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 140747555078166) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 15033172046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 1130538758749208632) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 7305793459875714990136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731948684) (lf 954870335466537012) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593222676) (lf 9298167915131978907694) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568620961942) (lf 1108016360619688046) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 974903) (lf 17181868148) (lf 974903) (lf 974903))) (node (node (lf 3825410071) (lf 1080943082922835984) (lf 3825410071) (lf 3825410071)) (node (lf 417835) (lf 972862741059141644) (lf 417835) (lf 417835)) (node (lf 794719) (lf 101164465455116) (lf 794719) (lf 794719)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 123156845821996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 1107975678689460260) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 10940039198) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 9297969747952281223198) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 1107993270875504708) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 9003056044246666379320) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182981059645284720658) (lf 684626312492679184) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 31339772796951) (lf 954875276826345536) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272265) (lf 7969660047360073564168) (lf 15101272265) (lf 15101272265)) (lf 1693418338057388088)) (node (node (lf 119307280507029) (lf 109961363914776) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 828747553117241358) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 91268994875406) (lf 140752589668572) (lf 140752589668572)) (lf 3277089))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 12416491657) (lf 112162266251316) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147973) (lf 1071947981182058534) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355938164705535279146) (lf 101166210285606) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 43432789794827) (lf 1335374) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416622097) (lf 810742495222071340) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530389) (lf 140750777180230) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363561) (lf 17181474884) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 698139315229851656) (lf 135802102669463) (lf 135802102669463)) (node (lf 614427) (lf 101164197019656) (lf 614427) (lf 614427)) (lf 139104664527037)) (node (node (lf 1269899) (lf 6715389545532692463640) (lf 1269899) (lf 1269899)) (node (lf 532543) (lf 1130494775867523092) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 17181032462) (lf 1892547) (lf 1892547)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 1297071879068254224) (lf 8264961083723387158552) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1613893) (lf 137998776008726) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 127553281785876) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 112163608428616) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 882806692436803640) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 15838576688) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 1080958479508570156) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 8264961095818015064110) (lf 16308953267) (lf 16308953267)) (node (lf 16577667271) (lf 1130538760896692312) (lf 16577667271) (lf 16577667271)) (node (lf 139104664576213) (lf 129757942218856) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 7527055287578597376016) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 1130493675819008012) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 1153049057083326472) (lf 8389402717) (lf 8389402717)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 116558836432926) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 882795697320525860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 108861718052886) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 774698305241579536) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1130512371275055172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 108863999754296) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 131952334995520) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 900818886352961588) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 140753864188020) (lf 6510288981) (lf 6510288981)) (node (lf 7986913385) (lf 9076897081329353392216) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677893641) (lf 8855355968876922372112) (lf 1677893641) (lf 1677893641)) (node (lf 1548459) (lf 1071941932861472780) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 127552744914956) (lf 778271) (lf 778271)) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 100067235512366) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 91269867372582) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258185) (lf 129753378816036) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552835717) (lf 13087637548) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015105872015) (lf 9298077834343338311710) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158341) (lf 13288824902) (lf 64327135158341) (lf 64327135158341)) (node (lf 131407344877742) (lf 1153055657374416952) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190675) (lf 9297843639466133225488) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 1135023662652096576) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493337) (lf 6789077433839769534472) (lf 123709622493337) (lf 123709622493337)) (lf 2056427)) (node (node (lf 101715094446217) (lf 123155503644696) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 10403037198) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 972855590743572494) (lf 827459) (lf 827459)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 101166211170440) (lf 131953475846196) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595147913) (lf 1130538757541249062) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 108862791794726) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723237347941498886) (lf 14228676692) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62126769446957) (lf 819749694476828716) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771141) (lf 15570526312) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753663541480) (lf 118760544075846) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10256524826167014998022) (lf 6715326490739862650896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7010591510958326464662) (lf 828747552714588168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 7969876220142187741192) (lf 1810635) (lf 1810635)) (lf 9445872513899808129212)) (node (node (lf 105014031999119) (lf 774702704026288152) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 1130504671472320532) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 82473304375316) (lf 1925283) (lf 1925283)) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 783709902341521432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 10403086356) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 828743699055116308) (lf 7315726437) (lf 7315726437))) (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 127555698196616) (lf 12214452278) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044953874296258756) (lf 108862053597232) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722712141) (lf 134151559610406) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124826914795126800) (lf 954857684640202796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 134704470204565) (lf 16846274670) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 135253218738246) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301523) (lf 6420241635954756255760) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 972862740790706184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 8560181037701221892104) (lf 2056415) (lf 2056415)) (lf 210014103650366))) (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 1008889885857677336) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 10403102742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 17181081620) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907717) (lf 3539325) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153036) (lf 16845832248) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057627309) (lf 1062968266563715120) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140957193) (lf 900815593925050414) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864357) (lf 954858784151830574) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577716423) (lf 1130537662458789992) (lf 16577716423) (lf 16577716423)) (node (lf 1135041812513980628) (lf 130857722298476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6715326495144419672198) (lf 810727102059282448) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 828747552983023628) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 78074720927756) (lf 15101305037) (lf 15101305037)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3490127) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1044925283906158628) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 17181098006) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 10201096216) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 6420241643651337650206) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322848423038629232654) (lf 1044942876092203076) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 61030076637231) (lf 130854232637496) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9298113875234985246772) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 8707493781512778776584) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986683961) (lf 1153056760509939822) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846101) (lf 9298239956233342550032) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 140747891376140) (lf 1564827) (lf 1564827)) (node (lf 6510321753) (lf 8707836057283482812428) (lf 6510321753) (lf 6510321753)) (lf 3211543))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 116559910174766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 891803996086911014) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 8707836070477622345764) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 12214362166) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176664260774) (lf 9298167906335885885470) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 1130531063107223622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 1153030369411907652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283269) (lf 100065222246416) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 9298167931624653324364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 7305658325498614562824) (lf 761939) (lf 761939)) (lf 1711436585126035516)) (node (node (lf 972861642219094152) (lf 711652308303462424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 1098963530759962638) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 107761669537806) (lf 1892581) (lf 1892581)) (lf 3227943)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 4362330129) (lf 8855220865286147522584) (lf 4362330129) (lf 4362330129)) (node (lf 581699) (lf 1071941933398343700) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 7969822183543728963604) (lf 7852630117) (lf 7852630117))) (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 13422362688) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258696) (lf 138004279394352) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 9076770953051996094502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 711647915559436422) (lf 86866653634590) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 9298077842039919706156) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 16846340214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1153051260267364422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985504407) (lf 774698305979777040) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 140747891343368) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 129751499767816) (lf 1728667) (lf 1728667)) (lf 17249042656))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 95668115193886) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 1098963531296833558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3441023) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 131955086458956) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1130534360702631992) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 140753461166128) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 1080971124630487086) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 1008901980485697582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917878626533526) (lf 1130537662727225452) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1135041811574325428) (lf 134156391448686) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31337759301653) (lf 900799095143661584) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 891797947766325260) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 9395634188) (lf 16980353229) (lf 16980353229)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3211609) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 112161729380396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 1130534359360454692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 972867685371478052) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270128132100) (lf 900827138058944536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 8855220868584682405918) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 1130534361507938372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 8560262128882793775160) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46730922074117) (lf 6420151563962208682000) (lf 46730922074117) (lf 46730922074117)) (node (lf 9002857884217955877012) (lf 1008906378532094006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 5534689829625983565832) (lf 15101272277) (lf 15101272277)) (lf 7047159865)) (node (node (lf 48932092846089) (lf 98966247473176) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056371) (lf 747682759824424974) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 81373390077966) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178785))) (node (node (node (lf 4764852231) (lf 3228009) (lf 4764852231) (lf 4764852231)) (node (lf 12416508041) (lf 100067638165556) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745161) (lf 972868789379727398) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 972868784883105830) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43432789811215) (lf 13422362691) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416622125) (lf 7527055302971760164908) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 1130537660177088582) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662138928) (lf 130855037943876) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7822230218758660702340) (lf 9664315408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 9298240000213807661152) (lf 105015777091735) (lf 105015777091735)) (node (lf 778315) (lf 140746615554056) (lf 778315) (lf 778315)) (lf 141304224719037)) (node (node (lf 253979) (lf 8855148807692109463576) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 738675560972320788) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 129751902421006) (lf 1876131) (lf 1876131)) (lf 3375405)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 6509764625) (lf 819738699360550936) (lf 6509764625) (lf 6509764625)) (node (lf 1630403) (lf 140754333892628) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 107762072190996) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 15033172032) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 138005084799024) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873069) (lf 13288128560) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 810742495423397932) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 14967054535) (lf 1130531064315183192) (lf 14967054535) (lf 14967054535)) (node (lf 8389566517) (lf 134154915053656) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282175639) (lf 6715398548333900709904) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542169) (lf 1130484879725854732) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 17180983304) (lf 1810525) (lf 1810525)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 10773348927599370608674) (lf 109961766567966) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907571875973) (lf 137999715532836) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 101165136543766) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 10939924496) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 16107044942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 140749837656120) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 107764488110136) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731948680) (lf 900827140072210486) (lf 9731948680) (lf 9731948680)) (node (lf 101716973740197) (lf 819754092523339828) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568218308758) (lf 1130538762373087342) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16577880247) (lf 17181884534) (lf 16577880247) (lf 16577880247))) (node (node (lf 5972893719) (lf 900799095546380304) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455200006170) (lf 1044920335097200652) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 107761535320076) (lf 6510338079) (lf 6510338079)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 1130538757407031332) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 10603749406) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 8264961087021922041886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1990867) (lf 1130538759554515012) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796782) (lf 9076843020541638803512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 83418980840614172431630340) (lf 684626313432203280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 123151745400896) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272217) (lf 8559955857719852957704) (lf 15101272217) (lf 15101272217)) (lf 1693417238545760312)) (node (node (lf 101715094462601) (lf 112160387203096) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 1130504671069667342) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 7969741115451901263886) (lf 140752589668568) (lf 140752589668568)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3391851) (lf 9597689991) (lf 9597689991)) (node (lf 15637880997) (lf 12080234548) (lf 15637880997) (lf 15637880997)) (node (lf 110514274869385) (lf 1098969578946330662) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 7969822193439333613606) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863536647) (lf 639043) (lf 43433863536647) (lf 43433863536647)) (node (lf 62126769446959) (lf 7527082324569524437036) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319301) (lf 140754334302278) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347177) (lf 8560262135479863541828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 17044108140563) (lf 138548129792016) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418983) (lf 698140414741495816) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765570287955020955674) (lf 7969822176946659196936) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 9445872513900345131228)) (node (node (lf 1302559) (lf 774702703086764056) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 85222083657748) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 8781623034677966864398) (lf 1892515) (lf 1892515)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 1297089471254298640) (lf 900803493190172696) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 46734412161093) (lf 882790749182656534) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 129752305074196) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416805) (lf 13422411848) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1130511270958104632) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 15972810800) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854093) (lf 819750800632234030) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 8855256906177794457646) (lf 16308920467) (lf 16308920467)) (node (lf 14564253847) (lf 140751985139800) (lf 14564253847) (lf 14564253847)) (node (lf 139104664576181) (lf 130857453863016) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 783705505234534416) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511056563710617616408) (lf 747682759690207244) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6241820749) (lf 1153051256106614792) (lf 6241820749) (lf 6241820749)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 123155906297886) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 891802896575283236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 127553416003606) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 783715955024183312) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 138552693194836) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 13154607172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211051) (lf 1153030368606601272) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422740499) (lf 109962102161480) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 954862082686713908) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 140754334679156) (lf 5973385289) (lf 5973385289)) (node (lf 7986913369) (lf 9003074085033454960744) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825410069) (lf 9298077826646756917264) (lf 3825410069) (lf 3825410069)) (node (lf 1548443) (lf 1130534357749841932) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 129751768203276) (lf 1843423) (lf 1843423)) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 11677466670) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 137999849750566) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 130852890460196) (lf 7584161865) (lf 7584161865))) (node (node (lf 774698310208405636) (lf 11678277678) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458746023) (lf 1008893184392675358) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 16845946950) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 1153056756886061112) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 86871082516496) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 1135030259721961536) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307448473) (lf 7305586267904576503816) (lf 119311307448473) (lf 119311307448473)) (lf 2072701)) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389140541) (lf 16845488142) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 1098956382188994574) (lf 827427) (lf 827427)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 127555698213028) (lf 138550545711156) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906181) (lf 140748629696550) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 118758396592166) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 15033720928) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672337) (lf 7379517379178834346028) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 16846225512) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753663525096) (lf 127556637229126) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10256632915856673923090) (lf 711647910256951312) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 8560172030501967134728) (lf 2056413) (lf 2056413)) (lf 9335178535360133824700)) (node (node (lf 855771350710796430) (lf 7822194189957278826520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 882790749048438804) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 7969669061156398088212) (lf 1990851) (lf 1990851)) (lf 3260721))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 2080579601) (lf 7379481339386699038744) (lf 2080579601) (lf 2080579601)) (node (lf 4362543153) (lf 16845537300) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 9932505108) (lf 7852597349) (lf 7852597349))) (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 1269808) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722712109) (lf 135251071254566) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 96217938911371) (lf 16912769148) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124835161333678096) (lf 1080958476085624876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834406084) (lf 16375832692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 17181491270) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834835) (lf 6641602564839673528336) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 1071941932593037320) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1153030365385375752) (lf 1826971) (lf 1826971)) (lf 141304224686305))) (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 1080947480969347096) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 16845553686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1153055654958497812) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651596) (lf 13690847308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601103884) (lf 1130522266074546232) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590605) (lf 1071975465952673840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175837705) (lf 900827139535339566) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 1080959575597252654) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966907031) (lf 1130538761970434152) (lf 14966907031) (lf 14966907031)) (node (lf 1135041812513980596) (lf 134156257230956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253401) (lf 7822230214356251344912) (lf 1253401) (lf 1253401)) (node (lf 101717040857240) (lf 1130504670935449612) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980386013) (lf 8707502790911056789516) (lf 16980386013) (lf 16980386013)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 1062939682415673380) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257863) (lf 1153052356557783062) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797105876965343236) (lf 13087473688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026049810471) (lf 783713200876404766) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920480632667160590) (lf 1130531062973005892) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927727) (lf 134152767569976) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 83572547584016) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 9298167918430513791028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 78074452492296) (lf 6510288921) (lf 6510288921)) (lf 7852597337)) (node (node (lf 3825410057) (lf 86871619387416) (lf 3825410057) (lf 3825410057)) (node (lf 2056383) (lf 698139315632504846) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 9003056020057410568204) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 12416508069) (lf 123156980039726) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745221) (lf 1130512369261789222) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 9003056033251550101540) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828891648401540) (lf 1335360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071952929991475342) (lf 6641611587432091074604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 1071965573368102982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171752) (lf 118760409858116) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 810731505810817156) (lf 9664200720) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104703966975552176150) (lf 1135030259721961550) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 91268592222216) (lf 761931) (lf 761931)) (lf 14020088509751603462204)) (node (node (lf 972878684850667668) (lf 711652309242986520) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091061) (lf 1107970730014720014) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 108861181181966) (lf 1925349) (lf 1925349)) (lf 3260711)))) (node (node (node (node (lf 548871) (lf 3178809) (lf 548871) (lf 548871)) (node (lf 6509813777) (lf 6715425574329711493144) (lf 6509813777) (lf 6509813777)) (node (lf 614467) (lf 1130537656821645332) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8781478922788425629716) (lf 7315693637) (lf 7315693637))) (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 13690830912) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 138004547862576) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 1153052357631524902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783705509597364358) (lf 1080950779504255006) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7717969971) (lf 1008900880974069804) (lf 7717969971) (lf 7717969971)) (node (lf 14564352199) (lf 2097307) (lf 14564352199) (lf 14564352199)) (node (lf 2007157) (lf 127557845188696) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 7822194185559232315408) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 140754333794312) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 130851011411976) (lf 2056395) (lf 2056395)) (lf 141304157569248))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 1130537656955863062) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 91269531746326) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 3473791) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884109) (lf 138552156323916) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 1098979474550980664) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 140753863868464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724123619464) (lf 1135002771931029550) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 1080959575597367342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568621060246) (lf 1099009161364930670) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023543) (lf 135255903092846) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 954842291477413904) (lf 48929945346069) (lf 48929945346069)) (node (lf 516147) (lf 10403020812) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 972854491231944716) (lf 1826911) (lf 1826911)) (lf 3260681))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 11543363628) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 1098968479434702884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 140748494602276) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270329483268) (lf 83568118751256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957880799342247591950) (lf 7822230222052832739358) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 1098986071620747332) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 9002983986652628320312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 6641512492847125954576) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 1080963973643763766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368585) (lf 6789068426640514777096) (lf 14564368585) (lf 14564368585)) (lf 1693418338862825528)) (node (node (lf 84122774184073) (lf 100065759117336) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 1130494775464869902) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 82472901722126) (lf 123709958095064) (lf 123709958095064)) (lf 3211553))) (node (node (node (lf 2617434119) (lf 3260777) (lf 2617434119) (lf 2617434119)) (node (lf 15637880999) (lf 12080119860) (lf 15637880999) (lf 15637880999)) (node (lf 12101532535098123517960) (lf 1130522264866586662) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 1071947978161651750) (lf 1925227) (lf 1925227))) (node (node (lf 43433863553039) (lf 13423370312) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189365777) (lf 783720898397323308) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400518164) (lf 1107994370387132486) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 134153572876356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087049461892) (lf 116557896908816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 698134917183275016) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 7231952413996934955016) (lf 778267) (lf 778267)) (lf 141304224653533)) (node (node (lf 1302683) (lf 9297870665461944008728) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 1130493676355878932) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 130851414065166) (lf 1925351) (lf 1925351)) (lf 3391789)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 6510092313) (lf 7527091320773662916632) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 738675561106538518) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 108861583835156) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143287027277830) (lf 3219847) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 16107044928) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 138005219033136) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 14496235568) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 94568939257900) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 819750793988456494) (lf 16308936883) (lf 16308936883)) (node (lf 16577716441) (lf 1071975468972752984) (lf 16577716441) (lf 16577716441)) (node (lf 7852433461) (lf 135254426697816) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488019) (lf 783705504295010320) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 698140415009931276) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 8560262102494514708488) (lf 6510321749) (lf 6510321749)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 112160789856286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 828752501791981604) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 8560117995003019984918) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 9664225296) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 16912449614) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990904631520952460) (lf 140754334187576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 9076680890955053170744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731932296) (lf 1135007169977540662) (lf 9731932296) (lf 9731932296)) (node (lf 101716973740181) (lf 7379517383576880857140) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 140753461534830) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 9003056061838852423768) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 8265042144118633463824) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 1062934733606715404) (lf 1564861) (lf 1564861)) (node (lf 778319) (lf 108861046964236) (lf 778319) (lf 778319)) (lf 3195149))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 138550008840236) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 140748495478820) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 118758262374436) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 13087522846) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218744414351) (lf 918821190502973470) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 140750642962500) (lf 1728659) (lf 1728659)) (node (lf 131957436268718) (lf 1153049060304551992) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10182981059645083369476) (lf 7822104113566684741648) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424767508519) (lf 131948912164928) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564270233) (lf 9076464691784659927048) (lf 14564270233) (lf 14564270233)) (lf 2072827)) (node (node (lf 119307280507017) (lf 10201186328) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 882790748645785614) (lf 1548349) (lf 1548349)) (node (lf 140752589652184) (lf 1153012773601722382) (lf 140752589652184) (lf 140752589652184)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 15637717129) (lf 116560312827956) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906183) (lf 1130537658029604902) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 9076626837863919976486) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 14228414548) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688721) (lf 7822230229749414133804) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 14496784472) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990184) (lf 9002983993249698086980) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 30238650327059) (lf 6346391609265000529936) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 738675560167014408) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 7305793433487435923464) (lf 1827037) (lf 1827037)) (lf 9445872513900345131196)) (node (node (lf 2080563215) (lf 7379472332187444281368) (lf 2080563215) (lf 2080563215)) (node (lf 4228309023) (lf 137998641790996) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1153049057485979662) (lf 1990891) (lf 1990891)) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 10625756967207314849808) (lf 918817891968090136) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 55531042054213) (lf 1130511268676403222) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241445) (lf 130851816718356) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778631) (lf 3441021) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416781) (lf 116561655005256) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 891813891691561016) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 16375513136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973577) (lf 819750794189783086) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 900815587818078254) (lf 1482805) (lf 1482805)) (node (lf 16577667223) (lf 140754334449752) (lf 16577667223) (lf 16577667223)) (node (lf 139104664461525) (lf 134155988795496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546503) (lf 8264925050528321617936) (lf 10671546503) (lf 10671546503)) (node (lf 12416639157) (lf 1130494775330652172) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 1153052355618258952) (lf 8389369941) (lf 8389369941)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 131951999451166) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 1130512369127571492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 129752439291926) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060971) (lf 131956428636256) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097415308) (lf 16845930564) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211023) (lf 118759604551736) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 116553870327875) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 1008905279020466228) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972287513) (lf 140753998405750) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913337) (lf 1153052362060709992) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972893717) (lf 1008885487811280912) (lf 5972893717) (lf 5972893717)) (node (lf 2056381) (lf 1098963530625744908) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 130851279847436) (lf 15101321375) (lf 15101321375)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 109962840309806) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1130504672680280102) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 134151425392676) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918813498284261508) (lf 11677491246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384938639) (lf 1080950779504345118) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 972886381565771846) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 108864805060676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 94567664025616) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 1080973869248528456) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622395033) (lf 82472499068936) (lf 123709622395033) (lf 123709622395033)) (lf 1711436585663037532)) (node (node (lf 119309428007061) (lf 138548666662936) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 972862741193359374) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 140747018207246) (lf 843843) (lf 843843)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 127554490237064) (lf 12214337590) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502109321) (lf 140754334040102) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772246187) (lf 127554489745446) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387275) (lf 15033172035) (lf 96216999387275) (lf 96216999387275)) (node (lf 62126769446929) (lf 7527091331768779194412) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771093) (lf 15838961772) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 129755660517446) (lf 1990771) (lf 1990771))) (node (node (lf 10256632912558071889926) (lf 7379409277394614468624) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 882790748243132424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1153029265873731592) (lf 1810587) (lf 1810587)) (lf 210014640652382)) (node (node (lf 999886538786652302) (lf 8855211858086892765208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516127) (lf 1130511268542185492) (lf 516127) (lf 516127)) (node (lf 1990819) (lf 90169885884436) (lf 1990819) (lf 1990819)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p31527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c4853c0950707215c3d8438187020f041c150a5809204b483c406980d207dc0bd500f8446403a851c725062e1ae2850c2252131427e11282c104a203e43f287bd91121ef284ec019002a069284dc22504a2270c04a50998c6a01bc1295097844a04ec0d6835504a642560bf87e7212721f43e3434f8102115a1a5c34f07720d2a57cc5a320052bce0c785c10a5d1cb63968b4107c62bca396c3dd07b20f6c57c47298b4615642e746b98e5a17a439446b58d72179c35a48878b4e1e1c2e947f1910e1fc25adc7150e2e2d6a848c78b0ba9423e315824889ef13dc2c9508d8cea1b4a845c0b701b942263818726a10f1b6c37b4203877a0edc2df8202a10b169c3c5508388020dea840c5e50bce1b4a83fc81910e541f683e8f1f1e1e1d2c7604237844600fc1508236a0fb41f478a87491d7d41f63a687471d8d41ee09f816ca0c7418c6d281291bb141e605b80e0a0ef1d5c3c650758e061caa839ce9b1d3a1b7c74c414783de051c2c950718ca60992801c5bd0b9d208636190028baf104c2d185a5088517562eb85770ba9205e45983b51042205a837c365115a2036448880ca0db1794369506b8e720de4296506986e614b27ffcfff043208544e850678b7e173a832d065042608344e3506593a2081c51950638246046c6d65061816e037a82fc1f301bd417605b810ca0b708b41468030a06f019c81b50598c861b4282bc35704a5415615d86d4a0a71904828c40d08993cee79d87490e8e3b4279dced90e9a3cea827c64d0da141362a98790a0971034039844ea0930c4c1ea4ecd8e7e1cf47665047877a0f3c15850458456193c3005043844a06c41af808f2083094c4e1c6d70f5126a613982b0934f270c4d48713134d270e38a8717138540fe04987d78fae40f644b87aa8ff722243fd503b8cbe094436b8868a07322543fb5033a04e40cc0495037881a11340499035905a40ce44a87a8a0630084013810ca05f1cec686502d99620c8c607502b89ca227c424c891109140a6209847f009e1102384c6010eb21c242c95027881a20b4227502588fa19b25a7c39b07262d3a811c3ef0811223e44f87510f431e8444750218816109280fc895105940762bf8591096d406e1118236a0332a3451a820913a5405e03b80b0a02b04940958dac9bf306ec0d881c71bf12dd617186d496e740545ba81a916e540560dd81b117d1404e321866ca0231d643828592a01f0c8c3058043047140363918778a01704fc0b450098402101408950078926166425040e7831e170410240e381c6005c0734f7188063dc2802c71f0e361802253c3e30d1e1d92100c1ef0401128e2518567094d14e62cb85390b8d400e2d08689110540064ee8207147d3ffe4ed821315291dee2d6877a82e31d5c3bc877b0e061884300416b82d600640b84ffd80b210f23cdc0130f361e627fdc67b09353fe67aa88589fef187421d4ff58c1608da73bc31b07a939d673a87411ced3a363a687431d193fce189837c9fe301640b64fef9fde3afc76087411d913fbe7f78f0f0e8a3c827f7c74d0e863c5a7f6c3e707d209227f5c4130452016c0184fe989a2164a7f3c4731fb93f9631184af08853f8e14582b097c7225c3df487b912a21ea5f0cbe317c2164a7f0c62b00b610fa414c85710513f7e44b87d69fbb191c7ed47df827e015c1a2816c8f3f1e7c3ef40c183e603027edc41508ad3f4e20a8fd29fb308f40184f698b661afc265878510873da44214fd78cea1b427eac4c5107e22627e9c65508ad3f4611582649f9f05140d24fcd827e06920b0c15d02c200c27e5c28b05d13f262d485089f8f08ac32a82648f7322243dc483f915220fa3e0c87d0f8121e644488789f8b169c5574fc38e061c92404c5a5096d1e963d288089f83169c1f38fbf8eae1dea413c8971049003e00780010c1e1a4421288791112209a3d1c7a310851fbe44e87ee9f7b226c42d4fbb9052215c3ee4fb9904a225c4354fb783de07cc0864fb58e2a0f843b14fb38cea1ac27d8cf9d0dd5229e45388a910053ebe14582e49f5b19143364fab8bca1ce27d4c5f10bee1b427d3c5e50bce1b427d2c5b71ebd3e8e32587389f431afc3bf8f9f8dda3e7645388a9110122163d188849f373d5444c477f8b6e1afc3bf4f99872e10227cbc22d045e0f527cac28b056d3e4e3f0889510453e4624c85929f1f1d5c1f486ad0ef91e9e3d3880b06c93dde1f68f769f1b26d42044f8b84760f941584f898212080a0a3c1470401201644e88049f0f105c20c85929f0b10e40184f83810a115a7c0c3131ef93dfe1ee8aa49efb0a2c1f283d49ef70e5c38a84090ec226d644d881c92ff26d407b897e9ef3274c10989689eef0c341b24f75874607a27b9c16303d53dc60f7818d04013dbe31384408db31f5436bc8950fc1044e36b85ef0db10446088801f02253db64598409103f1e9440f4f6b8d821ccc3c048618d7e16dc399877e8f2f1e5c43085e29ed3221c4574f678f0a3d961688f63915e1fd644387f49ec316ec3c24f5f8d7e1e123f9c8a90fe53d7609f80309eb707bc1014f5989a2142a441c6eb0eca220c44dc89d11351f2645487c89eaf22c43e5c85f0f953d5645488a69ea7159c2644f5187ca0aca7a7c8a71152206a6dfcdbd1b5a1b846df4f4d815e07aa7a5c2f50d861bb27a4c49709693d1e34083cf0b25) (ReplayFast.packedGroup 6 0xec3098e5f0e06180433c84230e720dd41bb83d48847180c2ed87730e4e1c941f284d90d6a1274211503d8bb2395403390d92079431e7eb8e5ca07b39543b68603207a431c72490cd1ca6104c03386031c9644940498033215e12cc86d843ea24b17742ec87b110ae1fa412882bb05863974891c6ef21194336033803b224a024a863d0750456395c72a80670112433281ec0670bb6176488990c701251db672d860f1ca6104c81e86470ed940f681e8e54a1b3191489190d8a07b019c72d860f1ca6183472f8603207a395c89281c9012d44962ed85d9218d40f6209808908fa13ec2208055026e25a2408c89710c6178a1a1ce590686204487f8e57207a39848928e5104de392411280650c7e43ee89487b110ae1fa412890fb0576191c72582c3211a3972895c22500ca415e31f9056a24b43fc72b903d01331d147304097812e000404c503da1fe395c3238415224a392403291290f56225c412912b1ca2140c81e512d88e619b2892d075225a018c892512da1fe395c89487ab112e2094895c6470c321d2c7318e5f0dea43f433684d908e6394c888c40b0076109a87dc6ef225543de3778fd6902339644088342a19b073404b87b3103220dc87b8265219a430433650f78c92103422786391cba1bbc33a82570da943d620991109023395403388111ca209bc72482250c8243ec88f825106a243dc88990d90c8a398c37a90f5225543de03390f70125448637786d4a1f7019c87cc40d2189204603391011cae444c04987b3103220dc40890f91c91204603391011cae444c04987b110ae1ffc40887b3103220dc3d58897104a103430c822b0c9244841a8839104ca0aec7258301060e0a5436e90251ca6109424e86b30cea43ea890c6492226103430c90c1204a394c213842509b212748908e610e7e397c7318769224f434435751218c9243047259113224206dc28f8e2aa243103430c90251ca6109c26c8e6321fa397c38b9120a1fb1c0c3b48724a1831bd473143439cb2396c87e90ff1cae0d0c72480652182394489487ab112e20948938fdd08e6394c205803b084e109486784df0a06136424f8e5f1bfe39846d4834106be014471581d120f544ae72e82c31c95140e2058502a25310546218c41012e024c0dc81c3006600ec8578e2b1bfe394c239861d088210fc26885010956149c2c9512780ca08943d587b1112e215c41287e904a6177c31f8e611fba11cc72985038076109c86784df0a06397c1a08dfea18343fc72b8065039a025c3d888570fd201943a28e631cc243041aa91258a5238aa860c22504a6093431d82bb1cba1bcc0894343868641d61378e508687396c1a18e4b21fe395c0e6864701123f6c23986691ca600ec04c87ab0f62225c42b87ff104a102c860503d9ca61db623984568ed740f4412467f8076433a281c03b084e433c26c8e5f0c3641d21a1c35121fe395c0e6822b0c8e10543a2874b1cc6398472f837906ea0ddc30d87031c56180403180970f5222543e1817f0e06310c620813b1bfe140c29085250b2619fc1ea83430eda1c9a281c5030ed61c92886c2250c7e0d7c12950ff8c8e105423b8456a1fb396472a910d1cb2019c88980930f62215c3f490fd06a2447c72491250c72397487f8e62a24b019c72c9123a22640ca890c4070739444602c9110a23f08943208252a1fb019c88980930f66206441b840d215643f473050c1880e19241158e4b04ca0aec18383010dba1a3433690c1084a394a88ec4d909fa109c729511b82f2004c0fa80b301e604546e850fd9cc643f488c86391cba1bcc7d45119881a113a889c033007600dc88951178c861b6a88ac097012606ac019803b222737fc72984fd08261874888c47d0881410611281b706aa410404b510f89fa402a886ce551cae4404728910d04de3922886ce571caa019c0e490f7012d442e42b87e904a2442616191079cba44163798e62a2070b04128510180ce10340e687450e96025c7318e611cbe1ecc3818819106e43e472490fd089e18e472e90ff8de6095c08950fd881a3e8c87dce5d0c72113a87cc40d0c82113a87bc641081a431a86cce551cae019c73090f1105a22543d490d8a1eb1904112840d1f4617dc369844f057620d48738250a1e7014480550f1881a42aa877c015004a189c27d8440a1db13f40b450eb904e20ba874c4ff068205b2873c8570fd1439622e840b0cbe1b7436f8e5d218a438e1128253216609441a88e61057643863258fa30bee1b4a86fc5f70db5146628c85130b25002680f8868800f020c72480851caa190403e8dd10002001c00482c121bb0944862d0c50fd5436e01d8e5308fa395c22c90d721b3072404b50d78256392a86ac2c304a1434e35890d18bee1c92867c40b0c26137421350cd84b6095c243848d2183392c6b1845908e611f472a8e57081a019c0e690c11cba18e4865c12b2193025c863c7b3218b206441b844ea1870c9c0aa50c19ac6395c0e680671c960b7c6e88121012e1ecc40c88371ac6019c2068e57089e18f473087390e0614ce3a58e5e8a6314c42c08532a17f021c7e950bd8aa242ee268852ea173137c21350b7881601c422e90ab106605fa85ac62709f640a27b7c4131edd42ce1af90a0a1631d343a38e510682397a857c039006a36a2856c40d089e05ec419d093106542ae31e844ea153)) (q (ReplayFast.packedGroup 6 0x1f8444a87cd0fee203c0bd81170f5e19b420381bd0be2190c1ce8e5d0e7e0c7c1618e631cbe1c9c18387690dc2396a0bdc0b1002e01246d4810d03ea101c0de81290435004613283431ac639247288e4b0c8201cc206800708b23964715835522a61f8c3f087e7112e225443e88250f7e203c3e385030c06187430d86191ca6397c72d817b1bfe454408b83751ba207dc84f8011030543d614f849f01910dd60968da90366101c020849f073a1c5c214417b8c36397c30e8e53035a0dd4022817a8a07099472480731ca2392c71591530fce21f43e387e1112a1fdc3f58819106e0d0c6b18641081a001c22c8e590a060e0484b84511bfe07740259151022e43d46e882c1098243248098e5ca1eb0d5400384591cb21ebc33685f30bea190c0d98e5d02fe0b0c09c91491405140e1328e4900e639447258e2b22a61f8444a87f7000e116472c86450cda140c6e882c1219b048c864c6dd080e0c1a281ce2b1ca209941a18d63000e116472c8e491c9601cc8a987e1112a1fdc322866d0f5e454428147af8dba045c0968da9080e0c1c18482c3053e450c72e450384ca39240398e511c56190484b8dfe8687022413d42659cb20d0c72b826500ce1eba1a1c0071cb2118c3d740c79ba2392c72c8e51000e116422f9113024206dc729808f082618743d588970f6e1efc1a184411fee015424e8da9016a031a132ce4b1cb23944132851f1cc2140c861c61b2281140e72c8e51000e09c46b1845f1ca6140c0e08dff218313f487a45038826396400384590c9209c46b191130cda140c2208ff700aa12746d48127011e1eac44b87b71cc61bd472d829f019d204e45488130769140e2818e508f5f09c46b1476d8f8e21f43d7450389f64502132ce4b1cb209c47158e590c9208ac728800708b2358c22f9113036e394c209861d204a1b74095808f0f561ec43d4889710ae22543df87ff0f860d0c22090f500aa36a4281835104ca0aec86091450609140e7158dff027639446b181b702fd0d0e26c84fd09f637fc72f817b8276430a003ce590686001c3b680811ba201ec6b180851c56021c724805f1c96432472b81b9024205ec04b835f0f561ec4730889710ae20943f488890bb218ec2818e5d1ca644142ed50c99c96048488a87b110ae1fa4444863f1063146c730476d810a01ec0438d6300be02046e88e491ca238ac0db835502f6392a2edc6470ed905ee11281210582025c4e1824c800f0d0c72c817b04f2001a1bbc3772052394a003ce590686358c2ed8e491caa19044188e4b00fa374402f812111121f8444a87a9000e024a828ce5d0ce2396a444c225220520c66b18e2b0362176c72a8e490c82103402f844f105a22543d48e4b1ac61f4609580968bc307d408843758c3a186c1ba8e528bb709bc0bdce5502f601e472486411ca201dc715840d00be176a0bdce511caa017c6b187d102f6395c0e685e11c9220c4715807d1ba2047c72a86411ac6103402f90c88bc3358c03f8dd1023e39546b187d102f6395c8808e5082f7394402f817b010601f47248dd12226071c320888882f7444c728805f1c5617840bd8e488bc306dc8aa417b9ca238ac0db9113081a017c00a802100fe374408f80910f5605ec44b88250bc205a2820c6190cea1bbc35945e186ee4472225c639098241420bdcdff027601fc6e8805f0f5222543e187b3103220dc3d588970f321034227817b0896178407980128fa3064c3e84889a1360b047254831881a20c23e8ce551c56358c728840d00be1f44866914a8fa338ac6b18e5100be4104724807f1ac6069c04b87ad11121f447258dd11ca207dc203821aa2ab02544e19152a083190482050cd80fe43328a9c355223d45460ee914f809602c28a6c7030e71452e7248831844a19041aa90c504a50d0e1a18d631cb220c423dc4150c8e11ec22b50f180e643c28a4c0ff006120c61a18d631cb209e44185147835237fa8a2c29f1cb544de2098440906339544189136a2871bbc72d483184e239247288073036638ac0e58e5721f21ef682b851f1cc103ee07d87bd1061450639f8e5e8133191404c513fa03e113a89bd1371ca944e639f8e60a26f09c489b91391c5544f61288307207340e43f051399c92190403982251ca2392c89c84831cae1d143a58e611cbe1c0c87c911f04a20d44161913b9f46397287cc64100e643e289cce512272075c72b87450e96398472f86450e06065439c51399ca2392c2038a1ca26f392432080731ca210342edc3550bb5435e44a87c28687435c1a1513586aa094a81ec41300aa40f2899c4c10d950dde27e84ff06ee394a898c34109fe1caa87dd0fb21590cde19d833707a943c687890d920af089482b512f8ce21a42896c34102d544a608b810ea24b04ec0bf50fb83ea4172873c4d30b25436e2f985f5006142ae206835f2156447c86cd0e71069433608f8dd0a0eb105430c805508e640f6259843e8ee712c425585928edb187489646798a42164a2eec641081a0d442edd0c5223d0dd62718e5e868739641ba8342884706540f443778c26397a1bac5dd0bb21db481e90ff1cae0ddc1ba8e61207a43fc72b826f0e8a39421bac5d90eda40f487f8e570bba0dd41bbce4900ca43ea1bad0750eda40f487f8e57039a025c86087ab112e209411586030eda40f432384151886310433684731ca6) (ReplayFast.packedGroup 6 0x394272cc22521a9253e3a48e5e90ff1cec72f48318c6a2222407c6090c5e1b8c32f40998132395a3fec12701251f4e72f851f0e76398233cc0070c664462220c7431cc1076600386dd0dca1b8c8638e5a81330264715851d000e195c14280991c5607646b18e550cf21224220854f037637fc02c900a8883019c220467980ce001c2328633081a076433c844f105a22543d481bb1bfe04ac04980330076443c7294679800e11940ec89d28133358c0d8809888e3170429a40999ac6018c003809908b219e42388e530816182401d80950f561ecc44b8819104a21cc212849d1062001c2388e530c121164318865f0e761b7437286e31cc6397c72d8e5d0fa318843ddc6750f631da43574679813211646b18063000e395420686332195115e3d9907f0cbd02666b180070cae09fc22b80988bb741fc3d9445780c61106003840d0c6611948654343800e119441688950f521f420bdc6e50cbd026685f8e54802304ec0d7817e800f39640088647082a001c22c809902f6358a04cce590022191c20a800708b202643dd40c79386023a04cc3430132019472c8011082a001c22c8c4318820d7c73084571cae11a40dc8e530c3a176c36e8e4b018e00540408441087e37442d4812105821ec4292c5250cf11ec625584a91b5242bc72d808f053e1ec418288570ffd1836323853388b23f6a1a1c3431c9513ce2798592868739640088647082a001c22c860d1cc20d0c72b85330f773e0c715453381320894032863f04a61f9c43e87c70fc222543d485328687026411280650c1a398431f82530022147471581b11cb2444c3f088950f52026403283428c1b004404c8065044a14a471584571cae031c0408dd1058209343f087e7112a21f43d487c701320194299c0110372031c0408dd10242023c002817e88af146c00840999cb200443238415000e116404c8e48873b01bc84b42658b52142a0d6c41502f701ec22b40c78022001c22c8fdd1cb102660438456802302646b1801104f23962008ce55002202646b180791c92190403a8dd100ee38ac02f840d1cb239448a987eb103220dc0bd8e57073a031a0bdc01100f2392403b8e2b002a009472a800708b2396422d8e530c3a14cc22040c7802202646b180771c56394472580751ba239640638e53013a027c85a81831cbe37fc1a58327035a048c4a740c7802202646b180791c9201dc7158e511caa190403a8dd100be103472c91530fd6206441b80c71cc211442608e5d2186001c22c8e59220a19b2063c01100be395404c8d6300ee38ac03c8e4922a61fac40c887f00ea374416086411cb2031c30c86671cb605ec26086710dc21b2a063c0110132358c02f8e5500ee38ac03c8e4922a61fac40c887f0fc6225c43180751ba20b04320822500460094206800708b2396433680c70dfe1c0c72f86130bc6398c37986f520a1031e36e86010cde44cc88340998022017c72a80071cb2118c22f8e571ca6444c0c18dff013218b432486430c8a392472e8e61044a392c16181c504a238ac3f0807d112a37443d4812104c9026672a800708be394c2318e57002239640c18dff2226017c04c826f1c96392432080c71cc20714715807d1ba2048444487e1112a1ea413240c78022017c0038e5508c6395c22f8e531cb2116430e866d0132392c1378e490c82009400a844109e210fc2d490ef1cbe008c20680c71cc5145e44b8876868704ac04740c7844a1b7424e861d18861bcc37a8e5d1cb60b0c338860d04a21f8c44b887710c61a442f1829f0dfe36a430084ab0a2e3d1a04cc0071caa118c72b801100be0d0c041807f018e38aa008ce55000e396400880991cae118c13c8d628f5f22543dd40999cb209e404c4503853e183c24f912e8133392c0038e591ac6019c22f91131ca6060c6ff80990c5a19243218e491cba089416182510fc222543d4812b04cb06ec04741c580ce06ac09d81c48133358c725812b1c96358c72c800708b2117c729861d04de392432082250cda060c6ff911300ce06ec04c4221a0720c120e2c35f212a447a04cc08f22161ec2008ce55002239640038e5708b6394c30e84590826118c6b1804f088239442818e511cae396404c8e5104ca392472b800708b6394c72c861d08b2392c3208073044a19b40e28dd1058209443f088950fee43320e2c00708b2396472b845b1ca618743368e511bfe071472584631ac6013c1328e49101e02c408b87af0ffa101c43e87d30a860882407c00708b2396472b845b1ca6187433686dd1ca2099472484631ac6013c725864100e602a4203880f025236a488380b70c8201cc11282c304a21f8444a87f706060a5406e480f9ca2392c20386dd22121ef6112913c8a67190403990971bfe140e28285328023004472a41838c3a43020bdcfa71cb9004672c817b0c36397c0088e510a3e44e20bdc2650686358c00881d71c923944725864100e60894206800708b239640bd8dd1058209443f587e11032225441b87f703064324336839d8c8639741bac4c108a1060e08b811d016201246d4417b84ca0d0c6b1801103ae39247288e4b000e116472c8c43188205ec09f804b22a2060c3f088950fee1ebc33685f30bea00c405f851909f2398c2e58560830701cc3de417b84ca0d0c6b1801103ae39247288e4b00e6001c22c8e591bfe147c730835720ae))) (q (q (ReplayFast.packedGroup 6 0x26413681d99c5639241bb806f0012001c31a82250132110422c84751ca618242128e4b084e426472e87eb0c9a20640ec44259c5639241bb806f0012109472b835106be398432890c0888301bc00484251cae026403d8fdb000e194484b4425813201bc00480070a36078473084250e76397c0d486791bfd109604c806f0012146c730835f03c2001c85087e710fa1f1c0bf8139027637fc02590e910fd0dde0038e51129e38ac7248e51000e01bc004851b088101a603487b082f301147c140698132002400381790a36398431883771cba01a472484271c950dde23c837580f603c63268fda80d311e403d8fd2801302640038e55001201a4230845d1cae394c85a87d280d3002472a8099000e01a472883751cae1d043a38e611cbe09b41b9870301e239221bace4b001201a4728870b1bfe05e40038e550c66103404c83751cc21cec7318e5f216a394c02283771c92109c8138e5d112a208c434842502f6197c24e8e5b0dba1f421bbc0690f310dd628f800880d30024008c0070e9a178472b4009802238ac8a38e4b0132012c7158011034e39540038c431882002422c846108ba196c32e8e571ca6104c85a84fd1cbe40a421e85610e921cec2f285e70c4612742de85a51ca2398472d826d0a2239242c984ab06ee36a2004ce2b1caa001c0048e49215639841ba86030c0e18240348e5f1ca6395c282870321621caa1bace55000e42ac7308633081a113c41a885710e21132004c09900120dd233cc4ff225900260038e550c661d3472b8679001205e400387490e8605ec72f8e611cc6396c27f83428cf319e472a4799a15a3942362c623207917762008f8086b30c7c0b641798132001c30386091cbe42d472940119caa026400380111cae11843a687410e8e39447308e5f04da1c0c72485dd01e100460088e550132001c6218c4103ba01a41ac845908ba19747298413216a13f48148ffd1cbe15842f285e70c4612740bc85a50e921cec2de8e5b1c56394473085110b2612ac6d4826d1c92392c1bbc0070c66103414f812906ee1f8c3f587e1112e206444a8877106e1fdc3488451060a1b1415d86db1cb90dde00390a106a21e621acc01100d239541ac8e4906ee39443858e2b215639843df889510d2392c226c0070c66109c32f8e5d0dba192c871844d0f8720643f547bf800e18cc813470b813207740258007027e43a43e94377800e18cc20687431cc2147c71590c5213d0d6604c835906eb09b47284359802201a40038e550c661d243a18e5f1cc2398c27f8679106a215c43883431cb605ec72541798096402a0a8c499097501a604c80070c0618241bb4011800e39546ff8359216e392403484610e821d1c7308e5f0e0603c400384610c6610341a883731c560044419844e81e3001c7d18e5d1c960894319840d05864372034d0b71c920d6472a80071cae03c422c845d1ca6392c0038099216a397c731873b1cc237fc28f8e2b027601a41a8817880d3001c31987990fc61fac3f38897103221f43df88370f8e37fc09d809903c2001c3198069074e0c7c3858e5d06ea37440968da9007a05421bac40d06e91c2e85a8fa30bd21c2c814834d0a9a0f9c3c640698132013c0f080b100ea01a46e84799844a094415d82c31cba19be32590df1f4505e684a90a081e3395c85b8e491bfe39540bc8e2b000e18cc20690ab1c9639840788e5f0c0e109c72e864b089a20643f590e30dba21ba226c0070c66076643981d881e342ac730813b000e18cc04c90b50e06394c304804501e20d4489d8427844a1132078c0070c1242ac7308633081a428407887e321ca225c72d88250c42398c21384d921f905e66ff8e57000e05e43e9444d85861b8c81d41798132392c72b8225000e18cc20690b51ca61824022844f105e20d444b885710c6209443884270cbe13643728e631cb619bc31087690dfe1c92078c225000e18cc206809910d621a444b88950f321f0c3f0882d002605e412a844d01e20aec88d80751ba142de1ac90ad84da0262838c0bf021d0d661ac87b0929f1d3472b43599ca2001c72a809906b2117472990b5129d0d661ac8e2b1ca2001c2f0c51f08810d667288dff1caa02642f08e4900f237fc09d80071caa18cc85c83591ba207dc8564359813237fc72885e11c92392c115813b000e18cc20689d308fe02b41ac45e1800e18cc20680992156427c3a48e610fc61fac72f8897103242d441288731ca6182402290e5084e396c26c83431cc50d6672986090bc20d64730907105be3974371886f8cbe44fc434435986b242da2f0c0070c120d4412f825710de21f43e385e102f121be003863310de07660ec865ea173026405780a91bfe04ec72880071caa18cc7258407217243ec6e88123135942e66d4812912d1211e44e88469f07102c30490b88f633e0c72b45018286164a27bc50109ed1a1611282c904a119be003840b0c1210942f1865f093a19bc36e86851cb618843d850c38816109a129c22504a5427e11286352269414636e878a9ac704640494379810608ac1bc90708133026472543438c4243f204cd0511ac60264003865704fe001c84b83431caa427c32a90c1800e1d1c8a68e5ea13f427c0034f839f06001a1a1c00708da10343198067089e07241a1509f86e2425e3a08e60a0ff00dc0e18094a0a3001c04c8f838e9a) (ReplayFast.packedGroup 6 0x2a8c2ea87870b761ccc55287830b42442a8bfca9d092616e41fb87330d7e1e0c45688af101a1e8c1b281f7099145be8b78a8ca2fb1afc7d8517b8b1212ea8bcc0d9026d45de7ce86e6a2eb0c348afc3e122bd45ce2aa85d4a283169c8a05171a1f61d3a8b7c20d12d145b62d1855b200545a68b49018a2d7134c0a4516987462a028a0c7872281459e3c385d4a2cb2a341088aa0a2c722647da51618b7203dc0fc515f865e201c44f8762a2bb1da4159515b84760d228acc4d10a59455e38b8750a2ab08ec15951538b7a15542e8514b8e6614dc3a85149892613228a3c897097545160548136a2871b047d851418d463efa89fc73321fa439289ec3930e664394389854121f944ee35280d9056d44e62cf8fb4a26b0d0435c4fb19f621e12899c5bf1ee1438e20290e2a23f210c261511d8b6e446e2499106a22b1b243c251138bde19b2885c8ab2213226c7da5101a2022ad2883c78510861322882c3c90565440e2cf87130ec544063648a68a1fb1d4487dc7a1115943ae40c88b089cb212427250e98b6e43961fc87330f05437e2de90dea1c7041443250df8a9a174286ec10505d143663d0889ea1ab02a409750d38ca206b2866c8191145432e24d8592a1930ac414786ae9c5b142c2838d6580b221ca6aec6210e4e17dc3574d5984ae0b8a038ce2d1aba01cc0388d589abb38b46b2806f1ab938b6031806500ce38b2863c6171f8925264aa894d01ee2522862c0610242023a860c1c11f1e1f5c04b4f5d80fa3d7285cc64104a142de7e28127207d42c605b80e4a15b01fc72b50ab8072049c81f903ca1431704100509f9cae0b7c0d08114a137049404b5099810203c284bc053026d36a62718da8a12b1b740894233864608ca806c62b2019423e3eb823886b3185c1ac506b852a04d4071505380a205ba821c055087940f63058fc4a07718ac02d84428efb02ec3be50358c66119401c867d8c16115a149c67d0525409e01d8094a04b17dc2f3872aa02f182c31786e31d9a3f126b1c03500c2358a806c05b226d115e22b80928a2b1454287859282ab055411c4ffd89fa1de226fc61709bd225602c88949cb318ec72c4ffb870a0e9a7f6c3251fd93fde0428fdc9feb185c8104fed8c2a08e27f2c4970cf112fe323834e82ab12fc0aa4fe18126270c128409180c2112c81a80909fa7075c80b4fb9a0423ee432f4fc780ea04b40eb80b09f8b00fc14d901a9f1f011419182389f1301bc1aa82529f0715dc2974f8187ca3e527bbc0d909713dbe0b18f589e8f06240a44ecd9fbe21ac32f45818b02173a746c0470c2e137c1918e7590561e7c11c4e6380e6190472c44df89be430a730c06b058218d43de4af98c862be272fc04d0569397630b901b1f76430a0bac175002511ee03d847a897f1f043ed4359808e430c11c84d906b112e625c857b097d396e35286f69caf0b7c3278fd089e713e427940fb80da112c16280fa9cab0c4c1a34e53829200c2728c5050885392e2f786ae9c931ebc07c444f8b4e113a715c06f213d37fe2d185089ba3169425a4da98c26430a621c3b70709310630e843e987f160c2e94af98de619b24a7c319029122a68759118913b169425b88978b06173a3cdc5bf03fd00f609d803d016a1e6a44ac5051edd224624c80c090ff30f461f85928f3b1e743f4487d90ea1824022886b104e430a418c06b106121de31a825090eb182432f4863a1b21efa3ccc8630f3121ce311843e90df3e9c809486785821ef2432c5bf1eb5218e41b87c304a1217e329906a90bb018c821485780ca426a213c635084d05ee302817a90ab3a3473a48538eb63d1a428c0611061140e3708502909f01cc8a948458e763b3241ec2231fe920ee3ab900c906b18748124235844608d2119c223046508e611182388853102c214483387123dda0fcc1ed03f109561128254849b08941264251844a0942127c225049d20be2028f8888a31034228417988ce05e23e9c85f0fa520b642f885c904b217c422481990be20f23d9c8190f651e7642b879c902b215c41a48079122201a339c89d0ce51e5644e8794876b22741da480b913a20ea3f0c8a90fc12006454880a8623225c18847b7912e1eda009c895002519ce43a86728bc7219c2f147eb90ca178a2bac8530ae91f8642785748fa721542ba479590a215d21dac81507690c46400831080271e54009479d8f3a004a3e8c7690c42434a225c06d08951f1e2a68af88f7f01cc88f434f882a0d3a3d8c229211d08de30882368f3301cc82940e783de039a3bec4171ff51dee3ab877a8ef3104c7fe477784523fb23bac4131fc91c362098ff68e1716947e2414983e20522340c7590e190a4e11682928937105c24d42498452092221ec4130879110e20984428cf31d6c340465b8eae1de22f0c7570eed113e3ab877483ff07bc0ff420583de08120fec1ef03f911363ab877c887f104c21f443b882610ea220c0871f8d10962098fe080d316b47c7401187920f0c1be40098e662592003c0071caa00240398e49013201a4136801086ef134429540118022394215cc1850061001e03480070a3a395a0ecc6dd0da1001e03480070e8214a473040698132076403c8e2b00d201c472a86551fb6001c1bb8e51013238ac03480711caa11e44a7406986ee02640ec8079001201a432a8532856b0ad41dd82b886ef)) (q (ReplayFast.packedGroup 6 0x183c8fc9020801f018c03381f303e23fac0f781a715ce003c0d28b7106de30040e08c9e96e3018c007826716e214740e081cd1811003e3708671172e003c60e4b718dc219c45d28c9b001f0a7c24f800e95cf30340e082671955214e033845915da2b9c4298ce695db11644298bac95cf1b8414f83050ff2145c2818cb910a719541a74457806616442c3857f0b1a2edc5cc8c4b024e1b8422b83050ff21ffc28b83830a0630ec02c8bed122a426c047845900ce214a48ac1f103de069c0e081ab186e305c1b781a48d2347dc348800690a70d3c43f44578c5a19543248c3d188a019c302846508ad176e2ed80928d231a4457683bd079e0adc8fd91f717c21b845db81f303de08dc3ec87fb188e214c08a8b7090a71a448fb8aed024e2edc0f981ef022a0ef41e782b70dff04bc4af469195da0ef41e782b723f647dc5f08bb70afe161c2c8858d10a600cc5cc8b6f0c22406c3ea86d70d222e74363c0651cb11a4633886e117321844019901b0fb221e43488fdf10d61f5486b9203176a192413791f9174a2e64111801b003a0ef41e580590c3a2e4c1a3860106461bfc48a8ae70d8e1e5a901c62f0cbe11ac232846d17522eb45d980590a3a11045c98b9706a2449603181ab22492bb61de83cf056e47ec8fb8be1176e2bb45cc8611009e1b8433880332406406a576c57f0b2247ec02784bd077a0f3c15b91f717c21b843388bb715da184411b92038fb221e48fc8690988f0b1408e830495db013c0f981ef1876127c57682c5014a042c5e54be1976e312c5dd8033046e1f741c18c47009e01645c38c0d0b22161c2bf858d03e607bc0dd90c5022a2f82623cbbb0b2215fc25e8c47199547de2bf859103e607c47f584bd077a0f3c15b8baf23ee07cc0f88feb197947de14f8c47893e29325dbcc4723ee2eda623c29b053e311a900d201058a0b0463952018b22161c2bf858d179a0b0c5f051ff83e607bc08a51fb990e33fc8fd829f175d3f860f981ef022a3edc15d81171fc147f64e18092a3f70ef41e782b723f547e68fc8baea3f707c40f988db91b2236c0184ecd9d9a20f28fcc49f197947de14e8b98a3eb045c7db51f383e607bc04b90c5022e04345c8483b8b560f9c41d51c38432470a34ec25707460a0a349c6930d3a18028f8c6230c42141a8f7c75b0cf6164a8f6c22d04560b8a8f5c217128d47a60cc819f0061198635085ad09a2153c21586610a0e3d2480251e789a2153c28451e584be09fa8f1c29105d1478620984170969477e2cc91aaa3bb1c743908600a3a30a2407791d0a3b7100c2e081a1040147662f885e50e55475e201818d03f947562e0818f03fd474e2e0818f0401474617791cf87fa1b247b351cd880606740fe46618cc2114c24251c992ce470e1078a32a3173ba46c5845f1df9406612b82e687ef0fdc80c51658cee126a7abc09d026928d61ff8f5687ef28d41fb9164a147428c1a342a787b60bb4153516f84b209ea175c3a304ba09ea173c2eb07860b9a153c289054d359635084b487ef472451a8d6507ed2cde1cb8391166d0046200825700220b928abc68b23953dce3c190fb1ee5108e34691a687ef45bc5468a4b07ee15542114f73872e455a211c3db07e22a748b38aa305f63d7c459881f08120e4454080a908450fde54683f107ee16ec7b988991eaa1e0c39785bd0aaa06548e185ce9ee72a345528a4b07b6440c8c543f794962a048c18a8d15020e4455283db22de22ac44d9103153e02a47b983f6a3930e948e451cb85f6469a8e4c3a3239228d28d7c5bd0aaa173a403c7150d1e46bc7bd8899113e204c40391aca3930e1c1fbca7115020c342aa83f71536471e2d2900296c31c5438b8b60a38b135c0a451c38af214ba7b9c55b1ee53d861ff8f6086c30c341b051c18b421d928dfc3410e4d205e399830d102e1e0a8dec297065546ee1b780831f99450e1789142a3731f1c54f51b78ea243ec3c14f579eae07e286fc5a321bd46d6252856d0b8d46ce12b82e4a363165c29d85c6a35f1a3c2d08766894f168425351ad87660a5c19651ab892612928d4c5bd0ba5469e1f991a58d7e3ec62db8fb0a34715ac27451a184c2420a8cfc3f308111a5634f86950c0146760518136a3370fcc3c14d659aca28d28bac71522e9464e7aa918d8b6643928c4c7330ea135966b28a8ca2830fa48a0516d8b4a173a8b4c0d523113d7e2dc83ff1ebd35968b4820d203245944b4916d0e1e15548c68a710e2a2a941f485a7228e1134054871703d62a7c6b284d10a0d46368b28555231a2a7c3899193154946662d385cea31b08348c68968a2db459480c855522d9465e324866ca3231b043c2518981a200c28b6c3f1203245948c48a7123222a741f2919522823dfc8b651958baa1e2c8c9c5a7200545b61f29141154a45b454f859f0ec622647aa90030f0a43942be857f0d922a042ee8a5ea32316e454e518f847609ea8c6c0a91ee546268b290192312462a8a3c0d90d5a451a2c1c5830975462e8b68a9ea313459480c855509b20c7c1068969203245a405481eb03d204fc8298136a30f02a40f551818c4644da7c6cf8d0ec545a68b49164a2ff0c3438c915ea2d340648b4918122fd461644c8f55230716ec8725181861a0e9453850d98b3e1d4486c8762a2ff0e948b4838722de02a4538917915360fde2aa83f722fe) (ReplayFast.packedGroup 6 0x7c42bf81f304523fac01884b700ae2dfc6658bfd0c5e2e2c32f8607199e1da43128241047a1c9c2fb86b6971700d4438838317592dfe20a8035171621c41c18b7f175b138428e8c249717203c43a86310a3634ca5c3c6dd15fe2c3420a803503e207cc33a86f10c9a2ddc3d58383104e21c462b82290c4a3fac5bf860119ae21d46d486311a0e1c0c6854b7f83e207cc114803100ae30125bbc0351ac6024c03280630a3a306422b8bc8961b0a6c81e90ab0fb2018403187fb060a0aec28e91ff1791176e2ed887495ff049c5d7467f80ce40d225ec0b5023a03ee26080fa8387321c00783cf03e20ef40f9867f03862dbc5bf86231fd60ac45bb9017170e19d43a38b89171a1da437886b086e319347eb41c3990e14dc00783cf03e20ef40f9874d0e8e1d0457f8feb056212f40e18bbf195e313c855901700ca01846978c7517ca0dc472b44bd9786314c855901700ca01846998c7908ae2f9a0e1c1f303e23fac20981c306862f1462b90ab202e01945d641c383e607c47f58505161a32d45e28c57038612f481e4b0d8a0a1c0c0f981f11fd6188c1de83cb0ed21c9c1a38b0d0dba1bc45c58bb5176e070e0f881ef034e06e40e18be906e606925dbd09b175d2ed6317838310e2197c305800697172eec6258c0d207a070c25e4b0d8c46104c0f881f30d621ad42fd8f8495ff15fc2c68c9b199e335c57f8cd28cff14dc007841b0e9a1d1c3a0867f0afe16345bd8b89171a2e2c57fc62106861c0c3b491bf0a1119fe0078c870e821d1c3a68537007619fc5da8823104e1b5c80f886b101e2c3443a86dd176e2bfc5f08bf119d52bfe57f864d0ca234ca5dbc06504a20bdc0494b0d990e003c3a6867f176a209c435880f0e821d1c20d85370afe163431686330c6a2c3428391f10a122fc457f8bb71a6634dc65587030ed246fa5f8c5870b1a33bc632870310bd2c360078c17161a2bfc5dbc6f11a7e14a45db467f80761d043a386090f560e0c41388712186203c26c8c1717e218b43198635161a105433f86f11a7e2eb469d467f8076182486184d9161a105433f4bf1870621c4407803b0c121eac41390c309b2305c3d4901f10ea2f8436e8bf11619305e6998d37068634ba5f8c64d0cea10541c18871101e1ea436b87ab104e182433f806520aa09425f0c06722312bfe29b85870b1a07cc57f8c790a5e34cc5e1909f1ac62f9a57fc5291fae2eec57f8c2a976f30c457f8bc4976b00ec304841b02f2430c86784d9176a2e940e4909a976b2f84093909b0126069c5da806518ea44b45f84bb597c2049c0498067213606e40d381f103e608ac1338bb7180201745da4bb783de2eda5f0cb93177e0d040b581a703a202540318b96976f46ec0b5834118592ed620a80308f7700ec0e6909b23e519fe01d867f2042430c24e84d90f763f5c69747bb8c422eb469987bb1a7d2eb63108703068634dc63e8b718cea4112586ccef19e60d0c6754aff8372426a57ac3710e711f463b483cf077a1f4435c8ae784860ac2429c3510f7d1ffe0f881f321b51f5e2f786b68ed708f435946ff8c321bbc336400f801e321a285c7d7011d003e0078cfe89c3018c0d5808e801f0ef41e782b723f6003c5c08baf053e04a4052895e801f003c5d742378c823f82007c00f024e0a7c04491fb077a0f3c15b823723f233ec02d86e5000e40f43ec87fb060a0aec8ff86fe846f16442bf84bb024e0a7c04483bd079e0adc11b44bd8fba0e0c84d4237826e262a007c29f001e47ec01983bd079e0adc1e58237046218443b584bd00ce42dc22f8cbd1a0e01641a68c050652291225ec76b0c86049c14f808900660ef41e782b709c211644af8131213212f43798cf289c318447e287dd07061f643dc8127053e42dc6b1800b019247e45ed8cdb08e6426225ec57f077a11343088fc50fba20a414f8033079e0adc67584e10b2215fc41a84bd1972127c2148713161913866758231077a15fc1e5858d19be11a465c8059069a3004285832909c22bda3b5c6111f8a1f643dc8127053e00cc3b580c9001642dc22c861b15f2343a3d6ccdb08c633da3b5c611006647e402c876b08b211cc85b806719b51dae24e86111f8a1f741c1870d09f6301467b81c3213643142318bdb2132336a11bc29f077a0f3c15b81f103e6001c7f5857f0b2212f411b46918ed6024a22bc1f303de0b7c08a4237a3f22932007c3cf078a1a4417482bb23f60ef415b81f303de003c3d6803308ae1b8411b8b6f009e01345d48bb71732183c182901b0a2f3f7c3fc42378dc20a7c18287f90a2e3f7c28182370ffe016c0278b768fff2dfc0268c3a88af16442bf8bbb170e0a7c02784bd1996127c052898a801f0f3c1e2869105ca0ba415d91fb0066003c5db84570c22406c3ec87fb0ffe0c143708d028fff0f3c1e291f505d1003e1e783c50d220b9417491fb077a0adc2c881f10afe07cc0f78feb097a003c3d6c1170219003e02b81f303e23fac15d803303de003c42986e10f5a2b9c14f83050ff21ffc28b83830a06023c5fe81a70356070460e8c9b15db0dbc84e4ae79752117c57647ad8dc207cc0f88feb01261eac3d688270ff62b9a429cbbb19960a7c24f824104ae099c57a8aff071a32aa007c1f303e23fac0058853001e025c3d587ad104e1edc3fd8b71177643d46654b718dc22b9e182829f1752)))) (q (q (q (ReplayFast.packedGroup 6 0x4e0098cdb19f6306401a8bae9833003c319846500be0c8c8194c17a03e4462604c60920412fe633a86f10da52fc65e5844b18952f9e2609036975318ec72c825105922f42009c00f010e0204042805f002a0c8c6438ba917b611640448cff19f62c342368c25175e31a48c08cf7006a02d416084fd002630143d484e09753017c0438b97810a02045ed8c25175e31a45cb8035016a0b045d44b97812e358c5cb44bd897a316a3c4c5cf0f112dbe02c8b6e972f06c45cb4be5832a079a5efc8eb0422240211bc1ef238608da5e4c12d001d2f1600a8049001d2f0e832894682eb07c40f98174975b07c40f985f90bf600c20aac615065205525d4c0130f51217631f885c97431b6480d4b9d879e0ef40f980df01c6014c15947af80a203722efc1f103e608ac043803082ef185c023903f203503e62c8857f03e6038c06e80550969004e11287af0dae094412680f90bbe05dc0094b998ffe3f6a5c8c01502291816302865e96ef01fc08a423783de2ddc0f782369713321c6818e5918d12e1e0f7813702212dfe47388c3042e23f25bbc95d042225c25b7c1f121d92bfe81e89b18a2e0c1246dc6e1117f0b0c1108e588a17040c36a4323801e0c8c5d0812502362de403a8bd0864704ac094812316de01d45c84237a39226c20b2c23702ca11742338cde846f32e46628461198105960b28ce282eb17ac2f6803082cb116c689400f82ca05d4007827119f5003e0b28175045608dc65e8609175e003c28586750b2215fc25b8c87079e07c41de81f304da09a415888bd000e3f147ef886b064600c420a85eb19b61acc22e86330dba21d2191c00719460ef41e5804b180a0d1c1918a448a1705940ba822b046e321c285826d04d22ebc65e8d0319f6328c003901708ce117467b8cdb0a361d0c68548bd975e0a6c003450b82ea09c40b2423783e207cc209804f006108ce1e783c516fd05d60b281f103e608cc66d841502ea08a4026803082eb142c5d78c871f6e2f6c08e817484672ebc6438129046e08ca3ddc50d09c623ea11bc16503e207cc2858feb197a07bc11b450b975e059464383cf03e20ef40f982b1000e0a6c05288da846f09dc0568cfb08ba0fda119cfb702eb31a45d78165190e0f3c0f883bd078a07cc1718bdb058222fc45e8031009a0ac4003829b1309059664383cf078a07cc0f781651702336c57f82371a0605d41728c69022a0b0c0988bdb098226720bacb8102ca336c0338b87190e2bfc5d7817519f607c40f9822b0f76001c14d826f194608cc2858031082632f422f8b768a17019c5c4805908be32f2119cca3180a2e74285823297130a6c04990b70f56185c7ef8cbd04662eb23ddc17504d633ea11bcb89001e19d40ba816519f61bbc32186d51702336c0338b87079e0f143dd82e3046e31a23ddc00f02ea33ec1e783bd0f7609ac15847bb8dde186482087bb20392e260ba8cfb001e11643e84b8783e207cc3b58feb13652e1632190f696f70e9413d47d18c321bbc80947bb8826190c0f881f3045600c4217866c82cb05d467d8b8704de18340b2447799ee11a465e4165801e059437a8d0e82cb321c5bd8aff1fce2e1c0b28bc5196a11dc0e3809688ef1eac7ef8cd7218e09ac62b416596f63f7423b85910afe3f9c25b81f303e210545c3822b006200cc643800f0b1a2e145d28ba917661eec3d58827219e2efc3b487d11aba05942844b8596f63f7423b8fe7170e321c65e8ca319ee1eec3d58fdf218e09ac0034b7b9fba11dc2c8857f1fce12dc0078b87079e0ef45bd8b8517322e343a58b8904d61da45dbc2b10d692ed660481cd17f12e6637a8b8c970f2e045d78b870c1a2e625d6c05918092e7660281c11945031e03280c71cb12e666438aff170e003c30c84150b220f3c0f883bd0afe07cc5cc84b7173a19d437786b3056208a47ec4b9d806a31a403280930f521b5c72c8d0297333f9c5c3c17519f512f65ce8c7318ca12f45e64b7f85ca47fa4d9c03500762ea24cbc407196926264cb89a113120bc44d949a185da0bd44c84997930a268417d899696ef185c85b49778c32444c35948bb8db239623b5c039006a2e620e1c619202505d65c083bd079e07cc0f881c3161a3fac158876b08b2321c0f7846d08ca2bfc67b8baf215e001c66d8223053640f484c87d50fba04c45ed851d070622ec4bb80b500c230940ba90c48ed7070c0f881f30ed63fac586cb8108d632f23b5c1c3190e2e040f881f308da11ac2328aff197a33dc5d790af1a06001c66d84130dc60a6c81e87d90fba1fec1c18305058631a4115851d0062309402c867f89c230120e1cbaf0cae07c40f981ef0cfe3fac0e185db89120fda0e1c5910afe07cc0f8867f1fd612dc00786250452176c20a8031038619d43b541c38cfe321c5c08aff038607cc0f88feb19ee340c65e86e316fd19fe6438b8115fe070c33f8bad000e40f480b8b870fba0e0c5bb8d028cff019c85580068bb7321c5c086dd15fe2ebc58685db175a19fc0034bad8cae16442c3857f0b1a21fc855901700ca01840318ce718ca2f646108e5706de0a125c5ccb90cfe30ea2edcaff03e207cc7f58cbd006a336c31980670bb52c360e18b0d19ed2e1e855901700ca018468b8c6d08ae2f7a586cc8717022ebc57f86dd161a001c32b800f190e2e045d78b870df61b7457f84150b22) (ReplayFast.packedGroup 6 0x12f60488459082a00cc2ef8c87079e07c41e281f3097a020484c8c691a0600c417282c311b912f667f84150066177c00983cf078a0b8c3b5809108b233fc36280130a0a3fdc25e4505807632f225ec4150066177c6438c691a06031c225c1b118490246225809119b505de1e783c516e9024625e8033002633fc20a85df20ea21442828fb7022e1a4465e84150bbe07cc0f880310452024401d80930f56209c7f085d920421274072829502ee001a048c09118c11a460328c688a0b105401985df0a0a01940308bcc8a0b0f1420a80330bbe0f3c1718c8710a22eb425e801319fe41d432391210d2102460f98c330a0a02440bb4851897a004c67f9075082a00cc2ef8c87079e0f1402f808105c61a443b5c64722451a465768cbd171200ec8fe45059866318401c86911fe912f62258c870066003c191805f004a336c2ef8b96889700cc00981f1089600d401b84bd13661dac5c9818304ea2ecc5d2850502de0d144284505802612f42258035006e2e4c4d9818317661dac13a8ba50a0a21463a58bbe897b112c01c800719fe00cc225803b03e60ab460e444b90fe12f40338c8710a221f457680930f52407c5ed844b1a0521f60f7807f20ba045c03380930f52407c68186392231214603383cf078a07bc172887d0222045c428487d97b621f4634487f8026190c586467d8d5a037225eccff00262e14033832301261ea480f86d7190e004c5c384bd0cfa176431c8bbb216e09ac5f8467da06e340c2608bda89bf18e43208c72897b111425e92012171025e8108fbb2035024624e8bca8067321c00a800f00a6014402a80330026025c43f8b8b09be2ed41378bd900ce245433e81c1012202545f687a9203e2fc2048cccb17ae0484048467d802a003c0288033181a19f45e3863917cd24566558bd30c7224525f6c5db0382429c3ee4bd99972300461e8bd9193e185c09090c0976b0054007808900aa025c26f8bb503de121c1fb4bb58026025c43f84df002a003c029805100aa07bc7db80d501ae2ed433583f6976b192467f86190d661ad42fb866d04de0ef41e58347209a2ed25f4c211138d2ed61de857f0cb6479c3954b8b802621fc3248b0da1ee33fa43fc87f012e33fc0098b85002a003c02a8c6118ca117c0198c73046618e45e6891582422f9a43fc09719fe004c26f8b8510fd1e66320879890ff092c019801504662f6c43ec06504960484428c0930f52183636b8b8889bf0054007805508ef32f422f8cda812f00540078013012e43fc0288055197a301402a847700ca014c019860d0f56209c00384df19ed183683f8cf68bb7185c7c740fb92c6053c4a3409780260054007809718d2014402980fb00aa09bc65e8c05000e328c7468cf681f7005487f4097802a1834009c08919fe004c04b84590d8a2c3467d4097812e33ea04cc22900a600c204bc013011233fc0f98097006600ec01c8098812f03ec00980970bb6214420a85df00aa32f22edc05f010e176a04bc0fb012e21f402f85db8102321c2ed8c6890fb025c428cc6900ca321c31a8fe10bb72f6c09091fd10a1115e0908092812f03ec20a8013010e177c0288097022e176c09084571f6e2f1a2edc117010e3edc08f8bd088af115c08b84150bbe014c04386091a06245431786e310d621c443e8fdf0706176c04a8fb710fd115e0438457190e2bb60908bda8cfb2fd40908bc6812f004c07d84150bbe014460280fb082a177c009805100a6182433e8087011233fc04b87ab104e3f7c5c5891508ae001c835883c922b340c4078c86812f06ec04b487f80c22f6a33ec01503de21ac43888271fbe0e0c8618093012e018c0d385db17d22bb428e8bb48bb724540a7823881f7004c0448cff03de03ec643867d006600ec01c803710fe12cc2ed487f83e603941568c3b17da188c362844309fa123204ccc1901ca0ab404c467d811233fc0f9887f17fa045c06f80dd17160a54156882b0cfa02625fecc3119b52e2e24e8c1690ff33fc33a801510fe2e2c24e80d717fa209c60bcc09183121fe02980150b22161c2bf858d052a03545fe8fdf107a21fc0958c3097fb2ff43d5812b01252ff60f981ef00ce01940308c6517b20b7c0854b8b80a6014402a81ef01c6045c5c587ab0126025c033806500c6069c65c8c01187a3194610860921822bb464f4b8b99fe3f7c60b8bfd171630ec36e860b04721acc1948621199d305e7ef882719fe182486184d91862300461e8da9047233ac18f814f0c42025c39586b307061c0c36e887119de18c443a467d8f3e20f207dc01301f6321c08b8cdb1a0618cc67f86e30cfa306482f80e30066015402982951876182c766467d8c66019c4078c1710d103ee00981f103de30ac1158c8701f630c4673862f0dc619f4407860910d621c441383832186024c04b84d900be018c0d38c21034a0dbc64f81c121e6300233eccff03e207cc65c841300aa00c4616805f0cf930c6033863320652f2e14a80e481f708ac67f81f103e600cc001803b007230c461680fb179601fc0188413197930b62c885870afe16340f9887f185a32e2618c1f3199630b46254bcb83e62f5c6168bca985730ac6434c2d89660ab40724c2b98d2004c681806519fe07cc3718e59084e22fc3f48609052a0e0c0498033183b039460cc4b319792e1e00783cf078a01fc1728089170d)) (q (ReplayFast.packedGroup 6 0xf2419c82b298a70fd47b54c4f8be617e43684c4b87ca1c8435485e0988f1ccc76e4c4588ba360261ec31306f52e2e5c582b098771c941a44c3780ee0692619c6630c0130c602480b0985b191439c44f78cba1bb2252c4910949091612284f69857012c1a54c25867a0ac2610c1730709307614782b298330f241a64c1787ba1d8a606c28b07ce1a8c226833f056530161ed8a52858f0b1c3c04c01831e079a5fec16306952fe611d82b497cb0e845f24bf58d4a0ad25f8c241068d2fb612b860c97cf057c1a341598b6e44520a9c07500fa0792002c159000a054a5d9c22f17652f6e24f8eb48b0715dc2c14bd98d4a4182166c35d05992f5e35d86f68573062c15c4bd38aa22ae2163c3b3058e0d8a5e8c1f1062a3df25ddc55703d104260848bba979b090c0af834a97971c4c2a090d897930e445444bc79eb602dc5c44bc587360e4450d4b0d8cd62c325dfc39115a92eee083803096171a2c5854bb58b422aaa5d9c31500612ebe2d4842b1366141a5d6c0bf016e12da5d4c055091d2c6e1f78b1a974b08ec13f4b1b87da2c6a5ccc31707a92e5e209841509092e4e1ea8f97051e18025bcc3e516f12e2e146810e971308047ad807d021d2e1e02a8442970b14147be4b7985660cd41ea4b0d84ae02bc1414aed88060f524d9c5890969268634491c0933b0a4433f499985160aca4cbc6cd0d9e18024cac3fd22850d6622e83588c0b18d4302497f87be46b2491c5a7228d24561fe9190917b0bcc4d042eb813e0baa454c1031ead22262db91d090ff08648f544e1806e138243ec3e522b521de0238e5c862301ac4444227844e0c42377c5bb0ddd21460238ff4905f192c5fc47d180e642e2365c3dd1ef518e626086e10c720b1433886ca8f633cec39d87430e823b3a3d6c1ef105d1146312845082cb189c0b245df882a177a3ccc05b0f611dae2df855b0ba11bfe2d9917c8ddf0ffc3c146ab84ae420a1aecf550f0a1e042b7835d10251a6e1e183b705651a4617a90228cff10046ac460d831a100c1bd45d99eb60fda282c3c90772455227bc3e5220a0d2226fc3dd220512f61e183b70d4a0ada257c05909ee460223fc6ad0ef511e611d828488a3014c156824886d312a4257859286b300ec3198359012a1ea41b3d01f17c10d66319803b0c12150445490c286470da41d78366846f019443b4177904e3f7c1ac416580b2394204cc1f103e60262098c621224d028618f86b8812343bc7ed403380fa0452009c01300662e0202fc075179100ce67f803300be024404e8459178a003c3ff86c51fb6336c65e845b19ed024602f81ef015a0fda02fc091001e2f1467f860d00be116482f84b303e6037414a849d197a025c00340918142017e019805f001e01ec2c3858d00ee14b202fcbc5006633fc0f980dd0c1a1b1414a80910ffe017c03d8079000e04c40b28643097904c60f980dd052a417c24e80971979024667f8bc503e61b1401981f10b0e15fc11b809102ee105401885cf026105de82f8cff03e6037414a849d0c1a00cc0b28505188a331404bc617012d02465e2905f19fe07cc06e869b052a024402f807900ea05dc25e423799fe2f14048905f03e60374355866c826308dc47e403388a200cc03d8479178a2e6201ec0b103c209f2019c013170200cc0988cff03de00f400786c507ee336c22e8cbc807b336c03a8bdb026200cc64383c500f20f3c03a82e300ee017c5e28cff03e607bc01e847f013a0c8c36280dd01be183465e8295093a137a01ec40d19fe117465e8c69184a188c81486c5044a20c427e8baf0fc600f4602447f813a25fc4cc4033806633ea098c03308a211fc5e28cfb0bb202b4098460d83e61832098ccff03e604c4306c2ad01b917660988459015a14160f980df093a037414a8cbd09bf182404b8006846701cc3cc4097808e025a098c0a1001d00ce009803309062e02019ccff0c3200cc8cb803319fe1864809803319fe186400983cf078a0b94098823308a201d490084df0a0a027419183cf077a261413b82b08a0b0c8c14a809d1311137e119801508a207cc26f8295013a037226fccff0466005402f84510d8a027425eccff03e603741568007197a0f2c30687d488a3004c5c043cb808e185c80d42338026003c1198049170108ce67f80330c3208ca098cb79190a316c26f8131001e0124119c7ff0cd904c66428073192201d45e88ba909821fa440a8450806733fc37786f5002600cc0988c8704660f3c1e282e5001e07c40f98b812402012413c89971242248c018413184e22e32019ccff002600540198091013a2e02048c1f301ba1a9406f403399fe004c1918b810dea027413c8967132e3262009ccff079e07c41e281f30112004c0198c87012211641e58505045619242ec8d0308ee104c3628031064601fc1748131097a0b145ed45d988b21bfa282ccff0026024422c87d101220f2c3d68c69190e340c1618cff01220f2c68183cf078a0b9422c8013011211dc3628183001e0c8c02f84bd026201f45c487e90706141401a80371725141633f8c24897b07bc088899d17b6130466d43cb990e00cc0098cff079e0f1420a85df097a003c042808105c61dac9008c69011204c41e283cf05c60c8c1e5850506f626546128355194514160448131064609d482388bd130912f664384bd022e04845ed80811f6d) (ReplayFast.packedGroup 6 0xc8645588ad11661e8440f875108120c845a6471fa18212e47a485890932401428680690f5d1a9e353871f089947ce2e191f18f2211fa8e8c3ff03f12c361d18b0c86b3019c1ac42d987460b625dac59b176905661fe81588ed7168c3b54f73879e004c34183bd056d3a9e01c8006900f0f8c403435d87f20d7240bc3f9102d3a2e1f98f729cdb0fe458b4d5d83e235726fac8d70416231a122c61b0489376e8e880e49bab39b46ea8df50586376a736ce8b1d4e39b28f5c3e30ec547460138168a393170c5ef50a7a14e239a8e0c01f002a03928dfc53b14750c560ad831497bf2f7c46b51238c3a448a485c8fb0e26242a8ddce931ad2117c74a4d838c4e110a08ec119024204746a14d718caa18025c3c4b3170d35be6b7845d1ae135ee7708d7b1b06365a8d6c3e7089946862d9919aa3231cfc74f40e1804e00640705183828605a2890c229224145f62ae848ca2c740ec244515b8b3625d28a3c59912d5450e2358ee695db07bc576512d8d46332a893c4190bfa17cc39c852aa1db0b0c876512380aa44da5e6c3e504862f3419c83469e1310642fe85f31deb1ce429a4ee19dc23bd422f8f08a24308b41594d8388ba360a770c46508d63b8288dd00d0971328e6519078a22b1a0c009431589ae0c52889d11314920bcc521511385f20bbc52e51078a86297a882c195187943fe14e829b1b7943de212843b0ef2189c1a550f58cc63f42868c62121a21ada636c5ad218231b425d50ef82e614b2876c63b0f79436e30e9136a1b316642cb8aa886730f9419c50d787ce477422650c18b5a12d285cc3790a553b3e1d281631d9d422e114908a80bb090402e50b797e203927a3c0d700610c5618a8f468faf17943eb50af8b36166455750ab951a08644b44b9387ca2e4a853c21111a52f6e5ed8ec2a1470f040a4509f815a04d2845c22b04f5420e0728136a0ff3bec78784651b1141d6547906b842228da5f4cbe920d628cc5f4c21717d141ae10589d0a0ab188c21d4b878c462e1a826c3e52145411e1ed83dd14ad394e0ed81d51ca521fe2e1887f1ffe259a820c07d00fe30f281fd1c312ce08444ae4adb8b36166456d503780f604d2745c2c505823a2a753c2c91d4d40d62f885e50e4930ee114822f187540ce03a807f16f708ec5bd4c3b8bfe17b461d4e4d9136129a6d7cdaf05423932810c3ed06c540762a3853b1445405632b86f6a0270e444a849ab872626aa7fac021002a05ba7f5c0a90269133e39784cf0a693cee7cd876496271c3c5894d17861a3cea639c6b916863aba5a6c2970769176e7dd85da968f18a43934b4396862d345a34b438e2a2d0a085c10b18e52cfe68b8edd167d3fa680a8d43025235a264dc0171935042e013802102153f9e1d28241014e09ea5b2c5b701de2d927dbca951f6e2afa7f0c5ab1f7d3f5e0f68a3c99ef33dc4554fc981d2475a2b7c56f22c53ede17f8ea285b3061c16c4fa1952a083451e4f978b6e1afc88d4f8f87ba0e2489c89b5936a408a7b1cc5321f61d4a167cf63059d3e160c9807503d13df62e090ba96871c4c5a14f7b859239c27b5c3d9065d3d5e1ee87649e9b185480d456f87c205f67aa817d0ade4392384c6510e1134ce2f28d329e770a241ef83b496db16847da4b658d924522589c14b065d2c2e7d9867520d91d863b08b65162a1a345b647618ec21a2458547618ec22c4a23fc3e908fd3b7668b839b1425358e35d8d629d9f15747a64e8d87d20f5272ec2570746183272bc23f05693946313872a9867199c6194b69804e00840874b4d8e2e2da259ccb4d16722cfa5a6c397071a2d326d4c30d0659358e12b84011f5d32d620285f50bf61b4465a4d5d8eb20c741ea4d59804e006406f42c7804e037a0c0c7190b3e053c8af417d861a0b1a006c181001a05f269fc23d014e0a1269dc229045609f2699c5e70db5036e11e80db05692f5e32b8bd69a5f012406f42c78e660b1a3cec40d0f39345e1cb83991449344e323860096730e4459c456b880615aa685c70323b21ce2140c25f05011e76039879d0fa1340e681867e9a0f0b941d18d0387921aaa16cc3190d550a4e16c82928763098417142d386320f52167c2d307620b3a67dc61f056933de402832c835f0c3445588ad100a20343d0832f06ca06bc3a84cef8bca1c9a675d10b2305339e30d872699c731e43c84cdf87e63e92152c3db05492d6633186f696ab2d645aa8b4d0a8243a466dc73321f92fb61d28bec99a700540b44ccf803e00540704be784822f9a665c3e70e4616ac2264bc58e663e825b1cbc515291d863478b6288a7114c246429985321d82662c61f0c360d2a660c54f09a232f62158fc8997318843584cb5845a08ac1724caf85ae420a655c4d10a9e16a42158506833b06740cb803097db0c4c5f64b998eb22e62651c05100a60d2a5f8c05117e1327e2d48fe8993700540874293817a0a4a08ccd691bb204646d64c998e063eac3924c9189ae164a643c73317952bb61898aec990b0f8c8814c7d809605a263cc5ad0d421132166c3fd0fe60b3263ac66b050531ce03e81a487eb22ac62942c787ea3d5440082c710250a8e14482a298db01548454c698d820ff47b2891485a30ff436082d08ad717040d0820489d315ac42384e898cb135c2964c618f223efa62dc5b7220d315e03a807905c506460c891a08673))) (q (q (ReplayFast.packedGroup 6 0x33e2000c27304d209dc5fb86d7000232a46388c8d021630a42a78ce50a3a0d522a7c00104ee2fdc1348c7108eb407c7dd435584ee09a41398001191a11d420a8bf70dae32a4638810b18521d6c1e8858f07a616141e3857d045248241728d230c760b0c127835506ae1c2469343559a46331c68a8c8d0afa162c31286291a42349428384dd0dc21bdc598410b8eb601bc7c483551cb218b4126882f1a4500065fb86d704e609a43ad8c1b0002042c31a8c2700de3e2485982511cb232b465982bb21f105e610081108003000431a810a800309a41398bf71836000408581790a52407c36b8e5904a20aec3ad911910d905e65fb86d71cb2407c1398179195a48247dd8ca082f32fdc36b8e59203e415c69a92091f7633c2085c26918d5000642a852910aa0004134827317ee306c303886b104e1d6c085807302f2153c161886da1f233a22a7c07323fa101c58f81cb0a3e33820bcc3d1078e0b94325904f1976147c30490c319c213640bc90cf180633b40e787de821709a413991fd10aa00045fb8c1b0c0e21b43fd886b104e01343ad83d1078e08a4633806d179e042c15d82e50c96413c6318c09093a101c0ec8307060604a414a90a5173d042e0858c6700da2f3c8fe8077080e26b42a783f7127202c407e819c8a9f01b45e780ad23b60442085cc6700da2f3c8fe8585078e101c2a789ad143a02b40858bc712a526b62c283c7015e02a41fb89ad178f04a45e38b9e963f2c7c0578a0490ab09a4139885523fa482c901454f80ee069c0e581bd18de2fcc7e6854f127202c407e91e88a9f153c805520b80e61d0c67851fd994201cc62f4c9598d601cc66e485584d209cc64a851d23fa2152904c51d082a09dc3ad87590b0a15f4114864d0da2180431286fd240b173c83b51fd8a3a47f462e8cb2a3fb14741ab874d1a3532561348bf70dae32541278c6a992b09a41398bf718361d6c15d8c9518f60b0c69a8e2b8c9a1b6a64ac2730a3a31763a18741194d306e36b8c1b18b9322e6408743192d306e6408e2b18361d0c64b874d0a3e322a5fbc27304ee1d5c41191fd191a32043a48c950c521d0c64b874d191642d46418fc30c12136486184ff008a2fda8fec27704d209cc434860719f943e632586daa09f1d6c3ac8229082618ac3004b1984ee33f2417c2bb0db511d620a8c7119521d6c1e8858f0eb20f4c2c283c70afa0f34114862b08ea1c243008d2706fa19341ab82e51a460b0c58c46078eb6163c1e985850afa08a43038415105e18ac38491fc905f1d6c4178c5f193a18d44078875195a1b74827482f882a1d6c2c7875907a616142be8229105e1c24300864d21f21d0c66a50f9901e1d0c69a482f8c4a18a441786350e9231da417c17b0e9234b2303c75b0c0e4814903882f0576329487c8c63240621d432581d8a1f3337487c87d0a12b20547dd482fa40e20bc64e909510e9481e319863518cd20be3ad817b240e192c36986dd10ea33244178cd8a40f1d0c68652058eb61d6411484130c56180432591fca4071d0c63d51fda3fa48063a68741196547f68fe8ca7196642d439d8cb0a3fb1d248fe91ff8e86346a8fed0b50e8634e2303c607194233a440787490e9a32ec67690b519c1181e68286330dc6203c32f8607197e32943a68cf9216a3422119c2c3046547ee304860719a147e6320831123ef1b641e551f5853a406a8adc1231cc1451e00f849a9b570a746d549c5853a0f2c28bc517061110e631384389377451c4e2868f1375451e346868b13791be635286f8a18308041fb50a9807618cc85488749cb7396c783503980e60b0c72c90390605396e78c84451cb522fe03988bea09701d405847fd806a1ff27f2c06501253eee320904a9eb33aec22d8eb49cb73bcc22d8f0699a70c947774c6d800e3b1c1948e0a96b33e6c8cd4b4d8b7a4562447c5a90a0d1ebe0038f33064a3b2a3bbc02119a51c7e06c82b48d9f3eec21444398b4615347ac4437911e305a1ebc2fb08110cb61c484088643259c4b6832112e6456c8a3832d08fe257c17d8ea2865b25b419085c30f210c862cb896f22b6451c3508ccb12c60c84196895f07be259c1f98397207e0f5c459881f08120bb44b086cf16b10f5e8c683d6865b165c4b788b51172456c8a3832d0a8619844b4432da2b6451c4b383f30b2e25bc3508ccb12c60e5c034870f0ace0cb421b896102b21b244568c5b0f4203dc3a8895d0e660f5a21bc3e90d422662196d147064208c419686631cb50cb68ad914712ce0fcc2cb896f0d42332c4b1839707b201a438785630ace1aec3678c5b0f0a258445580f7100a2574196830d07af476c4b243218b2e25bc8ad91470d42332c4b188b5117216542b3871f086e10ac4b483210e36401427d854307ae0fa41478fe512ce1aec4cb839707e6316c4b082b31d2e3afc16082671cf90f5e8a3915b0d42165c4b78595117222d438f832109f610ac4b485431e22332c4af8799000e0a7474b43218f5e165c4b791470b2a456c45c88b50d421c7c2158969087210dc665896318f201a41eb877712be31b44b380070a860c8439989650ad640fa190c3f3072e15a42b1832123351ebe2cb896f228e16548ad88b9116a1a8438f842b12d210e421b8ccb12c615a42b18589092e40143008c7900d20ee41eb877712be1a044b380070e5e0e5c1f9919b0a86) (ReplayFast.packedGroup 6 0xaec20388690dba44a41844b7d853a0f2a5afc29d23f12d262df8592968f10148e94b3b9bea240259bc63b1f112c7e20a8efa96330a6c6e24af59dce11747874a359dc2118c23684691dc5249e22d84611af91d263a48926926b138c1948932925b119c6c249279b1210542098ee708be3bea468c4051eb5233620a84130cd6121243ac5a523c121c622c88698be617ac33647fd882a104c76f84671dfa14dc72d84590bd62be23a4c749082a104c3fe481588d631123fecd7908b636023a4c4690e911fae1f2823b18323e2a3efc3a122091ece7aa81588f57101410047a98d7e3c923cec5cb0b923e1a3a6c54711a11d2620a841308c63b7a3a3c4e308511c460248ba88bb7011430b85db08511c262f285ef0d65093e1ab82c3049d1b46203915a8cbf182c32f462b8c421da48444611853e236a28bc615064a101c28b82348c0b18448fa454f8b46173a27fc67520da1aba24ac047218511d669a8743195911462c2857d2409109e03288da87a71cec3a38d0d0a3633e21b3c75b20b10d663ad83d1078e1b44089864f05c5095632786da84671d643298af4844b1b243608b5e818f2e0c22f8cbe806f301c6358d05191200dc0dd812b018d07367ff887f12e107065c1846519b905ee3038cfc812b08943ce4093844a1c041af85e30f860952033c2c515e100060008cdd045208cc033862904ce09ac67e8b9f1949019e3ad8759082a35c2000c001170608cc1358cfd0466019c827865301261d243a687431a362c7c69c40938466019c827865304ce2e3c659406788ca18cc033823304ce0d9c04a8c81193a32c40bd82410476024c2138874812700ec4358871104e0e0c6048093093a045c0938121174e41e45ea409586ce02541ac81c11a3207340db8c2f0e86147c69c41cd88ca019c85486dd073a34f20e0c0670eb21d5c314817b068a070458c87ab104e1c9426c83d283830d640e081b718162fac28f8743182105ee3ac8757168d02561b38cd1012a069c0e681c1036e330c5ff8c1f09fe1f7a04ac36719a2320c232863300ce2f8441b88150f6621c404a909b02f600dc5d58cc917fe0d1422843678466099c1b3874919390d9e119826708ca11d443484650c660d9a23ac63310ea1d24213c6dd16f908ce1198c6a87eb114409b42bd8eb61b6a119c0011706153c15e87e90466119484a43d38c1211ac88842338a9e08cc114847507ea104c315875b0b1e0f4c2c2857d19ba3424384902e87eb08cc23a82bd0dae21a42a791fb07ea11ac65f43f58c6a197c36e80651912337421386051a0a0dc468042bd80ca153c15e845908ca32244188e59067f341466e909917b90af611987590eae23342a7833f19120af4438838307ea01942a7833f191221a480f8e59046e0aec66684951f7632ea24ac75b1c550fd601d812b1fc90af68fd80651cb218d41298351046e0aec302865f0dba125439d87110076102c11b82f7057a019472c863504a608947f287ab0706209c60483f522211c463ac8cd51f46333224ac1131a610fd638887eb092a19cc1fa44758eb21d5c466433f9912019472c8d050a9e413c03282330eb21d5c32589270f521ff468684750c0a1cec19f892d08a22d1c5e0492d8eb21d5c5a38d2c867f18ac3ad8757067e08ec6968bc109661ada23ac54f0466249c23a88688f5311d43d44927a09e192c32687590eae33c439d8ced119b0cfc5a346058dca18122a7c23304ea33f2119c23300020a0a119c2330cc6153a431cb3716920e3459d454f873a3442119c2290c3e2f1c5e789270a9e1d6c3ac904f0c0208cc66e48578b7628d2119c3c7079a32fc01d845f10c60df411983cd078e0df487888570cd61ccc49a4857873a31fa119c3d1078e325c63d864110ae19ac62782e51a6a0b0c11986bf1259215e33689350726215c6a082c30de634d2431ccbf08be1d643ab87390a3e06541a8886318de0734466866b0f1631fa431c8631f752f3e0008b82978f1d6c3ac84151a252e7e3a48d08963f18ac3ac8757163d2e3e3ab873b18ba32c427d9034924f249c64e904f171e32a43318b7d873a32da493c001050600045be8b9f1942117c62f83d1078e08a430f8c81124e198c332864305ca32b4161823316571afc59549279902317c3ad83d10eb20f1c3008bc705ca32b41618233124e1afc335892c978f313c3798cb6973f1d6c3ac8229082a2e3c654861f1a252e3e000865705052c7e27d8724963311ac813454f879a0f1c1bd80010b0a162c141810b0a9e191c29a4a1d99b2117c5c7454f84520f341e3837b00020a0c30f810b0eb61d6430085850b16105429a439d8eae1e2a085c7591859000613482730002116458c810b0a9e434c1ce4939927233e21cec39d0b0a162c296439d88b2146c50e900d0a36287427e90b5240e32943a48c77181e0e746174a1da40e0f341e3837b143a117460f8c63193a1d643ab87490e7233442f28725073a13fc5ff4a1da40e0f341e3837b0eb21d5c6508c6718460e7460187490e7233b42f289ad89fe1c9249cc467197d153e58c82730a9d21b681f8fa112e121565f489db105f28f41048a948217042c28e882e86ab48041aa482f84e6042c2948b1906aa042c139852924022c62085cb19000209cc417810b19b920be28f854e8c0f337422e8cbe8a9f34343a18ca486ab47fc653410b88c2)) (q (ReplayFast.packedGroup 6 0xb941598c891a0a00040038c6b1a020a7416186e115e22444085436787a20f1c28d82e519120f341e3851d070a0894635878906ce34323c4c51d184d0d9e11183671a091af601c885c86cf18fc037835f04a61f0c161891f123a2f1c39886030cce178c35e8b1c844b0004003410b8cce2f1a063c29d11b500de688810b003a3374000875b07a21d641df83c704f2089437986f50cc6199c17282b30c022e0c01b893d123224943648789192500de0638183006d089613c8cdd06ce08940638183006e2e0a112c3d1078e0b941128d0482173444085858b0b0a14aa112c22516562ca23c4c001189a0a7469543738dea1e22085c5850b16042c1b9852d19ba007408583730c8a1d6c3ac88cb04f2031c83b861d0a9a180400d9136919716141e390c091931ccc57e48c780021d641df8757079a186c4d68ce69173012c03b81cf016121d6268854d0a0d1e7600e82b7056602dc7ec43b1803a100414583130bba2f440f98f7317e200c482083b08cfb0f241dd83468c230a6c57f45fd804a294a2fcc01d01a63d1a2f9cdf91a9e06a46ad45eb803a18945b84099803a026400744778e7e3c9a20bcf111b72127c7734415a0ea2aaa209ca530d1a2afa012ca2b0422292200ec413120200942aa801c8827007449a91c8803b00744758213118d007600e88b8860704142028fca83a7101486e402f95ea2452015c5c117d5007648588ef143a240433e801d0be6242c2f5866d0f162f5200ec8cb1216009400e88ef005e00ac23b879c805f1e1c01285cb10ea045c2fc85eb082e104c18181ef0f3a0f1c1df83d10002219409682b1096e1adc37b827110ea10545d88d011912341464a861118d500ae20a841311e1007600e802b005e074c466914101c9074e2f585fd060616fc2e985a3182500be09b88750df609e413b85eb005e00742fe867d235215dc2d1872502d2074c1a588c91db519f633e83029217242c465ca1d12012326464839b073224c2464c8cb072e2322609c72503a63cca608c5b31229302e6ef8f7b1d59302629b85c6980f2bd48c64c039ff246c25f9c105213d2f7e22f8f0696930a8414d8e9a963f0004003829d1911242e2a9802491f70f445ef4477882a104c23b8b8091e3031c66e487597e6240447885a5189e21d437891a891e323ac47888fb17e6240401283030abe0fdc0548b4891f72fcc48085f90be6438c36d48f197e6240401285eb0bfa104c58f867d1172084c46388f10ab6157c485872511f623bc20e8eee97e72fcc6018a1d943a23aa601c5f30bf21b6c7f58105239126b64d683469693313c20a841316921bcc5ffcef31e0e117c6ca48d79afe235c6c34bf78c12011c7dc4bf3917208644754beb820a23425f0cf3b1ec1235e22e8d9a86070c0c46b46eb85fa1baa5efc00105652f5620a84131de63c1c22e8f22979f00041e883bf05652e3e1ee89a0969310542098b49231611745c6c4651af12d2620a84131dbe205477e4b3b815604d250ec217118d25162e3910910b524d620a85c1031e476c78445e187d21a8c2f048cd8b5a2332499c6a313311eee6b7846508d63aca3a6c7911f6d14161ee8f8c8833141443e41d383a6231c20c8901042e23aa20cc5a71215074e0e98f8708321d340f785d3167510662098cd70832141c68e84dd11f51d3620981d31f0e335c20a8cf303de1d340ee8b8d08be2f7c2af83f68e9b104c66b84190f76304a0e9c3cd077e00043a68933128a074c0008c590826336420c8c150a1a24d20e9c41519ea0f1c20981dd03a628742ab90c0928b0d340ef8348926724cc26c802f003a104c66c84e302d23052499c001077e0f34017801d16922514499816906992d262098cd9000231640238613077e0f3420c850d16920c7c1a48b8f08b239d424a4b8f91de105467a841319b2117450e82791a512d26017801d02cd25160008c59005e007418f832902da30523a6c41319b2106401285071a3e13744a2874d082a10642968195224d2bd67fc85c6919b105c2098d6486072bd44754025804a23341814af58412231a012c02515ea17cc2f5841508262e3c336467d8b4e1d5c20b84191691009684885a7003a105c209802b004a21d433e84b6804b42442d38757082e106401285bd0b250096012801d20be003a5d4ce830982374a5cfc11b023e35125cbcd49024a369a5c7c0ad090d2d260f78b4895eb2e5c18148719f36137a434c5bd0a590c0e18188ee8ffb0f0c1584749893a10a2181c869082a0c0c57a845b08ce3bf2181cb8f10d21d2420a801d005621c422d8277000e3a545cf83030796431c14a80dd1b6d0c0e22c874910d22e3c438845b04ee001c20a8e95082609c473d85f30bd61f643fd866d1cb61ff436e86f51e023bfc161829d06052e7e13c80a9082610547ac81cb119521c620a84131dbe10542098e5b082621c437a8eeb0de63bb436e87491d262e3c13b8271000e39e414e9038971f21a45c78af5082610543a482791eb2101c7494b8f90d2116c20a8b8f080e3a525c7c86908ce116c3a484151dfa09e475d4b1f9172083446b4af5882a104c76f84611dd121a62098ee708262c7c57a84590be617ac3368b1f10d23c442098af5082a1bd472d4869963e1d242098af504e239f4320807304f23afc13b80071d2e1164012802b053a2df45af87d50fb237a436b87fb04a2) (q (ReplayFast.packedGroup 6 0x1014087462f822e181c469462d973e2e5a307c0a92115181e473820d11691806053823d04f5049e3918f6e823b095c7f94119823204746a381271b4917ae4dd898b13221a244c945d985d20c9c171458b924e35da2b8c01f002a037a273c4a10ae2139a2c2c40510c9145e202810503f913f61769022896b186c7e1449589ae066429744578516115a23ac28b1f96115e1718f950bd60ac2228c5bf0f590f4e38a8397086d094e01c80651742094a030c061023e071c04743d1853e03221a9c0b700a2007203cc64b1f7e19d403c422780c2115a09ec13d06a6089c3e2817e86ef16f41bb43858b4a174a127c637049d0dce02a8b870886189c22643678cee02ec24d401d803a3d721acc01d17250d5600e90d6867f00745d9419d803a067215cc01d0571042600e8108864f00745b8425b803a1a5212ac01d132d08de00e91e882c300740b04225803a1982102c01d0d25070600e91dc82f700748b44179803a416a0bbc01d208905c600e900480f300740b84067803a1802018c01d006100de27e8ff080030004102400b9ef22a32000c03700f208dc2c283c706b201e412d800b00ce08dc2c283c72182095428f8c8b02f20c9c23a86e3000221ac1128fdf02f6405c5d3900f172a012c0bb910f175505ee0248fc682f316141e385d88003000432f8c390e86315203cc25b1a22002c03382370382195c85f817b216a32241ce86dd20ee01e40bc8117025a2ec40008ca5000e342414d851682f3013c2c283c71fa605e203cc04f00f2095437b91810d8a156c09980b084ab1d6c12a41c180ce42fc0e0425b84b600de0338657001600da12dcd11001608dc0338001077e16141e383cd00f20cfc83b835522a20d1c12d835983ae430212dc07900020f443ac83bf0162096c12b80490e72218c1588c39196632045d3829b11910d5687183f6867f007432b90bf02f60e74115875b0eb20cfc16f86f70c46096c300433fa17e0f1c32b817b216a32241ce86dd00020f441748bdd0de2048c65280071a120cfc28b4349809e10f2193c6310c5e34d215ec7b3113108de1028067001608dc3ac85850b16217c1aa4177827e073c0258176846f42fc10242339f361bba102c0670cae002c000827c819b434c296406799fa019c06641d9803a422c61940cd8eae344400580cd0217199c3c540cd803a00043ad875921161804324827a80cf33f40058d1100020efc1e680670692231c228406799fa34440058066812f0e6c5e54067873a019c00e86f50eb21d6c619800107a20efc159833f1225019e3ac8757063e339c228839d003a0c7c03381dd00961d6c3ac86630cce1804016816680cf00040338c3918a20c9c5f74067a05a0c941948bfa807b00040858c3517460a84647403780020a12005cc89006e34443ad8757012e08cc11b804f007a188c36288730d621274378826d17620004682800719fa31ac81e87d90f721f5436b829b007e396400580cc807b025c11b823307a216141e3803d00f201dc03a8c6b040a0b8c04e8bdd05820cfc577898501da2b1201ec03719fa344401b8097046608dc112826d08a2013c000803d18d6019c1e883c70c1607641718bdd05820cfc52141d9822e42d4027875b0b1e15f409684bb021610fc21e85e509fa0d643ec87fb057a0aec0ec830486b33f1411a8bc106522e52033c3d1078e1bdc1728cfd00ce0d9c096835880cf1bdc1b3833f1a0a019c5ee43678dca34021acc10b15e20b0c6824237812e00dc6888001046e0d641b3800719fa07041b9886b1fbe20f401c8b8286e7340466e86e50c66197a1b3c35904661d6c3ab86230d8a1ac435b86f119fa007411286dd00021d640e0891916121a4c13f862d04b6197c575886b0d923f7c81e8bbc86b3000419f86c5000e0a6c5d84237806e08da19fcb1f1a0108de85f83668217000411b810b189108de14e829b177108ce00083d1077e0ac436288fa812f00dc67e833f1a2200043ad8757000e32fc0238617012e341431786e3046608dc4078bf710d612744138fdf0d6e125411c862109b22d8468442378002001c04b8d05046632fc30b8047078e0f34303893908d6146c5c181e1046e08e418f826d0a3a3fea11bc001000e185c023875b0eb21d5c3ee882907a6342431087250d6e13643a442338dc600040038cbf008e0f441df8295056220f43ec8fdf0ff621ac4078607127211ac5c1804900f6078413680b118d6045c1618304812f32fc00080070eb61d5c3788359170611ac04b82950d6a2c2c65c849d0576342442888230dae08dc119409788d61bc40008007008e1d6c3ab8097107a12743ea84ff0d5e1b5c15d8621046e3424119c73b04650d661b9875b078e1d5c08983590bda47b47d986af21320a5424e8607012d0dce00083d10b1e0efc2be8757096e2eda1acc37306b2007402483cd0b1604b405b8e5301610dce03a835886cf000413f433f997e34041b3833f0c6218d4119cd0d046631aa1b3c03719f90cfe307857d0b1e12d400083d1077e0acc372836708ba11ac0038b1f1706011c41e87d50fb21b5c43c833f093e2ec48528bdd062209b4635433f963e44bc136833f062231aa1b3c001000e1b943078047053a3b3201bc26f006d042e14f8b9a806f34443ad83d1078e00dc085864721321bcc5ba410b86ce00041e883bf0b0a0f1c2be875706e6) (ReplayFast.packedGroup 6 0x419c431487590ea23a41ee84e511aa23e446284df23a644cc452840511ca207c46f839105e6408a43ac21311d121ae389902a90c7139446a485f8b6e103420786bf09851f8635f8c5a89cb154c2ea84e50f0e16ec206840f11ea24147af86bf223d139627288e88e7b169432f44e58b762424272873d0b2a197a3cac0ab03c91cf60f68411081e1f843ca88991156305c39e86ee8aeb03a409a44e592121f1c47c81ed0b7613922b2c40b08221c4c2cf902b09bd13be0a581e489cb167c2058411081e1c4c272857489d713ac2b284ee90bb217407780eb15bd217659780ed1599094e1af825290a308fc3338284909b213477c845f1e15213623584651dc91ece3648c5a8ddb1bb47ce8f608f3b0e441c9838d14211e262d3844c8bf743fc2fd419d833a08021ebc3db07ad1d262cd910b23191d1e14880c08dab0d2c13b81ea8da7337c35f91768d2b3e7c7d24261858201ac1264005800a09822ffc0050bfd0d4e002835280f3001403c43b1800a0ec22fcc0050f39153e00285f8803b001400e4355800a0d520cec00503390ae600282b882130014084425b800a096a12ac00504a908de002823682c300140b04225800a0892102c0050409070600281c082f700140bd4171800a05c2033c00500cd00c60028030845701bc886415580860552014c59b0a8616c44a2402387fa3d9a00dc55b0a9d001647380050da608ac00d88d9004600a434a88dd05da476c47183910d2a23743d984088da70fcc47346bd8b7e221a35bc2ed05120fbc0ac86c91ec91a2e34586b18b36220a353cef31e4611ac6ca469389a215342974681880a00b233fc23f133119d62d6844c8cc31bec33a86fc8cbf154c80141318ed204c2318c3192389183e302829d1361055609d815486d70dbc1b581488bff07c40bd8f7288eb0a2c33f426188020a2c17182610eae0fa423a817b05a707c4169447587d21d5c200828b1ee639dc23a45fb969236b2093c551024d011602287468beb118c49344958b8212522f6c5a310e90dde2d686a686cf16ec8e8435d895a0d9a0d7c38d035d09160af8bcc845f1864122422da3863e82114c3a517cd078618d8680803707841f48377003507861f4884c821b03645fa401b845a08bc00d802c800b0014473402d8eae3a32014c8510009008e1ed88d88037239c0f08023078a0edc42887570bf6006c016822f045200a4086822b0d2a100c3c887490b4e16fc330912109361da42f683a7069a05a4279854e83c321440f086950457197c43585a7235d0786011810d070e07842d3879083c30edc0f08693224107862fd85f50da62374011822b0f22078446c8e6f07b60a24811881b235e0d74435840311c517b62df85cf0bea17b411582290152157c3c4410d90c62142011c02310a2043434a886a821b239c2fd85f50daa240c46e88f300730bd43618eac8047008c42883b7021a183c34a85fb0bea1b4c75685ff08061ce4758822b1ce208a472780a91ada00e442e8e3303f618c2307c8510bda17fc32f85a70cb6183c1d286b68047043442885f50bda08ac114860f01520e8c13f866d00461a5432f855f0ba9008e01181348c6308ac35888b4804717ec2fa86d5004617fc014811503f61ce435e8631116a0bd442f48b592561afc49446bd845608a47348e8f1b3e391c35e8f4490d7239c46982091185218e2fa85ed1a76422c056866c90bf1b244a04851821a22d2426c6a32241043608688fd0432239a407c3e912650d061a083a68c6324ec36089208c5f1554600410d8c5e1e1c40785a7022e008c01485d30b7e0432317c62f101e045c3ab822d045e07bc318884d07aa07ec831484d822e16fc01483b7196a2e22407c117003600a406e866101bd078646e86c1120507560ea81e10a5d1c9e2d390668d271a0c4738903234e23ca2a5d193103514ce7aa91a087a706847be4377a22a448208ec39f02390d1e2df8200800b0d1c3e38907000a230c1cd83dd11ee2f2c104873311a6476c471434796fe00161a388e306ee1ccc0024377868e17d42ff8738800b0f4c1a388e30722069c349831f0e4e13642a884d102c63b44709800517c621341bb8af3214d0dde26c85f5004623f42a5853306ed1c9e48385ed0bfe23dc392880e8d2717b42ff872711c21a4c76c483d8ab6168c83343d3920e0d1c47183d3031e234c85388fd0f8e23dc303d18509bd0f4e483834711c620f447e859b074a238430385370e660f4a41ec83d0aaa0e94303c34711c60e4448383ed11c21a4c186850522be052c0f280a90c0e22d446982f323a6101446e43478746241c8ed88d3032a0d1c470821111fa1a4c1ee822b07021cbc37788ab11361d8c41ec595235d0d1e115822f04520e8461e83b7068e058c61d480f8e263b620c0c30d03011f162cd8c168f67206c7aa815911e50b1616482c51cd51a56115822d080a1a523d6c2890d820b323c4c66d04fd1d263a4891112420bec49547498e92245c17a891a8e930bb4178893a8e87166c8f546b78e56156c2ea46b18d76302c16282c31bad1abe27887728d2b0414171410d821a418a349c715120d198635683e92241197e85388fc8c6f18dc0df81c90396353a31bc6371aea06f46a94637838e06ec70646358c6a18dc0d881bb1bf918de31a8d530352358231ac1bf039206d46a646318b7e008c014879b0402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x476c45289ce881b0f74206467d89be3ef433e48a587220fbc39988c702b203a445688b303fe203440f817311492b6640f869095af05ec7c54ac782f604ca476c23703fd235e0bd82b68417235c8ed88ed04162b645638ad70b62151c2cc88fd87fa1b2457a878491db287c5028a2111ca279246bca8f15d616cc2cc88ed0b66235c47e4aeb8b66235c50f8a05142a28842cc86c9231a23642498c5b11ca22bc29b901d01d227943d184d10b82130c0ff844515d614ac33780e917520b0474e42ef85de2c9c17e8ae885df0bdc1778b0693731b045ab498d93721a3c4c648bd85fe22f417c8af08e5b411c49c872c936b004c4da8f7295fb191c2954af38f623cda577c04f08852bae22090b884a718fc1294ae19b2a39140d58e24958b1b947954a1d84ea0aca508c1790561283e3338066941b18841a649bb8e763cca36cc6d90c091dbe3b78699219526d63418b9c93671c5c57049b18d7e282a4d6c61919f526ae0908df0932f13541b449918bd23eaa4c5c5e90bca3bd2284c737070101de268850900ee02c244ac873112a1132284c04f0096142203bc07700f6456239ac3c9051e0dfc39a806683c313540f0437986f214b21a5c23b0695261685f90d3070126063708f12928b121c24680550cd2110a318c19b0c61078639a81e08bf305e42fc42c7a13a15c4163487788d221da298c53109aa3e8a163c2c70349250e7fb852a928308f47f1493f8bca392a49ed073127724ec78d86e31e4924ee37086e51e39198686482b481df1bec33086da81d703ac07789e692730f8454c493788da119c6bc49358a762a4a353c6a71b2a3bcc336864717bd049e2d58126926715e44d9493182c63302497c645229924ae8ed8a849253476c52d492785e629a2262c5b109261312299c72f0a662162492c59b153124862cb8a928acb063c2e0856515e51a061458680923f476c53f491d809e21ca48dcf230dbe3caa48cc1f11921245e027805903c903ee07d896e922742fc73e4911a026254a487c39b1355243631f861704a5242617982ff141919ee33d8907817e126a3cec9090f3a241a484c79d1211242e0d1819b006124261cd8397141d241e50a8399166924165ad8b410e262cf2481c5791f0512de4c0897d09be260a257c4b7095e12ea480c4d50a6923f63c288fd0d92463458b4815a31620545c68ede91af0ff4736484d909a235a47fc02709ae432a47ed18d169523ee1d2823b013e45ba478c19311e123e63518f9491ef064c296807b03c923d618c802c91e717042028f5b04020664084432b8b860cac43648f1831200c2477c713072644fa476c54715e923ae22a848691d34634399838d21f923961fd88cf81ee231a33ec5b1236106061c5818089df0204018432b865610148e9887e86631ccc837918c86570cac10c887f0b66476c53f91d501d2474c1f5818f0b824634458882d09de2a5c19885570aa2233c8554331843221fc8ed8a7f231a22ac40291d307860edc8ea818f0cfa07940f4814b070e0e945378749061a2a6435182b705660144118906111ca0cc233ec21910fe476c53f918d116220b42d980af215619f4467c539152513be2d9821910fe46c4549855122b211147b48a90865721fc8ea80e923a60f0c1db818f23b60c844b0896712ca0e448c685b3116222cc416881f119e25cc604918d116220b445588050b66259c1c8832110fe23a41d289630e920f6418689750d460acc118827309de0caa474c87f03d202bc85588e78a86171a472c70f18f1233e36082f5119e1a4233ec18f0b82456486990ba859f1b241678158869719f48ae834a91c7095417248e1804200540b6405780ae092246fc6a90d32019a46ec717029e3daa46cc5b3180d23562af916c91a73db487444a1883a12820a9c66702a61a72006d0930019233e1d68022919b167c7ab440b84763d42049c40b0125204620588108bc7102c2f1479788161e5a465c0e902e61e6a464c2770df9210e4218b648d170f8c34548b58d9222d2463c6c9223923168818f9b23190cce1188332918703a48ea48b791063d6a0a9c0a705b2027c0184049816e07940a98049006122d6144802290871e8c4578158881f195c3a9440d894e0bb44da440b91d2102c47f840d043222da206c40b11fe084446a840b11fe16cc206840f042e00ac46288df23aa03a447a86c902b2210c2664883820203f4018487582024732431c78f1f6d102e20588e88d2716f4349485f8e4601a2410c5a520cd102e3e3840a8e4f47540c790bd09a215962968651069d13b62d38564881713b447c840b0a7a23b22b2c7870ba113b647c85bd09da24144438565121113b61f9885f11e9139617a83dd104110462a9865f210a1752205c4e510c62434431872711d2102c20885bf10ea1ca44a1893f0b3e159426f87130a6e150444f84ed119d218e43a888310c513b642480ab031e13bc27648838e4e16fc5f588e9081a103c1f985b7110624bc0ac86c9115a22bc459880d0f46207c26680e910ca1e6c2018173126e1ccc1c888a586ca0c8c1d582c10811220e39385bf0e522fac47491db110622ac0ac90e9123d220e44d84df11f121d62d3865e8e4f23a427288750aa62424393890d1106459c487488387e6217a393c8750aa61c9c48444338866479a43ac55310e9217e7d2884310bd21d645b88750b46) (ReplayFast.packedGroup 6 0x104c55f4601957e1804339468f81d23e5a339c3f30f2218245658b2d0cb31afc461911c8c13044c250460187e6299c5de8ab28adf3d5466f8adc89472d1c51e42cd862a0b32209c41314a6472c55944a18d820bd475644758a2e04140c2818b02f643521fec25705b211d41d183fc884703fc018440d8a2e1014082818503162c0a1fec10301fe180401842cd85160b321ebc81f07670e5c1eb43678aae05cc0f4430f872e1a420adc15b02be00c2166c8fb15ad0b2e1c6856e81d703ac50580ed13c504f687584a081eb274407a89db027a1f1c5e182cb13b2137c44c8f5523b6273c87489d68597277c35e8bc2827b04f44ea42a785120bb48e7413d93b603d4153813c857b03a462d42a78f8e0a9c4e583f32282277c4ec84df11323d544eb85b721d21e146b189ce854f1f1c8a089df13b2137c44c821d9eaa2e5a09ec0f513b604f487189cb027a1af44eb89df13920af4253413d93920f6c4eb8bb913be129c44c87c91eaa0fcc09e85b721d2272c3c2919b139e1aec397840104ae406417280e9043a271a10fc2e501d208761e48b4884070a2417685bb13d904f61f789c7139207b42dd868f05120bb420684a70d96226445087c91eaa1fcc40987f123360a9c39880c3026603a41b382cb00de04f207ac9d513b60b3410e80f512a6289c1878a2110861afc502858501d244741fc91db142903d610e89db059a0c3c0fa8117043e1f3480f90e3140a289c36083fd1442124c0ac911d0b6e22bc07480f50f462214261819f17262bd20cfc86504061e6c1e1819f0332235a10ec9db059a08744ee830f08460ecc20289ca87670fcc1d986bf13ad108e18782f507de1b0416883b3080625444218a188767283443242d18722314c459881f115e1fd4456880d0e661a441d683ab05a2232c1b2421d93ba0b344ed830f21c607d425189cb022e1b0417a83b313ae08744e78423115e124c5e287cd0b6e03d43d1865d0cb2407c88c84c28947438c201886501d2108e4e589d707de1b0488e430f978627744e8830f13aa0f744d088991eaa0ece66f89d6861f27444ef89d50846272c14589c71182275c1f885b90926337c35f8c5b115622b445788b301d207dc405880d0f46207c00284c3139e0e443998365064620cc1d983ab061e092c32089cd08120b8c18887e304763e2c34d80c30d06128c36986730c122042211c3ef0d82271c56c89d6859b276c21189dd13aa0b344e886e70b0a03a41f98f9713ad1b9e373894b176e27c2373cba90d1a044c5ce80e3172a1b046d842cda1c61b9c50f89f914120f6c17d83ef05121b048ed8a17059a206c1c883d68dcf1b9c8718a050d820ff458489f50d1a3ec451046e7a1c61b9c46f868d0b4e27c44fd8159115e22147a5865d0cbe27da373d0e30dce0bec5e346e793e22c24403442393aa1b9c211900112b1108e21189f513ca254c17e868d07fe469451044239752108c5d4820d12961a348d389548dcf1b9c4ee44a18b3a124c25046e7979a27d43468a2109261afc4f283ff1f4a316c45780e9110a1b9c32e909f07ed2f364e482fb0d1a2f1e8d389d696132f1c5848a26978f0bd417889f4977b1b0456cc493177927b636480f7004527861ec839715b1108e4f689e513c2108c4f3480793fe27d48d389fa86b70d6c1b345e187e207b4186880686b317840f786a30eae312c19c871d08160f0c1ac86630df92bae2e08aea9783205c18691bc977b03dc62d4ad995b222ca5dcc5bd110d2d961438b64976f210c4fd4bb382fa206a5d8c389139d2eae17d89c897530bec17f894a85bb0a2c12c82dd1aba05ea5d3c3e90d52186c2264ba39dd23c3c2348d8a973f0fa45cf4ba19fb60d3c81b4b9f8d5219fa47ac28b080223d22c5cd7b146a162a326c64d217e0b9a5ceca05234e282a5cdc1130d823ab24a6cb9b140a24244a64b9b85ea0bdc4a94b9782b2275a5cac947018a27224d8c6c1136128364eb80e92239198633083c914192e4e32c865d22312e362cd8f56931301446ed42ef85de26225c4c2f514a92e0e1f28aec934b0e644d243b18eae17741d8857f18192dfe37d86f70d461e32581cfcb02f60fa47d484568417082c43f4afb95f62184581420b97d217045f5820a96f305ec3094b75815a04da5b8c733139d2d96200904896c303fc081803085a71d5c200828b07d2184c00280d501a2040c169803096b71b0c178868a96af3d7c87591de90331664416881923692d2661081f89683231c4b64ac999b6463246ec5b111f9097e12f889887030ff468b437f814a04da12fcf5502b228e212ec37f07020f2418c831b04be097412d88d6858b23741628dd90586374a46fc6890d1a2802123c17b11be0adc15a828f02f2091c033437986f214aa219c5ab086524e635f8ac891bb3a7474182c11bdd225602c8894918f0ff4463433187f20cc245ec39b11b9024e037809285df0bbc08b88bc91f30f6449c461387d223e208ec401023901163098044900f0e5c40340938c7e024a59ecbcf16f10ec61f283b0966b03a40114b2b87d21a8c2264b2981aa04da0e0c3e70382196a58fc6891ead2c762cc8a36962f0a34147849a961737cc74482c11d452c2617689fe925323644944aff99be29a257ac6830dcd2bc61c8918d1e9e13f2575c237040113f61ed84fc8417082c10b85c310aa275c4ea89cb0b82)) (q (ReplayFast.packedGroup 6 0x11846c0405b802e2e4202bc1370266027408a400580ae0fa43ab800500b607bc0bb828b03a604142028b9908ae0b8c5e8825902f505de02b800500b605dc1ac817714ce044c54a84a1157d05de02b80050476016c3c886a3027b102c5fc869b051a0354575405b80b6069c42a400580ae04f402d81a7000a2154309828b07d2074c08284050d9a0b8c16e8b9f02ed001609e805b034e2cfc00283a70f222a2442a80570516074c7d48fa3188d001602b83e9000a03fc08185ff11ea05ec4a08030827b2a5453c805700b604f458d819d07b2299c18585ab16561c3c5448ab30e6606bc0ac430b80b604f4533839507b22a2455c830d117a05f4401419d80b60e541ec813d157e299c17a902310363d546298a88827b016c8ed882e80b7015c18586a3027a03645fc830b00ae04f408686a31eee016c06c858307d244ec14683c300d208c43879145033909761e183c907460dea0ceca2514523b7450985b70d2e286c0ce8854827b015c07a825d08ea28f402b830b0c1209741d880f50c26030c407912d20760c545bc869d15121ccc3778aab15722acc09e8aa08d3b026c2ab88ea84c70f0c1d08195062a1f7c39a826302f1182602b80f506160974407823105a62ce423a86090b562a54185805716561c3c34e8ad515ba2b442db86968d3b2a2453c85bb0616015c595870f0d2f0f643998da9114e466a304c05701ea097423a830b05a62ce44078231152a28f453c83d90b762a2455c8733061a1c5c67b919a84bb2a5412e8aaa876b0ffc5de4323815604da185c05723e20c8a03cd1d5062a220a02bca53076a069c03c805707ce0c2c63c870f0d42332c34e8b6316aa015c18580790d420ed40d3869d16c60f9c63c870f19961a5c5448ab90a824624449881f09fa182234ed1db0d2f20bc1daca53076a015c1f389db23a60c548ea83c10452220a1dac69715290d6e1ff82890d9203dc1da835b05a91a5e03c830b00ae0f9c42a8c790e3a1c8438786a1147a2acc1018a670e6209543a88a890dee1ccc32b91710ddd0c2e529830b152919ce0828fea86170c2c0d3867323b62d8c01586d314cd1a468eb818d10ea0e843484673952a21540d3830a80af015c529456f81fe478a28bc31902ba45aa02bca79152a015c2b78b390a2e1f34533456f8dce015e2b7851700f2015c533456fa3b615bc54a46019232153a2b7c60114790c2e1858aaa8a2f294c53c8a9510aa0eac5448b630c12136e1ef8bb309f910361ef8805237a0ed21d9c5c111d90eae8ed8854864f100c43a81fd032e153c099430f81523dd20c5c1050316145a152c55d175d01e603c8a9485030eac3d34079957e294c03c82fb180a2acc1f98fa51166207c1cd919e80f30a0401580788317062c0c2854f21a907061f38c6080f3103417d8c0507e601e456e8fa51166207c5df840880f310341f98281064616b417d8c0508022b747d288b3103e10241c383b315a207047d48fa70f220f9c03c8fbf064e3fca0e0c40d050227ac1f9832315ba1afc7d288af110a22cc40f83b315a222ac3f783e70eae1e440e08d3716c90a061408c0517920bec8cf881b1eaa136c7aa82fb0f5a337c5a84281a3b6276c206832315961b04144830f15a215bc3f6888103830e841f385ad05f61e447df86830d2e1ba415281c10152195c1188280861f2b2c602856f10360c3a286c7990a19103617d8c0503ea0fc43398855081a22cc40f84090d3a1d463988bc88d3b0fc41d98a788ce7180453346098056299a26dccdf1659128e175828d02b50976191830b04ba03d41f486a314f2299c2518a3d23aa474c18a81010786235a251c3ef119e2aca207c0ab17750d962b291d484bb0c7c12e8b3916360f645448a67061a1ccc0be881b08122acc24986c902b216dc45688af101a1e8c1b182c109910cce3878b2a84bb0c8c18580f50ce616ec1cb83d907d21a8c05483a3032a07a40f185370aae15440a58aa11572107438b8e8b09d61cbc425825d0f4a0ccc34d430b81ea182434e87f109462a240f685bb14f20f9c5e487330dde22b4458880d0f4202a41d28127157216741b2830b04522acc24987d30fe607a420785370aae1d4487b84db1d6d1fce47887bb81fe3faa207c1e903c614dc2ab851b0ef21d4c3dd8aa086cb0fb41b2902102e6092c0f482830a6e103a3f8ca53063e2ce43e6c0a91512128c39983f307b207b42dd86ef102e22ac45688b3100a203440f8833081205cc5e0897f02961c5c5e981e48d3b03d419186090d3a29e4398c3a106260654355469d863e015e0ca80a90746095c34e81e304f6199c02b46098c12299a219c03102c210ca304c60914a61b9e5e486d389fa206c7aa815915651b2e0b081e48d2303f4054815b03c518263048673a3b628f2304ca530c03080c55944ff85ea1e3c5cd44139ee2475c2d78b3486472aac54a83230f1e03d420984ff0c022d1c57146018c0211d457285a1163e15bc44c46018d6a1d8430085a1163e22647aa8cdf1d560bec5874601962a0bec8d38b6689ff2afc191878f0c0216843448b1f11323d5466f8b2d05ea128427f8eaa8c031824599441386462afc56085a10d120f745f086bf15650c8e1918a94881b337c559432381ea104c55f8601081a28f41fe80a907e62f2454487330dde22b44068ab30d7e44740fb83231066092c5bd8a788827) (ReplayFast.packedGroup 6 0x1a5c0c2405d87b23e62029c41315fe298a012c05d04162fa402e80530b3600941bc82171531009601285c30761009602e8053063e00942cb89d9042a00ac190405d80a616642cb859b063e170c0938321041e017403c8193146d0176093805d207d049e02981d9215e049c86c41d98e42014c0c585970b36170c0c9821112420ec4492419394820ec451d40538326014c43f4193863e014c01285c3005621520adcafb160d014e18f805300f20176339874280a70c7c01280530e860c5404d4053874a014c02e819280a7014c0af874308461eec072405d8e8622a40ad40538e8602a402e85510aae43dc1fb85370e8604dc0f1851d17fe1d0c83a85c30bfa1e342d985c710b6202c1f380c31fd603fc47890b7102a46ec02983c9062e1bd437981d9000e19e414e84a480bb170c3c885510aae43dc1fb874300ba4704353815b8f76056a353c0a90aae078c28e884d198a1a9a211d1450e85064e8c3874280bb02a486a805d020603fc0ad405d862a078c0c990d500ba108a3a8c21915251d0e18f903f168e01e239aca7f04322592398c8dd1521026e345809b0206153c8ce80308e430c7c01246ed8d7e1bb20c8c3a50626095c16c81911fce00c407f899c8e3b1a0c00983688dff14ec52846f98e262a1a374c71315251b9e27883688d632404392468b852203fc24c80d3018117d634491aa8b1735ec2c58a350bea24b233ec57922f509061208c2a8ccb0e7c68146138cca19a4033454785160f9457344e5863e00ac012444185222242075c0eb12910de62cd89de86af0d5c54543678cd6123204dc1350266026c2a7435b86a607a2131c6c90d822b7a0e0c3a106260f9418a823b015221441148262804b0704108802484bf11041bc4025838200943738a9111ca2a3a117c54315190706117802504161b9c03c81c115b6097c2a881630b8621b41ad854307ee02ac0f28135026e02dc019435b97ca2364518425f84be28ec33e8a3884bf29040e0c20b024e0702117c079146500be0f68159115622bc45887f50f960d6a012c6e7045e00bc03c82110b8640fc42a8a9106ce249454c8159115622c444d882d06f60fdc498825f15263214012436784222a4407b85c30b6a0ec454981590d9214ec34588b084cb151c4e8422f805e1b9c03c822e84bf03641918242845f170c1178a3310aa29041b384e509a2058c2a882650e1e097c60b44e59476097c26f43678b362902117c6a11996070651d85b30b2e14ec47e8a38805f1b9c03c86e9005e084451f802f038208445208a3907ba0bd410884e50d862d6c83a86b10c2628aa0e0c02f04222fa40938a3b0a76165c10888dd147100be54b802f17d2070429d854315263b3c1fb41c194662a642cd85b517d2070454885c710b20e94054918f04761f24142822f05ba19241b3866c805f2fa40938935146616d45f48127124200ba309c6830c251ba603c903e8dcf01e4516821114b9115e2cb8a6485d7170c22b426384c60bac56b46d385f627c20c2ca4305f629a203cc18500f22972366c5f119dd06160c2807914dd178e3e185e288ff326c82541c195322a5c5488b5b1491061603c81c1030a11fa34ec6c91371061634880a3030a14dc49085b311fa23645a5447f80f211fa345c82d104a3d4c2e34609a3622ac2209c159082511fe195896714920a3e4448a90838301e423f89d1041616cc2e1828f07ce16b41d8901d0c12070422b8a970d062654524460998f21c3c5488159115a1e8429c891e851f082c2d985c31532166c3c68547051e00bc54b428f851e29242cd860915262a440ac88ab1162226c416874306f61c3c6558a8c8c13151c2d988ef123d11fe03c847e8a730e4c8c4447f93a208544b3441398222ad21bdc5b111cd01e603c8a5900f20dec29c8a7508fe29d41528a450d920bb41448af1082629b229cc079042e273223fd1d514e603a446342a581b24512121c0d90d4a446c086407986f601e4121869114b616cc8c688b1105a028c0c2855714ca14e452f4243841618243488a5b14c616c42e1918d116220b41218a6b076246c45324243a31a22c441688ab113616c42cd83dd118a1f145c68a650e1e1a0c15291070b8d06162a880a280f30dec1218691030a01e2197c391159101e605180790a6e154486c88dd149e2bc4542418584860e940c28fea8487082c19785c30d161e441f383ef08fe1dec3418697042e090a345c20b0d3a1a2c197469d841616cc10b89c913ae0bb41448af10d92008c36689ce865f082c34e832f01b2085c4ef89dd0b662454455889b171a1a0c5fc432f8d2e085c197469d8b861e3434e820b051f0f9435286f922761bf414791168d9b03a4193469d842e476c4e48af1139d0cbe4ef89c913ae0cbc4ee469785da2e22345c6a30c2703645fc42a387b60bb4151424393ae1bfc4ee407987ca01e48e980d504861ff20c2c0fd0202056c8a2854f025a06140f140a380f2057c03c818f014607921bdc37b04322582304c2171395115e2d686ad03810ec61f3872319c620ea1bdc21906f60cac4af437b92da21fc14482ed0b621b2457880231f9225921accaf112c90cbe361868a861703a45a042dd87f6458214cc30d07be207414c88051b510a6640d881d1026226c14c421f843e0b9a12cc399065d074e0ce8d88835f0ee4621419d926e2e8a0bbcd8b20fe))) (q (q (ReplayFast.packedGroup 6 0x2a4a02ec6e11d45014e22290ee807300e40298a3307fe032c83a8a970b661664008805d1522076445588af09261afc7cb83b50a6e202c3d184c301d22974222828b0266030c068900716ae106c22d86830d1203544788a8d153202ac245840f07d22872029c03904220fcc0659075147e16cc2cc80110b8628e466f8f97115622c4074880b113620b45c785c714820fa4054812f0186477c34187911fc246fa01cc0cb00722a3c008847514ba014c54840398196004423a8039156a29a455680539186231a01cc01108ea032c01c8053053e2e3a029c01108ea01e416a80528073004423a81130b860a243c880e7031600442d9847507e618248ea80e900723e5c53140e78b660a5a065c49d0512032c2cd80e703b2004406c8323045d039e2e1849d05121d743c780cb042228fc51c83f31f4a22ac44d80e70226128451640e787ba166c3b28683002203647c08fb501cd032e24e80ca86970e5c26d43318dba2532196c59f22fd086e2e0821a80470f64011419d8a6e0672190c0d50a8d0c760f888f4861f07bc340430b8eae1dba175c3e506950b660f888fe8437154439340cf8d7e1a52065c01108ea07d406c82890eba045c14a81a70b861e3c08982d9152e086c5488a5d0f9e1b0c3db8dcb0007033c00180ca85b30a24008807908ea0f842cd87150ec60a7e44c8f5500a50a2600885c30512039c14f8415151e2ab423a8a6118220b56008847513c2298214fc011053e2a641088a4108ea29ac5618a990b8613fa14fd1f300210a5e42c8f5500a6245452e40e780f2039a144c011063e01e483a82eb15320844520407988ea01e2119c5fb000d08961318938843f087c6d7829f1b55087e7328b191d49086605491451fd607e61ad81ea83db29dc1199102805f202c42384e680470fb419640118046004481f40259e363ba424f8dba802300445488011004a2a3c0118a3307fe0864074849318b61aec2cc81f911ca297407f802f161a19ac5ba8a7f01ca236429b8710805f28cc1ff85b507ee08bc1bd88d910b229fc3e48f550802095c377872f043d00960088a4903da2974144802314660fec54881f9004a29bc1ef821901d20564364802f115e29fc3fa83a305aa02a48a2824b01ae0a0c13d8667049107b6011801114660ffc04d85b503da00945378a4907be0b6453f830d231a205c3a4838d115622c4402882d044a25fc14b8a99081a135c8d8870f000e16b40a5850d1525089600881f901360b6453f85c31d461e3411289210b8a154474b422591b208bc112893483f300445488a97004628cc10c80e903f2159c15ec3ff0fc107e6008802303f222ac02e41f98022008c51983ff0022292410c802514de03a401182bd015228cc2da81ed00ba076445885370f9607e40b9830f03d2079453f838702960c3420642bd80220864074802301522a4454b8a3303b23da43768537088a195c2308187891a0fda0b0c1870a2d0046011903f042205840118a37043203a400881fd945a231c51c401180460fcc0fe8161146e2c740128a2f043203a407f81031472124c62d86bb01520a3c5188b0d07460fdc008853306f50a3e0c988d902e614dc36591be82c3008c81f85b30046084451c83f303fa0844012802301ce170c2fe821901d20a9c51680ff0206026c1cb80250046039c16c8a31061a463439981930e9222b445881731482203441683632362092c51d816109a605241dc83c107920c741bb88e28433008c7f5903e842b150c47e41fd8422008c51f802501ce170c2fe8a3907e63e941eb88b283b3017454888b1105a16c42e340e781ce29ba0c2c16f03e21402073c211145d01765488a971ebe28ca011c02303b208640c2402381ce008c0ec81fd215e009439685c1031e42f4397855109a214b422285b323aa03a48e98b4707d601743c188ab115e226c3d18765131a132c36484c5133507f6011828f01cf008c0ec91d501ce154426885c1031e14b42d485650102043c2158bac81cf154426885c1031e14b420280e70aca0204083821482e3154426885c1031e14b485e865103de1d5c64f849702e232ac447856506d207f41db8674851f17040c790bd0aa2134429681ef0eae16ac292828f0ad6145c2b28081017e10ca147c5c1031e42f40f7855109a214b42d587570a4a194439c85f7093602fc8ea421582c232f2107cec3053a3a420ecc0230317475408080fd02c2063c2a887950315064e1c6830d0661062e268836480bb27044d188c71379008e02e8023030b2d1c4b38a49051e2972011c05d004608644b5895f168e25841ac830b23ad017602e8023155247545a380e914ca231c558405da3b6008c86c86730a7616cc46c8a8511fa296a011c0230b2e2ac4490856707e647545a380e90f66115a011c05d00461d444b7402380ba008c29d91d3076e476c012818b0e6a064c3a48184832731e438788e880472d1c011418b92c608645374185953208644ba405da3b6062c03c805d14922a4453f8a5d02b21b241fc88ab070215cc15e8fea80bb062c2d98feb01d201740c28a5105da29920c2c18505da293c37f88dc830b300c8c68a5a80bb0fcc2d9807900ba061452388b5150906161ec83891766102202ec07907b2296c1c4854b0811008e2d9805d14922a4454b8a5d05121afc17888c30045017603c83f300a622cc40f805d024f) (ReplayFast.packedGroup 6 0x167c21b4315949e0e5c52b835904aa28ac1bd895f21c6290c52485bf02b222ac44d84df06290e5e12a8a2b06b216fc2d385d286f72924522835904aa28ac2df8a4f0b6e084c4e491330ed6291c52883910e66466c45588ad11361e8426f8a570b4e0f9c32d85d10e1e452a18dc54d07a50c5652885a30ba50c4e52483f304aa28ac389850507220b3e8ed8a4685031ccc1fc87130a722f2c140888a84ab0d6412a82578f8e294212ac35904ae0b3c52a878714ae292412a89c90c0e137c5238899032a3d542aa91af0dde1cbc48142cf8dba0d6412a89c904ae42148d7425d8b4a46ba12bc35904aa45cc4e442558412292207cc00f01320f3c1de80130d060acc07c42299b1e06c472041538512054c1c8821482a707341448153072e09920a9c28902a60c4c1c3840710da475c3068bed01d2092c1bd82cf0629054e1898289070e008c116818d1ee2475c35585af01d208a414f8321054e0d62083c40104ae063472e8d0304ba0c6c08391b302a609521ebc61d0c461bf21dac4e10eda44921d8c0d90972403438f43ab81b21a9425c40118902013c89b40058022001207ac01101e90e2e0088fd6870300443b0437b8022267a1bcc01116650dde0088a3c86c700445ae435b8022276a1acc01114a50cce0088aa0865f0044555432b80222ae2191c01112e10c860088ab2862b00444df42dd802226da16ac20914610b4e70a8e1b08ba385a15cca97041228fa14bc16b0c610a362ac903a84b71a7c72b4245816e04b4697423f9532082452042118e6619747b14171802e0054190811480a722c43e588af0f4616e407b86c905ba014c26640678eb21d6c033402984760f947c584a31ca90066008828f04ca476c10a8b4700321a0c35186a505a223e45da87150ece22647aa90e900522cb200cd1d500322d1c12d8171003e17e41db91d282e300648ea828f168e096c8ed8117057200c404f808104220fa47f4906100d20914159823f02e2342c39584d508e109161e191d28423085439982650f1a0b441088715132242241228eae84b7045c5b4421580222a2206dc6a501b50066008823d014e00648ea828f23a6063c1db83c305620acc02880490d4615443c68b430d720854122c12b1b4108a6114829705160a345b49033006108a61f283a51a7e09141148663062e096a168c011158108760088abe842f085c10e429f8022299a14cc01114ce2a2456082cb14f10a3e00883e5051e0f0411483c3022e08b48ea874d052f102c5ec8f8a851f474c116428980222a520b0c161013502ae0558bb484cb004453c4263920a269c12cc20d044b0894567871315a5089638a89b2843b35ac08f8ddc83a7074c57987b11da61d147a041d38e1e21143d88f390e963b520cec1d3033a450c5d142178256048c6a54215802231ca108c78d1b4604ac75841d98022218a0c9c3ed032506061ff818083270f8420485050ad20a620c0c0ed1f2d05f612b8d0680f30bd41684029871a05f2011c74d002300a410882170022064c4e3802b1396008c10e881a804700a410b80110422271c0c9802b139613944e691db04c6273c03c84fd0046272417a89dd01b21a9425e813301b603f457540298022170c43f8855005200ac52e402980521d7400885c310aa21fc2728a6f11f201e44e8859b23b629fc1c5830d03022a4c54881591156201412c8a8d0a8a2372014c029022e064e0ec887e81971a741124029953208542e18967005201e413288550d4213948ed85c114de29fc4748193019605cc1db8200842b2a642d985c3152e259c01489d104ca21542728a6f051229fc0158a5d042a3044455828f14920e042b485c6851f47cc03c42898b8600a41d54263872a2ec212cccc1162632aa117cf930851089659386bf1645085642c8f551822085c54b420b9fba1bda008c01100520caa0b6c71704b1050e0a1816c83fb2ea44ac82f913fd076619580108317053c549412f8d5a3dda055c0d90d4a0434464813680f300a4105403984c608945664029825e004401480ab026e036401c8a8f002200a4055813701b211d48354039825e004401c8029015604dc06c80d1167601e45bb81150102062a03cc0ab026e034406a80d9167601e408082b903b22aa429d8717151e0cbc8ed8a82831719ac13f917d22c504be097818b002200e40148b3b01d2170c548849314660ffc62d86bb0cd62dfa097c18b002200a4055813701aa2cec07481fd16c204bc1088315145d04be18f8011007200a4055813701aa2cec074818b03fa2d84081859901a2030c1088a3909260a3c1f98c5b14621aec1698161237e04ba0fec21103f907662ae86ca8317004401c8029015604dc06a8b3b110611d42e1866b16fe476c2ab866f092904be1088a41145e0e5c7da8715113e228c3d088190eaa1a0c80a402980520fdc00880a922f200a483a8029025e00441fe8599031629fc2cc8214831700441fe854311b20844518412f8052062c2d9812f03b2084451c4029802211d415291db00522a0452f8a9d15362a342e088a48053476c01c801100f20a9423a8543045e29845538a8f150600a446e832f155e1654199422f8a86004423a8599045e2364495422f8b32150c46e8928831729742cc818a842b150c46c41d98b3208520c5c22f0e6104be1088a2c81cf17942f3908681971c3c38b844d0b56)) (q (ReplayFast.packedGroup 6 0x37a033c08301f200f40c7826d06de019c05c80b704ce0acc27091c701c5037e27086f72329019e7f48323235e16f41ef83630afa097c14880c105b60f5201ec26d04de0dbc04184531fa2099c16e848f01be0f343ab83bf00ce188c2168431086a189c5e7810911e63f340d29031069a038408c803d01f6263c4c989870e32303a084c26d04de0b74247845301be019c21a836f01063f44479826d04de0b74247845301be019c21684350c460dbc04181a5004e2f3c84140df81be09bc13682dd091a149c0a8836f010604240d28027213a0abc24784531fa2197c8b681370f8e04d43ba80e505b60b5c59e83a682a309b413782dd091a04241b78083034a40c406f852722da0b1c08c82670f8e03d47e68459074e0c7c1138151037f08244ae410986de09bc16e845301063f44084871111e5042616e826d04de123c24685270a460dbc15780df0212020c2298fd10a5205cc07a90e3091e197c47987c71fd2169c02c8281037e07241e941518a8226ba084c42f0b4a1dcc1b48151046d037e1b7826f04da0b7424682af0a46149c247808308a63f4406f842f0ee60c540cc82370212110218ac36f010606945ba903102320c8a157c1ef213a177a06fc26d06de020c1578315213a069401380de862b0c8c136826f05ba114c1b780831fa223cc3888fe8855f09b409b826f04da0b74246852708a60dbc0418fd10e222fac002826f06de020c7e781a5004e03941458135215a0b6c1ea82af0dee08743c7831485bb09b413782dd217e05da06fc32301be3fa221cc43f087210f216ec3f706de020c2298fd10b82139c27b8beb05b913de871896889cf045c005445384da09bc22986550ca605dc1fb85c10a5615e42e085cf0665089e78780071d2e38646f48d890c16010c847822689cb3c440e48d8c89c304d4436417d880205f226dcbb51f6913564308320885710ac53d44d38b4217d48668b8e898715540f244a38512085419083dd11a5008e261802306b50f6613283d90511008e25184d3168e1354144828f0045135614f832111120952269c22d094513161d28b7b08f201fc87a44a389460b42261c2d10946069c7ff44bd8b822342252c2370a69128e002832289430e6453d4497879232ba24ac64d03591206052909688eb1a2c454854f06fe00c2238c29d000d115e7948f2f0dc23a82142c285232e09ea189c0a5062510de38a84338e2e2af2215c7150e2e2daa211c5a70009106e42b8f5e882b18ec34244138c2e08e2207c73314fd062e0c58a6e881b3a440de8e06850325d44b7828112c90c5648d831487f730c472f43eb8cc6283a1a5c6b902d603ec4d38e10842309e41388e7281933ad475d845f1ae50316062825480f3297c03c8aa28047099414f8215004600641a58210806b001436e878f006a03221f0c3e5056a1984158403597e600d20bbc17720fe11b42318efc872b0e5451b40cb9472082454840398072082406543df8af216021e9cd531aaa1d046ab43bd8f8e197c89b43ada16a01a21cbc5a7174d0a361468424872b082454743159e860c5479f438f91061e6a1bcc57b187d0d8e2bd88968607240c8d742e38a820a02153ca7b029e2aea082c29d04a900d600286dd0f1e00d4064c113053e128414440b586c60bd41bc40358dba00143c782bb080a04141818fa71f520e5414582e30bb242fc75180351e560cbc34482d0806b0a5414381f5022e127406c871f04d209ac1538df71e1637246cd806d016a00d41c780c886070c0c1cac00505a20a2412a915706410e3e72487b4854f1b9478686e508ca3672143c333151a0a1c12b832d15010a1e5468a9d00020ccc201886501d244cc12b82f519be16dc45982a718d2207c14383ad204608444e98b83072a29c21c6c38f15010d662ea90850b9d0cb61f78078862b1b94756431380aa04da12ec5b72279095e12b90e30f8e299212bc25721c609748ed831301ea280c2d288210cbe14dc503865d07221ccc3a9888b1eaa2184505431384ba438c8ed86dd14b60e3c5318cdf0a821ccc45687a10ea619742088a5e859f0fcc3f0428187260a0212ed0e314b9095e12e825721c6298212bd13321c6296c8718a6307f2196212aca4904230b3c4e4825704aa28ac1ac83f307b20e541088a550626438c093840910363d547d28a4e86270b3c1de89c884230b3c4e4821104ae0d6412a8a2b0b7e13b48b68a57149a168410991db12be291c87182cb14850b3e108825706b2095451585bf2266291c5a38a43059e295c8b68a4d0b420b2a167c255145629245a38a4306b244cc52383f9042216fc276807914a908461ac8313072e294418a825704aa28ac1ac814f042229543c38a4914ae0e5419682ce8423095c29b825514560d648ed8553148e292c1c682111486292487183bd8426257a1cbc7c706b10c561ac90df04ae0c7c12a8a2b06b229448ed8555148e27240b587330e2e053c7148d0b1c4d0c4e2aa89c884af0c5452b8a4f14920d6412a8a2b0626257c8718a4302b222ac44d84df04ad0c4e524825514560c4c8898b4704262722189c31514ae0d643e38312862b293c18a8a4907e60d6412a8a2b0b7e1e1c52a86bf1f4a22bc442839721c616144af80e905fe13dc5258553223a45b4526431394a2167c189439794860c5452483f306b20954515878714aa01e4167437b8e26) (ReplayFast.packedGroup 6 0x111c00541fb88da002a0fcc2271d81078e2aa830280530e94014418b831627420a0c47d028106fe10981be83bb02b463a40d581aa0dfa035c06b082906e64438004833f082c1aa417ba2ce0012008c61d002105e612b803482e3082c8d64169899615b426341678b3e0caa0b2d0bb09a2250a0a3c53f0015051642b8f60821304243c6414181ea156c386412f924e2a5a046c08d001500be2ce802e822b2c2436941038bae0ef2080c1fd144d03fe15686b281a30e6c4d240c9a0ca06fc4b34099814a0274018402d96c20b9a010c021015200b2043c17b110604ca016c0050f8e00140438099000a00848a084230eae16f42a980c9005a044c052809d0bfe034416c84d723dd03460bd8b610265032600285bd013200848a0842307d21d5c5d382770cda029404e85ef05b203fa016c42307d202640028757004200b42de80f5019224f434c82d9014a02742ff816902f605e40188e1b02660ac405f81a9037a09cc28c8e36819300b4002855300b71974005402d8132034407a802d004200148a0842307d21d5c2de91a90ed20ae40cf8101025a0ad415b804d00b605e2043c423200500b600284232006108c1f4844d0d06004c32d802d0132008400285c90192012c0ee81692306021a064c0050aa6032400283e90846196c2e4802d0042026422686a915de1a0c009869922821d5c00580a5013a02a407a82d902f600c409987eb017e0a9c28a82d28193108c1f4844d0d52196c002802d013200848a08117052a11ec13c848315f202a4175827101ea0a9c06440ff82f62842064c4a11c02383c70288bf1c110266010800512460eb40974067817e04ca019c1b910ee38e2016c7c700090086211802120060012010c135000a108c59491af006600b408180ff000a00840978031063a019c1d3879d0132154c28e80858192002a033c02d020603fc0188085004204bc211875705b200b414583e90d324552019c085006600b408185ff01fe0a2c0158021025e001421183e90eae03440b58171067e00c400e91830b26126c33b878900ce0aca068c005084646ba042c5bd000900ce2a68004805b00142a68021025e00148a08423005a034401991af010903460688136810b03d40898039045100b6010812f000a108c1f4875703de16fc07e8101026e174c0bd805b005a0f040fd8085089a1a6416c409983c603d43ce85f2810b108c1f48769056618a4033901104761caa033c589093605241a29024805b07bc002802d028a0d1a02dc3c3162e051a010c021010a13ec02d4021826a008402dc13708460fa406c837280430014211906700ce0084665872310be1a640b8887310fa11e418b86128043001403380990846419c1f4802101aa016a04cc1f9026d0086002842320ce019c1f4813701a2036407a85cf0c6e161c0b28167089a00840a082ad0556045401682db04f5019e033813680b708f47f1805a810f009c185406780ce0fa406a8423000a113435483bc810b108c1f4844d0d06004c32d8069000a172409b80d106e613c4185406788460fa403384fb22f20dcc09b40678c4e001421183e9026e036406a837302ca10fc27a87230e3646bc1d3825902ee021c133809902f602140334099929e0c641b68098810f0fa413f91e5010e0dac123409984b205dc13f808505520264016425987d209d430986991839019e06c8066833b0674247800a844f3a443718ec4842f363c0dd8e1e817b001405e420b8846169c05e42058c4640a20e4c0f1041506964cb8204831b243c4884177891a05dc005418987ae44da083c3a3020d061e2448815001505462c5800a817b07341f3875710da04241d0840315da475c0c680bd2082125c08741098eba008a070c41d0015037e05f84ee81830a7c19086b704a9028e2a4800a81070fe41c987330a7246dc446856309d101e634686ea80cf18d407a400b87ee0ccc0058067154a169c8a9833300ce2a94546800b22662a041f68787168e01e2005c00b00ce2a9419982870d7a2a8a033ca8d0eba0ccc7bf806712d20fdc00591db23aa15545a391d315020fcc54e856514be0f04444815909a20bcc52588ab11662a7c44d881f0b3e3e3c60b840914e21c3c1c3887c80cf019c54091db07ed019e19983f721c6297c03389d3107a2a7c39983910b3e0dec1658537014629c2033c351071a1d747bf83330e662f2c8dc403d810609bc136803d031e06240338137026a02dc06f803080cf00f40c7826d04de0dbc1258173070e019c06091af0b7a006c2ca85a7074a03844b389a707e603ec44c8f55100204244bd836112f104262dd90e512c903867f48b87033a123c1fb40c1807a063c136826f064605447f480c111e1019e01e8189031e09b4137836f0106019c0188151235e16f400d85950b4e0e941ac86f70d76038485f87111fd204220a8c3231fd2037e3888055033a0fda033c03d031e09b403383231fd2030605b84e080cf037c03383c9007a09bc1b791af0b7a0f7c1b185a504be099c4cc835901c61bdc85680c081bf00f40c7826d04de0dbc041815109c246bc1d285bd0036169c35c80de82a309b4137836f215a02dc37b8fe9232a0c8a06fc3bb076e037c17483a50d7613848d785950b4e042410b8259120904264b389a707e603ec44c8f550f023d84399897a81f7305c4ba40e182ee061a06fcfd10c9e)))) (q (q (q (ReplayFast.packedGroup 6 0x95c0c886c71cf502d630f849d01c2187430c861b0bca02d424f810b0f12038c1db83bb1f4e36b417282ee8217127c24e85eb0216038c10a41199ad2095c74a410b869e3f6c6678118816b3a6c6c68219069e3f6c2f68ded199e0484119898e80bb19a407082790c3a186430d85e503b205bc0b880b5021601740e6823080bb186433386690bca0f9433f90811e620174132410b82de186c30c81710215073634686890bda2c4205ac6690cce05bc000861b0c3205c40ec861f0f2612747958d0f1d461a241c080b50d362e120b7c16f0009064e2f28ba082df187c00381d90cd2038413c861d0c32186c2de85ed039a08640b3849f0d121a3410a8289032601440b5816f0aaa07446324289968a008457b419383260ca412b8d50839b19a413c85e50399099613c82319742086677f82571b1908566a182571b6d080e71f81b11b190766333821d0cd2038430e861b0bda2aea0e6c34f0269070672281b11b2906fe1ca868d04a9064e70b83291e05064612b8f0082fb095c71d41679e06364412b8eee82c30aac6c6415d8ed238b20a9c43314f904f60038ea7008e35e208dc2b7021b14a40e94109831605ac4828e10820f2f6c6d940f79e223bfc28e8e3e81833c6477982ad1b29025e2b2856a806b00142d2802301ea00d404b91db037d025e01a802323b641944b34035800a476c2d2802301ea168c01a85cb012e02f61ca8ef301c202ae51d8209152500d600285a30b4a025c00285a5004603d405180050b4a168c1cf80348137191c5d04097a0860d2409b40359dce3a5c75f8407069900a610483dd012e28ea011c0050aaa06541d082dd03d100662bb857920d214aa002c0050156006401182550052070401a88548053008c12a8005015600d410e809b00522152002c03510aa099400c80c1053e0c8400282d1004609540ac80bd11550306055801900460ff412a40ab821202aa05ec89b054a136a055c289003200141688215006a0ddc1c883f109460a2400c8215064200d41bb820906b602a41c8802304aa02ac14f80f705ea087405e83a5098a378a05ec3210046095400c8289000a0b441ee8215006a0ddc2dc820906b60fc4152832f09262ed407b838b04ca0c347da8899107e204c15f84c881570a2400c803506ee08241ad802304aa0b341328289003200141688215006a0ddc104835b0046095467582a51769026e1908019000a0b4401182550512030c06c84d3065d00d68ed8321003200ac14f81591156226c01a821d0512001416883dd0046095404d823b021a2ed43b286830279026e0848019005600141688035043a008c12a80ab0531006619181cd10da026c13283d902360a245a3829f07de012401182550712006410e840910363d5426a409b86460734011828f04a9008e14482950046085404d8265017a054c19181d9039a21b48eb80e9020e03020a9c09b04ca008c10a81530322026c1328023042a054c348837702ba0a220a9c09b04ca02f41688023042a0a54144885500560c84060829f01d2056419388ab1c9a0cba04dc28902a60ddc04d815d853e080c190409b82a62154011821506ee065404d88991eaa3d8435d817c8137054c42a809b000a0b4401182152272129c1958161065d054e011811ba3b6085204dc023042a476c436402386a2008c144819306ee026c104835a8137026c144819306ee1544303832a81370a241c8811b0646086411880a9074a45147f5826501ae02dc0a988f105da079414f814b013645d40ae816684630a240c98377065e17841d282648433046c10c832283270a241c8828902360c8c015829f05da0fb41a884a282a7064c144411b8236045c0e68b4710d9046e08b81cd05120be41f683db052a0a7c0a98409103620747aa87ef11363214195819304ca0e941b685050e1e2ff411882a3023603021b6c56321c9064e38a819286d73b0475a82471d750da62a0808286c3365412b8f0686ab14dc2a9805b0ea50cc63818e50822b2c2408a8a0483fb0cc44b98909144d040608081fd12a60bf44fa434d9526038454743478246351a199cdb51b760aa46dc430b9f4e44da179c555009108b654b820d147d086e7788f0504ae364a024c049045906161858a8e821f28e41068a9081bf09dc003404985e62d1c08b91130b7e07bc2aa91d3031e475464d8b69076e0f0c1e3810f074a037c0b781e5009226a206fc5a309a2456406f8592821f474c1e383c323aa063c2aa85bf1f0a18bc0f48031021e02bc05f8f8b05ba086c0c2431d968e0c7417bca9705ee297218ec2ff025d0bce5a3829f05e60a2218cc42b05fe241218bc08f138608aa18acd69055a3a4a087c0b720ba23cc087430b946e08344b543039dfe08f4775402f87c60952005c0e1001600bc41c42eb90d6137a174c05b12e50b762bc890321a621a216dc9670b7a197c443890312ea1cbc43886ee85af2a4c51d820d12dd0b4e169828714750b4e143896f041a2a4a163c2c7041a0b2e3748a98858f25bc3898974856f3c0c777823d1e290ace1238eee819b16f41ef80cd03c50ac65b08746855f116488c400b88de002a156c46900150aae235800a8553119c00542918842002a145c41f00150a1e29e800a8117022c005428188ca002a133c46300150966230800a84af117c005424788ba002a11ec45b0015089e224800a8417) (ReplayFast.packedGroup 6 0x373a020ce731d0a359c1568e7d0a360102088c06b1b1e3b1489582ad1e5e146c78940939cf23bb40358de480c31f8c7ef823902421f8c7ef82390fd20e0c0308ec71ce635cc7628de11c6a0ab433882c901263afc28d8ec880c30c946c880611be1019630f8007003e187430c861b02221f8c7ef80651d25044600f861d0cd202ca07bc2311acd02ce7488e931cd63a5411e8073109e3a5c82b8e310a3e3a8200ec61f000e007c30e86190c36199c33485e50c0609ec0d6801d022e3e9c05982bb058a044418e847e81670a7409d87d50dae02cc73987d11d7502ce08b829d02761f6443c87d510f61b5c05987d11dbe3c0c780832500d61b84281912f1bce29ec6db849d0832328a059c1171cf23a1473d8e83047a0c9431c86e11cfa374c53d82f30482412a020c73f1d0d0076301861b0c32187400f861f000e0a7409d87d90ff61f5436b85e50cd209ec0d68667003a25cc3708fa702aa3bb47808e831d8a0aec162823d109e11fc78981d71c810076301861b0c32187400f861f000e0a7409d87d90ff61ee43ea86d70bca19a413d81ad0cce02a40528fa702aa0b1409684b901ea007407b8210803b101c18481b3037a1b846df8e411c3e3bb4020849f07a202cc00e4155860a1b8478087d11d0504ee03282350243334c75a41198576420479240f785863b1202ec61d0cd2017413890bf011d02d608c8e92811f0d84779405d803e199c334805c80cb011c1e5820f1fda3a7c14e8f2680bb187c003861d0c36180c7798e890f5e011c11c87d50dae186c79986191e56187c00382230bca180c4378f310c7619c403587971be61c041a78f351e0e214c4c84051843e0952024c0a3050e255a022c047085100ce14e8426803f06ac13782790c3e187430c86670cd2001c09e805d042a18143ea86d703b219a4333861d04f209bc0d5861f000e00cc028805d0c36059c09e8619042a18143ea86d700ca1f7441482571c2e138c0228219093a007c024808d01e901966bc8e791dbe1b1c3e881cd1dd90176019861f000e06ac13782790c3a1864301851d00ba3bac6bc8e791c720a74129851b1de10176019851d088a014429b861f000e186430d80b500ba3c9c07b81551c39017613780330a3a02d403280510c3e09e430e813d000e06ac30d86690c06181414e87dd070620a4090808f003e10a428d805d09c6074202ece031bf6094c711401f80ba007c191406580ca018c71741218bca180c179808d024203d424e8429069e373427189aa816b00cc028861f04f2187409e80070356186430d8d8d1b2235446af86050652138c09d87db0f82055a019c61f04f2187409e8007035609bc30c861b0cce19a42f48603011600cc0b781c11b1a362430284dd0fba20a4214849d00ba007c10e83230dc201246c780f5213202d20e0c03301160ab473e8f110c0a1f5436b86c71e2642646f4826106220d4431f8fa31e2d00ce0458ee71dd635e473c8605053a1f543ee86d707061b1c77690991bca0c44862863f028e3bc429480328117022c7738d7904ce3b7a045c08b055a095c77d408b9b0208f46c4405183be0704028808a8433187c00381ab04f2187409e86690c32085430287dd1052180c00f84288117187c00381ab04f2187409e86690c32085430287d50dae022c07a421584323baa045c1ab04de09e430e86670cd20764334866704f218740d5826f011608c4363819121020aec128824d0c7e0d4410a821a80a307040ef861f04f2187409e8007035609bc30c86670cd212e411790f300a108be24e860309b208bc11882650fc61b1c0c8908105761f4477f8edf0d9e1812132c8271fbe10a43028eea845f180c6bc822f03b1014613781c104f201c430c861d0c3e04f400381ab0cce19a402882651b1a1b640ec426580e2023411882650432095c14e88db10de3c02132c1b11c7108c673c82571cf508562f486c71f4606460c88eec83b335e46c08d6702161f440e6c2bb2101014630e86190972077c33485611ba202ec0e0861f04f204f400381ab04de199c3018051022e0ec40b5831f04722c243ea87dd0dae0e0c0478d810fa2359a028c0510356186433380dd02d60cec33f81fc8383077c13c861d0c3219a428e81cd0af613e40e08dd10ac1073628e81df0c3e09e430e813d000e06ac13786670cd217940e6849d1fb6146c0ec81df0bca180c10e856109b2085417e8ba10645085680d87dd105210a46bc8e791c72094c77841d98d261dda0e6c66903be147400080f5039a09e42258b80839b19a42f385e5039907060ef80f509f215842e581c0835709bc13c861f0c3a186430d86670cd2180c0038e931d3e0c5474b8e6b1ad2046428e8e3102aa381c0ef81b10a3a38c474d8e930446277428d8ea10e0218fc486822b0d0e178a0aac4e3035605520e8c1ab1c8505be6c882ad1e2902d604683471ad1007e02e849d04de09e430f86190cce19a400380b5052a2f3c4da83cb0faa1b5c0b781d1003e21bc085401f8bce17947ed85bd003e126c28a85ce83a318742f385e5062a3a5c6b482571d2a07367ed91470a2905be334866704f209bc02e80b5072e26b424e85e50b4615c47ed81190cd2199c24e805d0c36187413c85e5135a15c47ed81670c3e001c14a83cb0faa1b5c13786190216420433f83e50632269a085c10b1b02359c7318d8e8217)) (q (ReplayFast.packedGroup 6 0x3bac73c8ef10dbe0ad41398eb50dee0d5a035c0af093a0d240548259000e0adc03590bf063608ec163c23d1df901ae24e82c70552009478e8e7f00d637aa163c49d1e26105c73e8de900d7038c035829523ed0ade7738ee90476434c3a08ef084b302bc24e834904d21bdc17382c5127a2cc40708de51d260c7442e423b863609641548ede839f006c14c83210cd6057e0af801b074a073c23d815e839f3fdc0f4415f85920a6400d83250a56025c11084b502be0e9436a415f80360a640af83250a5a073c08184870115040e30e810283cf087c0f98f9083b70a6408c803515f907562688358835f45942c9411b8d72241400f40fb8036090407d86f5021b0a6419040fb812e0b2407d837f003609040ce81db039e078c1a1801b20f903ee0868621023603ec0ea8097043e088416481af209a43420d7c10d0592046c04b821f044208ec868410d81f6075400d81e7012e087c16481af04420904163810d090a0ada08dc01b01f6025c10f824104420b1c08d42b786f20c6c3a582b6858f1bd449f80af0231046e04b822105921ae407d81d505de006c0f3821f035e02a408d810d0909046e11086b904c6046a0eac097043e0b240d78299003602a41208221064a07541d280af04f218ac1b28263032903ee00d81e503d600f416380fb012e087c1648381a07609fa07dc2c70592025c3ba8313170e087c82a903b003607ac1c382410442165419282990cae11cc37a852b0d6a1cbc1f08fe912ce269c3a7888d113603ea163c01b0482025c10f8221033a1bd430c893f058e19b21bfc0590ee90b1e37a830482df0b1c0b782d686f33afc75a823d1d750dde74a823d1d250dce1088ba086373b9c77d82471e1d001618d800486df3f04002436d889e00121b1c4c300090d865a6800485b70b6c002435586aa00121adc86900090d666ff800482830504002434d8e7a00121a3cdd100090cee21c8004865f459c00241e383c60012146c28d00090cb68d4800486570e3c0024329913a0012081c10300090c9e1bc8004864b0f7c002432386c60012190c35900090c661968004862b2354002430d89da0012182c41100090c0e3c4800485f345b400242f38cbe0012177c62f00090bb6228800485cb0e1400242e3a1be001216ed09100090b468998004859b1e6c00242c98f8e001215fd06700090af64438004854b1ca400242a39012001214fc70b00090a662de800485231724002428f8a9a0012144c55b00090a1e2a9800484cb168c00242538abe0012128c787000909362df80048483175400242358ba60012118c5cf000908be2e680048447172c00242218b4e001210fc5a50009087602589dc84231c24010893e83db3a8c5628f228097001407a873d000a03d4025813701ae04d42d280010b7a45b40f680810a1e03c45d087ff1fba164c1ae893c83db001407a87c70b4a46a4000804b0422275c0b881d703d9084600285bd026e035c09a86dd030e040c25984ab0bca179c49e850b022107b635f8040812b1b9c8c0404b800a03d42d285bd0cbe46a4000804b025a07b424a89d700b603cc23a8919092212ac04a835d022b37b478d8eff098205c479240f39bb23a5474c84c10229025600280f50b4a197c02580d701a604b41d9805b13ae07b424a82bb01b21f1c23a8139175627d414e800704ee084477e8ee913ca288c4fa80f305220a7404a800704d239fa0f6c00501ea012c2d291a90cbe07b44eb89cb00b61b0c74c811582e23a72025c0f5026601d4025820f0b12126408a8057014a00c457582372145045607a820f026603a40158114841f00143e385a50cbe202425d83132301045624882108097001407a813300be169432f80010b7a1f1c025900b095e0014248813301d216f436e820f004208440159009022a08664d88e9c8423275c16782bd13c9083e00280f50b4a41448d441ed8dba03d406c81148287164c279814283bf38e471d82471c790546245815083b30fd413f41d78626436a0d7c62315dd065678f8eef05523c52066c3dd0e2a07b2011d0bf0a123f6a00cc01922e6001200cc019003715540024019832a006c01181e90032025e8d78004804700140ca80cc8037065400d83a31309006e0ca90bf004606bc48191db03c6079400d819d0c8e075a00dc01b0f1a1e4463c88948047148404b87371fb6008c0ebc34f09c1008e0ca91af0f8e07940118ff4806b00747d6401b800a16f400d80050aaa16f401a91990d7100d60028035235d074616b828700a1073676b8eb9048e3af20e0c2c1044106ae3058234832304dc5c3819c82e3007457c416f8e26260a0abccdf0d7e3e7a0aac71305c606a41b440ff8c4a03fa090c3031e21046600e866c822312c430040b39dd63c6c1238efe81270e6453740658dc202d202ec9811d2d007e0b78eee803b007c30f861d0c32186c3338669000e017400e8271217e02d40b38215010a0c9443780410dc229ec030c1710f1501060c88d8e803b187c003801f0c3a186430d86670cd2179400e8ec31dd63c9c74080471fda1f5436b8041035a0d3c6f68fa70221010600f8619003a3b0c30d8f270c3e001c30e8eeb008e3fb43ea86d71d02199c3348eff00e61f440598e59023100763338fa7003a187c003801f0c3a186c33485e50c0601940d6834f1fee04f40308093008204446f08def166e) (ReplayFast.packedGroup 6 0x7c09b804701c500ce08b8eff1b023c040198e7a808f099410f9042803f007c02880650482019c028801f008e04b41948017082e2ab404d812110de017204dc09b00a1011e03380471bd1019e028801f00ce087405486470116072c13c83788153007c08c805080cf014400f80a900cb00e4045405180a2007c032819c80a3027c0ce8047003e3a5c6f48f0f025a426412083291e26005c37184171559011e2ba8067008e092c074801f1dce3a5c16080ff00a217bc32386430c8a3bec1738f131e2e1304597805d1e323c4413b8279000e3afc39f91f91e2a0a543b48cb880a3014407fc04700ce3b9c00f8575013e06b412580e9030a1f8c7ef8e970ca23fbc139800716fa038c788821f0421019e0748135003e0196054806480a3007c08c404781d2011c02880671cf20aa411e8e7f08f639ea033ce79055a359a028c13504e242fc04f40479226027c00f80671cf9007e028832304821bd41a3801f01ea028c023809b0115007e0bd83250152022c09a82c901fe057c2b28019003e046c11281530e2a1be43038a7680a30144071c29904610146120819d013e01ec10f80170391011e12086dd0de611ec023827700a1011e13b812d01c6048408b82711baa001c30780471dcd03fe19782c9096a186c14c87250e0a3fdc29740678c920462032c0a30439010611f8713015500e6323811880530e5415c8689047d009602080650429005e0008683004a088c01480170026019c28c40178052009428e8017005200947e9803910e6061c0b889770232192402082950bde24fc07b876902ce02d4161810b0fc61f947ef87fb02de03fc13a8fe9010a101c180410b81ee010408586c71af106be0de8d50832f386c0de8ec0802f00a401282230002005a094ce7f1d320b0c78e40178d06004c00b91650a3100e6014802504461a0c00086f5002600e4147851920aa061c0338fd3002e4592070c6b714d5021e2018197116d00e6014851d004900a601480fb01e900a6094803904a21bd401282910446021c14781af00522a640708b530e2601d431083430d610386043803904a2009411182910dea04a40148a99035e061c14785370d06000407082cd00ce03f40e740e181561c4c03580e1113e2124275814b032900a60d7828f0a6e082410d8017004e0cac51d8395047e16740708029099e0baa10dc1870002019c0e7c919013106be34180130002019c28a419583be06a4098c2331c35021e01c86f50252009400082230522069c06482cd04021014043847f030d04a6012828f20a9041e74a82471d25029e14d825480eb3c7c1598f028073029c01282910446000401c813100ea041c30c8fad02e225dc08c8649052a24fc03887690ee204a410d804101ee059c39f808504ea02d445d816f827a3d340034129851a21cc3628fe31935041e083818701ea0a2482a40758262091448e80a700720654012807522a204a471e8e1b035205ba094c1af048e3a540948db6835f36d4749812982520ba20cccf051e42091c778419580ea25dc08c8277127e09143b88fe3171504c6012813102df006c07a415d9cf6091c73c41479dd23bf474c8e7f23f237aa098c1a70072009414881ff0191041e0c38ffd20aa21cc5b984f1002e06ba01cc0a7004a0a441118001039e051c0c3806712320a3c00d8c7d004a006c07a828f0522073c01c81ff01560e540708e15035238e201cc02504460a4400080671232051c05381cf030e02640a380a7004a073c0c3812d00360a3c11182910002019c48c8211002e03f4158908d01ea02ac1ca803901c23bb2033c35d00ce4592053c373000200941118291010e009400d80c8810f07bc1668201010210148388514809b06b40ce4025804a013419281da809b00941648131009a03ec043815d033a01ec86980a6809b057404f4025810e057437a82510de208ec012809f00f60b240588c31229e01340d690bf0fae40d40b781950fd611fc83189a6810f057412c86f504a208ec05480f5013e01ec16483251742434c3eb82990a5e021c05581070729021e0cc80a5010d09660ae8211028e2e8404f415d923a08ec82a826505ba0c940ae423b8dea067416490548467385c1238e14839f0c4c43941859e1e3a5c6f488311cf905be7f183b71f5d029e0588195014e03d40518f170e763c3a0a3c6f504220462091c0b90115041e07081471dcd01de14c826500ed027e04f831a81c70ddc74b40c981922f0a06ec53106b50316087896c8173009405782c90692087c04b406b8b3e1d7a012c06b015e009400d832506ca0a641188221059202a40e786b905a6098c77b402580360a6411880af064a0d94110832301f60d1c16480a701520b4c0c28025082e05bc69780b9018a065420586b880d7006c057832506ca03ec16480a900d60c8c1a3818480a30ad402840c581ba038c05d8346813f08ec1638ee880d702a401280af01c225ba012c0af093a0d2405480fb004a09dc03580e1013e1a6c8e982d6813f02bc07d80a9093a0d24012827704f201ac070801901c608cc0838b0107222c12035c49d00d636d415a80c480d73a4c12281231bc90096057849d0692027c00d802500d603c411d406b803602bc24e8349004a027c7878ee9047a03c477e4025815e12741a4801901f6006c0358245082e0ccc01280c504760aa485f90d31dda))) (q (q (ReplayFast.packedGroup 6 0x343c0a0861d0036191401a829905c60694288877321b64034795811f1b86036c00382a11f8628044fe87131e6500360608e451de6023c01d864702fe42fc28d834f1d123cd46f9835f030a08ac03187e701da0032031c063062d0616060808f0a363cd417190bf1d123f74779803b003639140db8ae104563b2c47087e304ea0c7c7ef8413000d05fe04780cd00710306060817f1e323c8c0fd8d9482ff0a64171822f043e1c3200acfdd002a0b8c86d4029857206fc010802882fb061c139826906d61b440ae400380061f620acc2650a9e12b4873411d823a36da04fc09f003605620bdc519032905663ce83a706d504766dd82471b69041e22286dd0de61bd410b8065006e09d4137800701ee0a7445f40af85be2dda045c17b146629041f9801f009a0f741648a3b0e26137c44c889f1eaa1e8414c82f3015e0e6c2a08bcb0eaa14e4397865705aa240c0d1819b019a16dc0ac8785020e1aec200856f00620474388808a82e30d3407a4165a24619f2073c20501ce40a20b1ce311c7a1b8c7204153805e411c54c4151854e277207cc1f1001e153c07c41258eee453a091cdeb1bca091c6f340978036013416e8221012d047e1b6836f0661042612687aa8207440435f86c114c5034610f832c819b2a4406680d1020614dc1cd8109156e0dec0658733125504260848ab0819b0334110832c821303341714103819a090207dca91042625b2068c04d13ad033602689d7019a032c54883dd07360b248ed8ab1190e2a12066c251156d01de147807681172dd4045804d0191022e066804d049a0a9415e80af16ea1ae407d80d10426022a07dc6b90212084c1a540cd809a0e9c5ba80c5a3b60322057c04d01ea0a1c17c409389823782045c0930211016619b816a809b0a6400d82f900b20134164843b2086096c02680590592006c82a90430ef20d2421281e5031e007c0e8404d809a016400d80af018a022c7ee8ff700360a6419288f703d20e947fa40c580b202bc00d847b024502be00d80b90339013600d826509a2141c02c8019053201344978164809b006c02c8299015e0c3402640af83aa007c1b088b902a1013600d81d502c6099426885070d9a013402cc25305920d3406280af03d607a406685290cd6067402c8d8303a503360bb848700b2040a062c34d0592094c057817103c60314168866b1322067448b8442818b094c19782c9015e05c41b19135074a0c9414c852d08aa078c39780cd01f603146c88125023e370482e8df081f7094c19782c902e2078c39780af074a033407d8136819b241411280cd02a503160f1872f04a60b2419780c505ae16dc16d897d16b212da07dc253015e05c41b183a5064a0a64296844503c61cbc04b8595069a0b2419780fb20a6356409a80e902fa28cc1f98a41182e22647aa87830b6e28e20bec72f070e16542dd86ef115622b4457889b0f421e8c0ba8c17156e0a7c24984cd17ae1d3a0baca99151e2db4537417184a600f41a682c9015e19ac1c0819c82731ccc1bd405d80ba06a409c416f849a42840ff8195076e0f0c0968c2502d504e609c8d5e82c306f40984139827238ea043c403010e08020afce3902fa357a08dce151aa2095c70b40eb886e29dc3898a7c80bb017470d406581d6046a02ec05d1c2d015602a91370a26410c28e8135000201f40ba8773052201540c4806482730a0471e41218efa1bda083c9cb041228b2027c2c30f79012e189913680230a1c008804b127a04d484c8187050e012c49e86dd06260c2a025c28700221b7443781190c8e075c01240118dba0a1c0258011009e09e401a81191d863ca48ec8476809f02cc1ba893c8097012c008c011127a0a1c02791370dba3e9a025c28700961ae4090810680071ee400141218dba09e401a886f08ae038c37091911d21038e762873f1e59012e36e82870042006c025810704f209c401a886f0232476418183b9076e05ac1be840d0f3a1b840718e0e820f0a1c04e893d02421b940788106824324f4143801b014a012c7748e99024209cc13683a7000e39fc1a88b7d0faa1b5c3df82611dfa42646f541219d82065c0d9907b1c79046e0d78d7281d706ec0e38e0a81c7062c15382fb04a900de0718037042a046c386821f21b601542c1812101d608d2090cd8d006e3bfc1338f1081d7038c01b821502361c3410f90db00aa12ec2c780591b1a33fc0758dbd1c3a06ec092801b128d046e08d8d8d04ce0a3c788411b806e3bfa075c29103ae04dc18984f10ee63102071c0371b1a3c6c1408efe806f038c01b81611e35038e01b8647217e3fdc1a780e31bda046c00d8171059a0b9c09a820301d5046e6c682ad1e2103fe14782490d7209ec0f083a681c7038c08b82990c8e0d3c7ee862d046a087c2b840e385c63fdc7ee90bf0482146c00d8f290eee36747408e3f1c3a0d7c1da4037806e3c6c7758fdd002a0b2486d40379b1a3bac07180370a3a080a071c1fb1e2100de0fd8f1100360a3c28d851d201a3ca471f80071d4e42fc031860b1d020d7c11587e30fce3f7c8498239224a05fc18f8e1d027200da033c01f0036019a054cec503863b0a04dc1071d31019e171821d05720cb48ed822115762ad4561825d151501962f2811900a101761408d5080a33c1c6ca82811e45011e1cd83931695007e023801f05320b2417c8348808f) (ReplayFast.packedGroup 6 0x24f41aa803b1116015c7aa816f02f20bc417a815a801700fc14c801f0a6e025c005809b030e0a3c00680a5013a0944007812d007600cc6f3804f1266034c1d9805100aa14d40ef872f03ee27944f489ef080e0dea02ac00b007e061c00f800f009e025c05280d300a200cc28f890b16e23c12028c01f001600fc0c3800d014a003c096804f01a60ecc128809d0a9e00ec1118f49126602cc37b828f01361b7414c8117008202ac03a90350db60aec028813f02c204c41b5814d04e6183c00340518d7214d43328c98809f00fc0058187001e04b40068001003e088c04e828f0532025c07a804f1232026456381f3131205ea027c00b007e061c007800d013a00ec0904033801600fc0c3800d013a003c01d8033016500ee000801f04460a6400b84ad0c0100ce0198247007e002c0c3800f025a048c04d86dd022e00ec1b58407009e39fc13489c5000d013e036864110cd00ee01f800b030e003c096809b04e609b4003829d028d00ce01f800b030e003c0968123001a026c36e81171dd218cc0be800700661bc4059829d0076101c1b5826d1cf20704188403b807e002c04d8187001e04b4091801f001a1b740be800701660a743058251051e045c730830902ba1fe41368fdf0356028409d40339dda1304066400f801600fc0c3800d01361b7408b800f0de20334019827304d20dac203803b0416089c028824702ba013c7764051822e3c748768e7e8077007c005803f030e003404d803304e60dac2038269001e1bc436e81171e0239ec87682c300de0c1c0ef87f70a3e1b5c12781988067001c01f800b030e003400780170756026c053811c801f00fc0058187013a003c00f800d0266000411180a5051e0a6404b86f7097219ec07a85190b26460c0ca400b80a21bd4019827701be002c15a85fb04a9002e01980df04f209c4044801f051e014437a86f30cae1b7429b8117018604b4173803b058a033408a80f3080e0a743078b2515d2010c0058243164100ce02886f5007e02d409b8135006e02dc019805d00aa021413a806300be1a6c06a8aeb0729018e01f8051026e04d402e8055010a09d437a8037016a45e402fc105000d017602e801f00a204d409b80b70dea00dc01f80b5051e0944111801d012e03d48bc89331e92035c066815307d616dc07f805f080e021413a839f08e214dc4fe89f30272280202fc01f051e00fc14c80971532288c88187131132059c7aa84b521ca14d44858a1480bb014437a8037026a04dc01f80b5012e09bc1358085080e015407a917908e227d2019c135026e00fc04b849d01ea00cc1378059810a01560d981bd02be0d4c08d4033812e127407a80510dea00dc01f80b50de6045c019815f00e206cc0428275045203dc06380068067025c24e80f5026a04dc01f835300aa021413a803280ab025c24e80f5070e0192019c03f016a014437a86f3022e001c083803280a300fc025c00d011d00fe01f801f1ffa0c4c19d403f80a2007c01f829900020c4c2c680950cfa135c0698098807f007c0008051216a0a641898063043e017c04b81e70e3a0154806804b076217a4033805d0dba06e437b80e70d760aec03e84bb026616440748293015e2d84170827d00b218c47d1853502e600fc0208097028a28ec38989ee807f045c01f8e9f00f6001a03ec4ab0ee604441e283cf18ad01ee3088dc0807f045c7548e671e7a371c01f860e80bb0a6400080630626079c02a804b00ba019e14c91db046e262a02ec05f00020a64028801f216a1c7402a804b012e08742f385e500ba00440cf804100b63c7a02ec0970572087202ac28f003d014614c800100be007c09b813500a21dcc07c807f04fe0a3c806405180be04dc362809700a2087437b81350626007c27884d700962d846994051826e0a64000806300be0c4c00f809700a21abc3b9805523060172028c135012e2dbc02880f880c7007c14781930095017e00f828f03ad014603e8b728077033475d80931d8900e60758e430352388200ac6410c7a3a1a006c241015a003400a8ef2801b003428e8f07048e3c8c028800d0a3a00e404b849d05c603d405281bd2016389201ccf07048e3c8c01c805080070a6c00190c680733c1c1238f2304ee001c30b8ea3022e00e46e1812d1be609c4203806d16163a2414c864123f22d7c17287bd052a3cac36e897680733a8c08b829b00063f12006c00d017200e406880f4807300e40068241007639140d481b31d9609e402f807b22a2389202fc0b9032a0b8c0924039801a019c05e90990122003405e8327003e04b4107800100ce017c28a82210072018c49f81ac817b025c01d82e3059a0a6417280bd01e9024623d86fa80cf0a64171809700760034722832d05ca15e411080f5035206cc29a80510262073489a8f3300ce1bec3258041005603ba033c03b001a391404b829905ca03d40d9832d00a20b8c0e6806304421ad40b780bc80c707b437e806680a309e4765403b801a005614c82e305ca0d22006c0c1001a195c02880151b2a0aac779851b1e6a1cec0488f32802b003432b8051018200043288d9505563bcc6878f35137617942f884fb23b21c9421d822106de12a428a400d9b2a03040008e451a1e3c8c00681831c4a2b840a080151e0e00ec79a80630c9207147444063802a20d414c82e3034a059429a403b8002)) (q (ReplayFast.packedGroup 6 0x359c3208073055e01cc6b488370f86004a010c00d000e003c0bb401f9b12072c6b94017812e03d400ac34d0005004e3e88e590576044c6c74011801a0224001801104ca087c4a2813680230bcc001400f8cd6000a006c2870005002e0038d810006025c09a813700160a1c1b3821c801706c40dd8e3b06a6385a003c0ad0007003c0068001003e088c04e80a500160a645d0850f0ffe164c0018099017e00ca001c01f001e00340058ba10bde0a3c000822305320b64001802104861e2a001c01f001e0034111800100160a645d085ef05b2009c2f2850f013a42fc28e8fdd014a000c13e8249067e05240a583450016003c04e801f0a3a008c0788fdd012e004410e8007169e06cc0b14007812e004410e800f00162e842f280a5013a3f7485f827d049203c40fc8013000e0ae2008c01f001e00340058ba1014a02747ee800104460a643ff850f0b2603c437b84ad026603a414c801f001e06e40a9809d001603c47ee86f70d06033428e8023002a033414c81b90062007c147801f053206e429b80970596274453f80831525000e00f800f001a088c000800b05322e842f782d9004e027405287ff0a1e164c28e809700220cfc1cf81490682052c0098683095a04cc0748003037203340a98015005600b40188025001e0034000801f04460a6404e80a500162e843ff850f0b2612441478445012e288c2db8016804b003c0068001003e088c14c809d014a002c5d087ff0a1e164c248828f088a14dc02080ab004a01aa018c02d0056007c147803100820b541b480aa8063003c0068001003e088c14c809d014a002c5d087ff0a1e164c248828f088a025c2db801713b100b6015801d812e08fc4ef401582a6003c0068001003e088c14c809d014a002c5d087ff0a1e164c248828f088a14dc00a801d005a038412a402d919a009644f88490b3e1c4c8d18016803b095435b8a64802f3f548814015803e0a3c04b8a9913a229fc12e8a928007007c007800d044600040058299174217bc16c809d014a1ffc28785930022025c28e8027067e05241cf8341002612b41398003000f007c007800d00162e84015800104460a6404e80a50ffe143c2c984ad026603a40038255152e29a435b8ab4800f05e4007809d001603c485f8fdd00b604a2001c097043a007c007800d044600040058299174217bc16c849d013a3f7401f81170572016c74c8dbb1dd2000c0034013801e0274005800d03920182008c01f051e025c14b83a6801f002c00f8097026e04d405b80812132003c28e8ba1217e0a3c28785f10bca09fc1418481006200440ec816b04921cac37b802100720872008c335067a0522007c00b097e04d2005c0970016087400781190022084400a8037005200fc005800f10de04640088211002a009405a8013004200ac0938a96802b004c11087570016003c08c80110bde0a64052809d0ffe005400b8133120e32444414017853202940088013002a021c01082210eae04b4072804f05990056007800b02320044108886f012e087406582b900521ea2009c00b007e1e2c025401180160a64172878b0016003c01f80110972005409b829910de09e400982e5006a1da435f80e31e5d0056005800f023200fc00884b9026e09e400980a50d06192404b821d002a032c74880a91ce60b0c0bc40158532032c04380468027003c0058011026e029414c803f054612642c48035012e087425282b88023007c005800f10de034c0088017002a000406b821f023219242f8801d007e0a6404b8007005a0a1409e810b023644c43f181671fbe18543028239002600dc18f84ad028500b600a80070016003c0698011002e000406b821f0232192401f8299013a04b404c87ff09ae164c256802d027e385c70a8e031c3a2d7c6e6402d8016003c01a82990a69005e007800b012e087401f80b504f20264748840d036604fc7184011801e025c005821d007e004405a81bd04f23a4200ac00f012e002c10e803f04ee09d402c81348023052c007809700160874008827704ea0192008c00701ae0364005800f10de087c08c8649007e0a6412a829d002600447768cbf1dd612b42c984d7005a040a008c013000e010c0a5849d001e002c08c864910de00fc14c8617002201142ed882310561b5c3cf810b0472003413c809d063e31b41ce8ec302b24762008c043001e002c08c864910de025c10e803f029e08e43ea86d70216003404e812d00760b1477f87d11d01003e04b800b043a00fc00f81170136061c147800d014a088c000800f0a3e402c0b0813106d609cc1368011063e0e7c027823701560ae402d814d002e127477e80071dd239fc00a828b000608e408e87d5025a1b5c1888122802f00fc0078187014a007c00682230002025c005821d051e402c0b0836b00220e7c0278237002e00a4059404f803e025c01381f3186e146407e8033817604ca008c03f003e0a3c04b800f030e029480581310a260034000800b0532054404f80111216079c00b400f807e061c04b800b043a007c0ef81b3032a02941478299230614d4397800f00560ae41aa888b1eaa1dfc065400f807e025c005821d003e061c0ef81b306d60a3c04d800f05722a5c0b78126801f002c14c803f003e061c0068097043a0654052828f230614d40ef81b306d605ac1cf90e10e5e31f4013809d0136) (q (ReplayFast.packedGroup 5 0x9543568069061e2e7c38383390e55003e00e802d03ea00bc019801500b600a41ff86bf1f4a106c06788af02e600ac3d18169088a003c4e88043003602e400c80dd1b3100560148033005e007401683ff1f2e05c400a8a8e806707d4019401d83ea00da005c03b003e00d2003c00700390016002801c80130074004800a8007000c07d404380060b4a020c00910dd00fe00489dc807b000c00481fc8077002417b801c8073000c0048100806f043c00e4035801204bc00e4033803a0024116403180120432017c207003900b6076801c805704ac00e4029841a0072013c213003900960048a9680470bf400e401f85fe00760018967012e000c00f91db0012000c00e897312d6008c1f984bd0d1e25b2011c009000625cc4b2831912c1007614c82f9003a009414780090006006c4b9828723b6063401380fb00462592013c009000606344b9895512a2008e66f90fb00450096001801b003f251c00f82090039008e004800312e6016c39980490ea5008600180c8803f000c4ae401d8006259a00bc0090f15005614c831480270a64152401180120c12007c28f06c100260088009001e29fa008c011009a004c8ed90648027002402689cf04260046001800912ca003e001804d01890026009800904260a6400983910022013407a82f90a6e1ccc16489d906f6277a004c2990006004c1c88011009a002407a895b05f214dc399837b051e255a004c003002225d4164801307220d44007854100120dea009c04d13a2004c1648a92802700440aa8a9880230a6415e400d80060032003c5b70d7e060442191491466001c52e4005952221043d1889b115e1afc7d280050752268454c40058eae20fc440807904aa1e8c4578841100a12743bf8fa51ebe210c397840f07520ebc5198a5d05a200140f780f515261774537818b02d9003e001896f04262a4a004c003001100361fd80b08017000c268828f034e0234051805b00ee076c6cb400781d212f2001c003012e05c400682c90156000c00380cd001e1aec14c8287069a0bcc197832501160e542be857f003a08242dc84931ec244f4455805314fe226c52e817522061774017400780060d34003800f001a000c014800b06e20a1c272400f8022003c00380130dee0b2400182870321004e0038137001a000c04b821d050e0d3417982c9033a1c440148775057224ec74d4011860a000a006c01500060a1c8ed824d064200342bc802b0006097c0ee8003012e0e9c056866b16ea2e9409a8711216100360018287057d002e00380110016005c006801e8017000c0568017001a00446c4800b036a357a005c00d004200440058003007a) (ReplayFast.packedGroup 3 0x8803100060014000801b007e016c07a8f23002e3a6401e803900560bb4356800d1b150016001801b007e016c00240018006006c000803d0082086401f40018006006c01f805b00020016001800f007e27944f3801f02ad000608484bd01d2000c0f7801b01ea087c01f800103421464248800507f21f844eb4005800600fc50c82cf1429000e001800700120012003c0130005001601380248007001410f8003002e0cb2001c003000b009c54780251522001400340038006069c0104003a3b60d340138a7f004a0fe4005805b019e000a005c00b0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31527 : (runProg 6 (evenMask 217) (s31527,get4 s31527 0) p31527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4964,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6198,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z7216,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1039 84),(R (R Z5128 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,(R Z6452 u88 88),Z1860,Z1860⟩,⟨Z2731,(R (R Z7607 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z331,(R (R Z4172 u14 14) u78 78),Z331,Z331⟩,⟨(R Z1222 u20 20),Z5447,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2180,(R (R Z6612 u40 40) u104 104),Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R (R Z7772 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z537 u43 43),Z4777,(R Z537 u43 43),(R Z537 u43 43)⟩,⟨Z1410,(R (R Z5998 u40 40) u104 104),Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R (R Z6848 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 (R Z803 u14 14) 16),(R (R Z5004 u96 96) u103 103),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1727,Z6258,Z1727,Z1727⟩,⟨(R u113 Z2553 113),(R (R Z7269 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3877,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1114,(R (R Z5152 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1946 u40 40),Z6500,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2774,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z359,(R Z4378 u96 96),Z359,Z359⟩,⟨Z1316,(R Z5533 u96 96),Z1316,Z1316⟩,⟨(R u107 Z2229 107),Z6656,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2990,(R (R Z7806 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z557 107),Z4822,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1442,(R Z6054 u88 88),Z1442,Z1442⟩,⟨(R u45 Z2337 45),(R Z6882 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z923 84),(R (R Z5071 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1762,(R (R Z6370 u40 40) u104 104),Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R (R Z7373 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,(R (R Z4049 u14 14) u78 78),Z244,Z244⟩,⟨Z1154,(R (R Z5185 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1996,Z6542,Z1996,Z1996⟩,⟨(R u63 Z2796 63),(R (R Z7706 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4634 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R Z5606 u96 96),Z1349,Z1349⟩,⟨(R u60 Z2258 60),(R Z6712 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3060 60),Z7840,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z579,(R Z4881 u103 103),Z579,Z579⟩,⟨(R u93 Z1489 93),Z6092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7013 u40 40) u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R (R Z5106 u14 14) u78 78),Z979,Z979⟩,⟨Z1826,Z6410,Z1826,Z1826⟩,⟨Z2660,(R (R Z7544 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z296,(R (R Z4138 u14 14) u78 78),Z296,Z296⟩,⟨Z1194,Z5296,Z1194,Z1194⟩,⟨Z2152,Z6576,Z2152,Z2152⟩,⟨Z2844,Z7734,Z2844,Z2844⟩⟩,⟨⟨Z500,(R (R Z4754 u14 14) u78 78),Z500,Z500⟩,⟨Z1381,Z5772,Z1381,Z1381⟩,⟨(R Z2294 u124 124),Z6772,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z611,Z4922,Z611,Z611⟩,⟨(R u29 Z1507 29),Z6154,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),(R (R Z7120 u40 40) u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z783 16),Z4970,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1628 u64 64),Z6206,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),Z7239,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u29 Z1044 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u104 104),(R (R (R Z6464 u40 40) u88 88) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2748,(R (R (R Z7611 u40 40) u64 64) u104 104),Z2748,Z2748⟩⟩,⟨⟨Z343,(R (R Z4183 u14 14) u78 78),Z343,Z343⟩,⟨(R Z1227 u20 20),(R Z5465 u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2184,(R (R Z6620 u40 40) u104 104),Z2184,Z2184⟩,⟨(R u113 Z2933 113),Z7776,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4802 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1414,Z6018,Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R (R Z6856 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5031 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z6272,Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R Z7292 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1127,(R (R Z5158 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1956,Z6512,Z1956,Z1956⟩,⟨Z2778,(R Z7675 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z367 16),(R Z4390 u103 103),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1327,(R Z5543 u103 103),Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z6672 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2995 u124 124),(R (R Z7810 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4836,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1468 29),Z6062,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),(R (R Z6951 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,(R (R (R Z5091 u14 14) u78 78) u96 96),Z934,Z934⟩,⟨Z1772,Z6384,Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R (R Z7493 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z4072,Z270,Z270⟩,⟨Z1167,(R Z5227 u103 103),Z1167,Z1167⟩,⟨(R Z2001 u40 40),Z6552,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2807 63),(R (R Z7710 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z455,Z4734,Z455,Z455⟩,⟨Z1355,(R Z5653 u96 96),Z1355,Z1355⟩,⟨(R u60 Z2262 60),Z6743,(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z583 16),(R (R Z4906 u14 14) u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1493 93),Z6106,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R Z7026 u64 64),Z2467,Z2467⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1018 84),(R (R Z5111 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1833,(R (R Z6418 u40 40) u104 104),Z1833,Z1833⟩,⟨(R u84 Z2670 84),(R Z7563 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z300,(R (R (R Z4147 u14 14) u78 78) u96 96),Z300,Z300⟩,⟨(R Z1198 u88 88),(R Z5420 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,Z6588,Z2159,Z2159⟩,⟨(R Z2862 u64 64),(R (R Z7742 u40 40) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4758 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,Z5845,Z1385,Z1385⟩,⟨(R u45 Z2301 45),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3195⟩,⟨⟨(R Z616 u80 80),Z4930,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1535 93),Z6170,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z787 16),(R Z4980 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6228,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z7245,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z163,Z3861,Z163,Z163⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5140 u14 14) u78 78) u96 96) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z6478 u88 88),Z1871,Z1871⟩,⟨Z2757,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z350 u103 103),Z4314,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1278,Z5492,Z1278,Z1278⟩,⟨(R u107 Z2218 107),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u60 Z2949 60),(R (R Z7798 u40 40) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z546,Z4809,Z546,Z546⟩,⟨(R u60 Z1420 60),Z6030,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),(R (R Z6860 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R (R Z5061 u14 14) u78 78),Z883,Z883⟩,⟨Z1752,(R Z6290 u64 64),Z1752,Z1752⟩,⟨(R u49 Z2577 49),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z189,Z3885,Z189,Z189⟩,⟨(R Z1142 u88 88),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,Z6524,Z1968,Z1968⟩,⟨Z2782,(R (R Z7687 u64 64) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4428 u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1331,Z5568,Z1331,Z1331⟩,⟨(R u107 Z2239 107),Z6692,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7814 u40 40) u64 64) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4854 u96 96),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1474 29),(R (R Z6072 u40 40) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2384 45),(R Z6978 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),(R (R Z5095 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1791 u43 43),Z6392,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2615 113),(R (R Z7514 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z276,Z4096,Z276,Z276⟩,⟨Z1172,Z5242,Z1172,Z1172⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6560,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7716,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z480 u14 14),Z4739,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1360,(R Z5682 u103 103),Z1360,Z1360⟩,⟨(R u107 Z2272 107),(R (R Z6756 u40 40) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z594,(R (R (R Z4910 u14 14) u78 78) u96 96),Z594,Z594⟩,⟨(R u93 Z1497 93),(R Z6122 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),(R (R Z7087 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1025 84),(R (R Z5117 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1846,Z6428,Z1846,Z1846⟩,⟨(R u49 Z2682 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,(R (R Z4156 u14 14) u78 78),Z314,Z314⟩,⟨Z1205,Z5427,Z1205,Z1205⟩,⟨Z2164,Z6596,Z2164,Z2164⟩,⟨Z2868,(R (R Z7746 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4763 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z6830,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3199⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4952,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z6182,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R (R Z7149 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z797 16),(R Z4994 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6242,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3873,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1102,(R (R (R Z5146 u14 14) u78 78) u96 96),Z1102,Z1102⟩,⟨(R u109 Z1906 109),(R (R Z6490 u64 64) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z354,Z4330,Z354,Z354⟩,⟨(R u93 Z1292 93),Z5522,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2222 107),Z6644,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2965,(R (R (R Z7802 u40 40) u64 64) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z551 107),Z4816,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1429 60),Z6046,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6865,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z907 u20 20),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z6360,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R (R Z7354 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3980 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),(R (R Z5173 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),Z6534,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,(R Z7696 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z406,(R Z4516 u96 96),Z406,Z406⟩,⟨Z1342,Z5593,Z1342,Z1342⟩,⟨Z2253,Z6704,Z2253,Z2253⟩,⟨(R (R Z3047 u124 124) u127 127),Z7821,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z574,(R Z4868 u103 103),Z574,Z574⟩,⟨(R u93 Z1485 93),Z6084,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),(R (R Z7009 u40 40) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z968 84),(R (R Z5102 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1818,(R Z6400 u64 64),Z1818,Z1818⟩,⟨(R u60 Z2633 60),(R (R Z7540 u40 40) u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z289,(R (R Z4130 u14 14) u78 78),Z289,Z289⟩,⟨Z1190,(R (R Z5260 u96 96) u103 103),Z1190,Z1190⟩,⟨Z2136,(R Z6568 u64 64),Z2136,Z2136⟩,⟨(R (R Z2838 u103 103) u127 127),Z7730,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z485 u14 14),Z4747,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1370,(R Z5733 u96 96),Z1370,Z1370⟩,⟨Z2279,Z6766,Z2279,Z2279⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z601,(R (R Z4914 u14 14) u78 78),Z601,Z601⟩,⟨(R u29 Z1501 29),Z6134,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1035 84),(R (R Z5122 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R Z7589 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,(R (R Z4163 u14 14) u78 78),Z321,Z321⟩,⟨Z1215,Z5441,Z1215,Z1215⟩,⟨Z2175,(R (R Z6604 u40 40) u104 104),Z2175,Z2175⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7758 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z533,Z4771,Z533,Z533⟩,⟨Z1406,(R Z5982 u88 88),Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R (R Z6840 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3207⟩,⟨⟨Z750,Z4957,Z750,Z750⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6190,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2516 113),Z7177,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z774 u80 80),Z4967,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6200,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R (R Z7219 u40 40) u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5129 u14 14) u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1864,(R Z6456 u88 88),Z1864,Z1864⟩,⟨Z2734,(R (R Z7608 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z332,(R (R Z4174 u14 14) u78 78),Z332,Z332⟩,⟨(R Z1223 u20 20),(R (R Z5456 u96 96) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2181,(R (R Z6614 u40 40) u104 104),Z2181,Z2181⟩,⟨(R u113 Z2921 113),(R (R Z7773 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z538 u43 43),Z4782,(R Z538 u43 43),(R Z538 u43 43)⟩,⟨Z1411,(R (R Z6000 u40 40) u104 104),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6849,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5005 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,Z6260,Z1734,Z1734⟩,⟨(R u113 Z2554 113),(R (R Z7270 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z3878,Z178,Z178⟩,⟨Z1116,(R (R Z5153 u14 14) u78 78),Z1116,Z1116⟩,⟨(R Z1947 u40 40),(R (R Z6502 u40 40) u104 104),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2775,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z361 16),(R Z4380 u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1321,(R (R Z5534 u96 96) u103 103),Z1321,Z1321⟩,⟨(R u107 Z2230 107),Z6660,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2991,(R (R (R Z7807 u40 40) u64 64) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z558 107),Z4824,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u84 Z1447 84),(R Z6056 u88 88),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2356 109),(R Z6883 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z5088 u14 14) u78 78),Z926,Z926⟩,⟨Z1763,(R (R Z6372 u40 40) u104 104),Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R (R Z7374 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,(R (R Z4050 u14 14) u78 78),Z247,Z247⟩,⟨Z1155,(R (R Z5188 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z1998 u40 40),Z6544,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2797,(R (R Z7707 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),(R Z4643 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z5633,Z1352,Z1352⟩,⟨(R u60 Z2259 60),(R (R Z6723 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3061 60),(R Z7845 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z580,Z4887,Z580,Z580⟩,⟨(R u93 Z1490 93),Z6094,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R (R Z7015 u40 40) u64 64) u104 104),Z2435,Z2435⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z982,(R (R (R Z5107 u14 14) u78 78) u103 103),Z982,Z982⟩,⟨Z1827,Z6412,Z1827,Z1827⟩,⟨(R u84 Z2661 84),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4142 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1195 u88 88),Z5303,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z6578,Z2156,Z2156⟩,⟨Z2847,Z7735,Z2847,Z2847⟩⟩,⟨⟨Z501,(R (R Z4755 u14 14) u78 78),Z501,Z501⟩,⟨Z1382,Z5807,Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R (R Z6798 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z612 u80 80),Z4923,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z6156,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z7127 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z784 16),(R Z4971 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6208,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7240 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z150,Z3858,Z150,Z150⟩,⟨(R u93 Z1070 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,(R Z6468 u88 88),Z1868,Z1868⟩,⟨Z2749,Z7614,Z2749,Z2749⟩⟩,⟨⟨Z347,(R (R Z4184 u14 14) u78 78),Z347,Z347⟩,⟨Z1254,Z5476,Z1254,Z1254⟩,⟨Z2185,(R (R Z6622 u40 40) u104 104),Z2185,Z2185⟩,⟨(R u113 Z2934 113),(R Z7786 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z543,Z4804,Z543,Z543⟩,⟨Z1416,Z6022,Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R (R Z6857 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5058 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z6278,Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R (R Z7312 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,⟨Z1131,(R (R Z5160 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1957,Z6518,Z1957,Z1957⟩,⟨Z2779,(R (R Z7681 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z370 16),Z4406,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1328,Z5547,Z1328,Z1328⟩,⟨(R u107 Z2236 107),Z6676,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2996 u124 124),(R (R (R Z7811 u40 40) u64 64) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z567,(R Z4838 u96 96),Z567,Z567⟩,⟨(R u29 Z1469 29),Z6064,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6952,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z5092 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1787 u43 43),Z6386,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u113 Z2612 113),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4080 u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1169,Z5230,Z1169,Z1169⟩,⟨(R Z2002 u40 40),Z6554,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2810,(R (R (R Z7711 u40 40) u64 64) u104 104),Z2810,Z2810⟩⟩,⟨⟨Z459,Z4736,Z459,Z459⟩,⟨Z1357,(R (R Z5655 u96 96) u103 103),Z1357,Z1357⟩,⟨(R Z2264 u43 43),Z6745,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u16 Z584 16),(R (R Z4907 u14 14) u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1494 93),Z6114,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,(R Z7033 u64 64),Z2473,Z2473⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),(R (R Z5113 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,(R (R Z6420 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u84 Z2673 84),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z308,(R (R (R Z4148 u14 14) u78 78) u96 96),Z308,Z308⟩,⟨(R Z1199 u88 88),Z5421,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,Z6590,Z2160,Z2160⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7743 u40 40) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4759 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1388,Z5848,Z1388,Z1388⟩,⟨(R u45 Z2302 45),(R Z6826 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3196⟩,⟨⟨(R Z617 u80 80),Z4932,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,Z6172,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R (R Z7146 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z794 16),Z4986,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6230 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z7246,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1091,(R (R (R Z5141 u14 14) u78 78) u96 96),Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R Z6480 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R Z351 u103 103),Z4318,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),Z5499,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2219 107),Z6630,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u60 Z2958 60),(R (R Z7799 u40 40) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4811,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1423 60),Z6034,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2328 109),(R (R Z6861 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R Z904 u20 20),(R (R (R Z5062 u14 14) u78 78) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1753,Z6350,Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z7342 u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R Z1143 u88 88),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z6528,Z1969,Z1969⟩,⟨Z2783,Z7688,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4444,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1333,Z5579,Z1333,Z1333⟩,⟨(R u107 Z2240 107),Z6694,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4855 u96 96),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1477 29),Z6074,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6984 u40 40) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),(R (R Z5097 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1799 107),Z6394,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2616 113),(R (R Z7523 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,(R (R Z4122 u14 14) u78 78),Z277,Z277⟩,⟨Z1173,Z5245,Z1173,Z1173⟩,⟨(R u109 Z2116 109),Z6562,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2835 u127 127),Z7720,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4740 u96 96),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1363,(R Z5718 u96 96),Z1363,Z1363⟩,⟨(R u107 Z2273 107),Z6757,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z595,(R (R Z4911 u14 14) u78 78),Z595,Z595⟩,⟨(R u93 Z1498 93),Z6126,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7099 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1029 84),(R (R Z5118 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1847,Z6434,Z1847,Z1847⟩,⟨(R Z2705 u61 61),(R (R Z7580 u40 40) u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z315,(R (R (R Z4158 u14 14) u78 78) u103 103),Z315,Z315⟩,⟨Z1209,(R Z5432 u96 96),Z1209,Z1209⟩,⟨Z2166,(R Z6598 u64 64),Z2166,Z2166⟩,⟨Z2871,(R (R (R Z7747 u40 40) u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z512,(R (R Z4764 u14 14) u78 78),Z512,Z512⟩,⟨Z1396,Z5962,Z1396,Z1396⟩,⟨(R u45 Z2310 45),(R (R Z6831 u40 40) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3202⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4954,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6184,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2513 113),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 (R Z798 u14 14) 16),Z4997,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1712,(R Z6248 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R (R Z7266 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z172,Z3874,Z172,Z172⟩,⟨Z1107,(R (R Z5148 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1920 u103 103),Z6494,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z355 16),Z4354,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1293 93),Z5527,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2223 107),Z6648,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2978,(R (R Z7803 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z554 107),Z4817,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1432 60),Z6048,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2332 45),(R Z6873 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z920 84),(R (R Z5066 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1759,Z6362,Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R (R Z7362 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3991,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R Z5174 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z6536,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R (R Z7697 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R Z4538 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R Z5598 u96 96),Z1345,Z1345⟩,⟨(R u60 Z2254 60),(R Z6706 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3054 60),Z7830,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4872,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1486 93),Z6086,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7010 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z969 84),(R (R Z5103 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1820,(R Z6402 u88 88),Z1820,Z1820⟩,⟨(R u60 Z2642 60),(R (R Z7541 u40 40) u104 104),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z292,(R (R Z4132 u14 14) u78 78),Z292,Z292⟩,⟨Z1191,Z5283,Z1191,Z1191⟩,⟨Z2144,(R (R Z6570 u40 40) u104 104),Z2144,Z2144⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7731 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z488,Z4749,Z488,Z488⟩,⟨Z1374,(R Z5736 u96 96),Z1374,Z1374⟩,⟨Z2281,Z6768,Z2281,Z2281⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z605,(R (R Z4916 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 Z1502 29),(R (R Z6138 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z7111 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5123 u14 14) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1854,Z6444,Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R (R Z7597 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z323,(R (R Z4164 u14 14) u78 78),Z323,Z323⟩,⟨Z1216,(R Z5443 u96 96),Z1216,Z1216⟩,⟨Z2176,(R (R Z6606 u40 40) u104 104),Z2176,Z2176⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7769 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z534 u43 43),Z4772,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6841,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3208⟩,⟨⟨Z767,(R Z4958 u103 103),Z767,Z767⟩,⟨(R u29 Z1567 29),Z6192,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z7180 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,(R Z4968 u96 96),Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R Z6202 u40 40) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R Z7227 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z5130 u14 14) u78 78) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1865 u104 104),(R Z6458 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2737,(R (R Z7609 u40 40) u104 104),Z2737,Z2737⟩⟩,⟨⟨Z334,(R (R Z4175 u14 14) u78 78),Z334,Z334⟩,⟨(R Z1224 u20 20),(R Z5457 u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2182,(R (R Z6616 u40 40) u104 104),Z2182,Z2182⟩,⟨(R u113 Z2927 113),(R (R Z7774 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z539,Z4799,Z539,Z539⟩,⟨Z1412,Z6002,Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6850,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5007 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z6262 u40 40) u104 104),Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3879,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1117,(R (R Z5155 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1948 u40 40),(R (R Z6504 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2776,(R Z7668 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z364 16),Z4382,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1322,(R Z5535 u96 96),Z1322,Z1322⟩,⟨(R u107 Z2232 107),Z6664,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2993 u124 124),(R (R Z7808 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z559,(R Z4827 u96 96),Z559,Z559⟩,⟨(R u84 Z1453 84),Z6058,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2357 109),(R (R Z6893 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z5089 u14 14) u78 78),Z927,Z927⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,(R (R Z4051 u14 14) u78 78),Z263,Z263⟩,⟨Z1158,Z5208,Z1158,Z1158⟩,⟨(R Z1999 u40 40),Z6546,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2803,(R (R Z7708 u40 40) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z446 65),Z4656,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5636,Z1353,Z1353⟩,⟨Z2260,Z6726,Z2260,Z2260⟩,⟨(R u60 Z3062 60),(R Z7851 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z581,Z4899,Z581,Z581⟩,⟨(R u93 Z1491 93),(R Z6098 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u16 Z2448 16),Z7017,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R (R Z5108 u14 14) u78 78),Z988,Z988⟩,⟨Z1828,Z6414,Z1828,Z1828⟩,⟨(R u84 Z2664 84),Z7547,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4143 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1196 u88 88),Z5305,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,Z6580,Z2157,Z2157⟩,⟨Z2853,(R Z7740 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z505,(R (R Z4756 u14 14) u78 78),Z505,Z505⟩,⟨Z1383,Z5809,Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z6809,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z613 u80 80),(R Z4926 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z6158,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z785 16),Z4975,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z7241,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z159,Z3859,Z159,Z159⟩,⟨(R u93 Z1076 93),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),(R Z6472 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,Z7616,Z2750,Z2750⟩⟩,⟨⟨(R Z348 u103 103),(R Z4223 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),Z5479,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,(R (R Z6624 u40 40) u104 104),Z2187,Z2187⟩,⟨Z2942,(R Z7790 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z544,(R Z4805 u103 103),Z544,Z544⟩,⟨(R u60 Z1417 60),(R Z6026 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),(R (R Z6858 u40 40) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5059 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z6282,Z1750,Z1750⟩,⟨Z2575,Z7323,Z2575,Z2575⟩⟩,⟨⟨(R u84 Z186 84),Z3883,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1140,(R (R Z5161 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1960,Z6520,Z1960,Z1960⟩,⟨Z2780,(R (R Z7684 u64 64) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z380,Z4408,Z380,Z380⟩,⟨Z1329,(R Z5561 u103 103),Z1329,Z1329⟩,⟨(R u107 Z2237 107),Z6680,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2998 u124 124),(R (R Z7812 u40 40) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z568,(R Z4849 u96 96),Z568,Z568⟩,⟨(R u29 Z1470 29),Z6066,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),(R (R Z5093 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,Z6388,Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R Z7505 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4084,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1170,Z5231,Z1170,Z1170⟩,⟨Z2003,Z6556,Z2003,Z2003⟩,⟨Z2817,Z7712,Z2817,Z2817⟩⟩,⟨⟨Z474,Z4737,Z474,Z474⟩,⟨Z1358,(R Z5658 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2269 107),Z6748,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u60 Z3072 60)⟩,⟨⟨Z585,(R (R Z4908 u14 14) u78 78),Z585,Z585⟩,⟨(R u93 Z1495 93),Z6118,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),(R (R Z7045 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3795,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1023 84),(R (R Z5115 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1838,Z6422,Z1838,Z1838⟩,⟨(R Z2675 u124 124),(R Z7571 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z309,(R (R Z4151 u14 14) u78 78),Z309,Z309⟩,⟨Z1203,Z5422,Z1203,Z1203⟩,⟨Z2161,Z6592,Z2161,Z2161⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7744 u40 40) u104 104),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z509,(R (R (R Z4760 u14 14) u78 78) u103 103),Z509,Z509⟩,⟨Z1392,Z5864,Z1392,Z1392⟩,⟨(R u45 Z2303 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3197⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4933,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z6178,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R (R Z7147 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z795 16),(R Z4991 u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6232 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7249 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3866,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1095,(R (R (R Z5143 u14 14) u78 78) u96 96),Z1095,Z1095⟩,⟨(R u45 Z1879 45),(R Z6484 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2764,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z352 u103 103),Z4319,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2220 107),Z6632,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u60 Z2959 60),(R (R Z7800 u40 40) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4814,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1425,Z6036,Z1425,Z1425⟩,⟨Z2329,(R (R (R Z6862 u40 40) u64 64) u104 104),Z2329,Z2329⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z905 u20 20),(R (R Z5063 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1754,(R Z6356 u88 88),Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R Z7345 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3978 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5168 u14 14) u78 78) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6530 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,(R (R Z7689 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4476,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1335,(R Z5587 u96 96),Z1335,Z1335⟩,⟨(R u107 Z2241 107),Z6696,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R (R (R Z7817 u40 40) u64 64) u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4860 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6078,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),(R (R Z6993 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,(R (R Z5098 u14 14) u78 78),Z962,Z962⟩,⟨(R u107 Z1800 107),Z6396,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2617 113),(R (R Z7531 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,(R (R Z4123 u14 14) u78 78),Z285,Z285⟩,⟨Z1174,Z5253,Z1174,Z1174⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6564,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R Z2836 u103 103),Z7721,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z483,(R Z4743 u103 103),Z483,Z483⟩,⟨Z1368,(R (R Z5727 u96 96) u103 103),Z1368,Z1368⟩,⟨(R u107 Z2275 107),Z6758,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z599,(R (R Z4912 u14 14) u78 78),Z599,Z599⟩,⟨(R u93 Z1499 93),Z6128,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7100,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3803,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1848,Z6438,Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z7581,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z319,(R (R (R Z4159 u14 14) u78 78) u103 103),Z319,Z319⟩,⟨Z1210,Z5434,Z1210,Z1210⟩,⟨Z2170,(R Z6600 u64 64),Z2170,Z2170⟩,⟨Z2877,Z7748,Z2877,Z2877⟩⟩,⟨⟨Z513,(R (R Z4766 u14 14) u78 78),Z513,Z513⟩,⟨Z1401,Z5966,Z1401,Z1401⟩,⟨(R (R u45 Z2312 45) u61 61),Z6832,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3205⟩,⟨⟨Z724,(R Z4955 u96 96),Z724,Z724⟩,⟨(R u29 Z1564 29),(R Z6186 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z7154,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 (R Z799 u14 14) 16),(R Z5002 u96 96),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1723,Z6254,Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R (R Z7267 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3875,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1108,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1108,Z1108⟩,⟨Z1924,Z6496,Z1924,Z1924⟩,⟨Z2772,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z356,Z4374,Z356,Z356⟩,⟨(R u93 Z1299 93),Z5528,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2224 107),(R Z6650 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2979,(R (R Z7804 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z555,(R Z4818 u103 103),Z555,Z555⟩,⟨(R Z1434 u20 20),Z6050,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2334 45),(R Z6877 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z921 84),(R (R Z5068 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1760,Z6366,Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R (R Z7371 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3994,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R (R Z5176 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1975,(R (R Z6538 u40 40) u104 104),Z1975,Z1975⟩,⟨(R u63 Z2789 63),(R Z7704 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4558 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,(R Z5601 u96 96),Z1347,Z1347⟩,⟨(R u60 Z2256 60),(R Z6708 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3055 60),Z7834,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4874,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1487 93),Z6088,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7011 u40 40) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3385⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨(R u84 Z970 84),(R (R (R Z5104 u14 14) u78 78) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,(R Z6404 u88 88),Z1821,Z1821⟩,⟨(R u60 Z2645 60),(R (R Z7542 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4134 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1192,(R Z5287 u103 103),Z1192,Z1192⟩,⟨Z2150,(R (R Z6572 u40 40) u104 104),Z2150,Z2150⟩,⟨Z2840,(R Z7732 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z489,(R (R Z4751 u14 14) u78 78),Z489,Z489⟩,⟨Z1375,(R Z5745 u96 96),Z1375,Z1375⟩,⟨Z2283,Z6770,Z2283,Z2283⟩,Z3158⟩,⟨⟨Z606,(R (R Z4917 u14 14) u78 78),Z606,Z606⟩,⟨(R u29 Z1504 29),(R (R Z6140 u40 40) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R Z7115 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5125 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1858,(R Z6446 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,(R (R Z4170 u14 14) u78 78),Z328,Z328⟩,⟨Z1217,Z5444,Z1217,Z1217⟩,⟨Z2177,(R (R Z6608 u40 40) u104 104),Z2177,Z2177⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7770 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z535 u43 43),(R Z4773 u96 96),(R Z535 u43 43),(R Z535 u43 43)⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6842,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3209⟩,⟨⟨(R Z771 u80 80),Z4959,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6194,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2518 113),Z7181,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 Z782 16),Z4969,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u16 Z1623 16),(R (R Z6204 u40 40) u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2524 49),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,(R (R Z5131 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1866 u104 104),(R (R (R Z6462 u40 40) u88 88) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2738,(R (R Z7610 u40 40) u104 104),Z2738,Z2738⟩⟩,⟨⟨Z340,(R (R Z4182 u14 14) u78 78),Z340,Z340⟩,⟨(R Z1226 u20 20),(R Z5460 u96 96),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2183,(R (R Z6618 u40 40) u104 104),Z2183,Z2183⟩,⟨(R u113 Z2928 113),(R (R (R Z7775 u40 40) u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z541,Z4800,Z541,Z541⟩,⟨Z1413,Z6014,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z6855 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5008 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z6264 u40 40) u104 104),Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R Z7291 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3880,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1119,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1119,Z1119⟩,⟨(R Z1950 u40 40),Z6508,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2777,(R Z7669 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z365,Z4384,Z365,Z365⟩,⟨Z1323,(R Z5538 u96 96),Z1323,Z1323⟩,⟨(R u107 Z2233 107),Z6668,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2994 u124 124),(R (R Z7809 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z565,Z4831,Z565,Z565⟩,⟨(R (R Z1462 u96 96) u124 124),Z6060,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2358 109),Z6896,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R (R Z5090 u14 14) u78 78),Z928,Z928⟩,⟨Z1771,Z6382,Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z7394 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4052 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1161,(R Z5224 u96 96),Z1161,Z1161⟩,⟨(R Z2000 u40 40),Z6548,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u63 Z2805 63),(R (R Z7709 u40 40) u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4733 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5645,Z1354,Z1354⟩,⟨(R u60 Z2261 60),(R (R Z6740 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 Z582 16),(R (R Z4904 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1492 93),Z6102,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7024,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1017 84),(R (R Z5110 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1832,Z6416,Z1832,Z1832⟩,⟨(R u84 Z2667 84),Z7554,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4146 u14 14) u78 78) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1197 u88 88),Z5418,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,Z6586,Z2158,Z2158⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7741 u40 40) u104 104),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4757 u14 14) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1384,(R Z5830 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2299 45),(R (R Z6810 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z614 u80 80),(R Z4929 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1533 93),Z6162,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R (R Z7137 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z786 16),Z4979,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6224,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z7244,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3860,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1077 93),(R (R (R Z5139 u14 14) u78 78) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),(R Z6476 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2754,(R Z7629 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z349 u103 103),Z4239,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1267 29),(R Z5483 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2217 107),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2946,(R (R Z7797 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),Z4806,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,(R Z6028 u64 64),Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R (R Z6859 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5060 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z6284,Z1751,Z1751⟩,⟨(R u49 Z2576 49),(R (R Z7324 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3884,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1141,(R (R Z5163 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1967,Z6522,Z1967,Z1967⟩,⟨Z2781,(R (R Z7686 u64 64) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4415,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,(R Z5562 u103 103),Z1330,Z1330⟩,⟨(R u107 Z2238 107),Z6690,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R (R Z7813 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z569,(R Z4852 u96 96),Z569,Z569⟩,⟨(R u29 Z1473 29),(R (R Z6070 u40 40) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6975 u88 88),Z2382,Z2382⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1789 u43 43),Z6390,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2614 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4091 u103 103),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1171,Z5240,Z1171,Z1171⟩,⟨Z2083,Z6558,Z2083,Z2083⟩,⟨Z2820,Z7715,Z2820,Z2820⟩⟩,⟨⟨Z475,Z4738,Z475,Z475⟩,⟨Z1359,(R Z5659 u96 96),Z1359,Z1359⟩,⟨(R u107 Z2270 107),Z6753,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z593,(R (R Z4909 u14 14) u78 78),Z593,Z593⟩,⟨(R u93 Z1496 93),Z6120,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7060 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3797,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1024 84),(R (R (R Z5116 u14 14) u78 78) u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1844 u40 40),Z6424,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2681,(R Z7574 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z310,(R (R Z4152 u14 14) u78 78),Z310,Z310⟩,⟨Z1204,(R Z5423 u103 103),Z1204,Z1204⟩,⟨Z2162,Z6594,Z2162,Z2162⟩,⟨Z2867,(R (R Z7745 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4761 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R u45 Z2305 45),Z6829,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3198⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4935,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z6180,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R (R Z7148 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z4993,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6238,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7257 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3868,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1096,(R (R (R Z5144 u14 14) u78 78) u96 96),Z1096,Z1096⟩,⟨(R u109 Z1905 109),(R Z6488 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z353,(R Z4326 u96 96),Z353,Z353⟩,⟨(R u93 Z1287 93),(R Z5521 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2221 107),Z6638,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u60 Z2962 60),(R (R Z7801 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z550,(R Z4815 u96 96),Z550,Z550⟩,⟨(R u60 Z1426 60),Z6038,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z6863,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),(R (R Z5064 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,Z6358,Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z7347,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3979 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6532 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,Z7695,Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4507,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1336,Z5588,Z1336,Z1336⟩,⟨Z2242,(R Z6698 u64 64),Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z7820,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z573,Z4863,Z573,Z573⟩,⟨(R u93 Z1484 93),Z6082,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7001 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z5100 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1814 u103 103),(R Z6398 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R (R Z7539 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z286,(R (R Z4124 u14 14) u78 78),Z286,Z286⟩,⟨Z1186,(R Z5259 u96 96),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7722 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4744,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1369,(R (R Z5728 u96 96) u103 103),Z1369,Z1369⟩,⟨(R u107 Z2277 107),Z6762,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z600,(R (R (R Z4913 u14 14) u78 78) u103 103),Z600,Z600⟩,⟨Z1500,Z6130,Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7106 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1031 84),(R (R Z5120 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1852,Z6440,Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z7586,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,(R (R Z4162 u14 14) u78 78),Z320,Z320⟩,⟨Z1211,Z5436,Z1211,Z1211⟩,⟨Z2171,(R (R Z6602 u40 40) u104 104),Z2171,Z2171⟩,⟨(R (R Z2889 u88 88) u104 104),Z7751,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z524,Z4769,Z524,Z524⟩,⟨Z1404,Z5974,Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6839,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3206⟩,⟨⟨(R u16 Z729 16),Z4956,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1565 29),(R Z6188 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z7162 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z802 16),(R Z5003 u96 96),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1726,Z6256,Z1726,Z1726⟩,⟨(R u113 Z2552 113),(R (R Z7268 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3876,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1111,(R (R Z5150 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1943,Z6498,Z1943,Z1943⟩,⟨Z2773,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z358 16),Z4375,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1307,(R Z5532 u96 96),Z1307,Z1307⟩,⟨(R u107 Z2225 107),(R Z6652 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2989,(R (R Z7805 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z556 107),Z4821,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u84 Z1441 84),Z6052,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2335 45),(R Z6880 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z922 84),(R (R Z5069 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1761,Z6368,Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R (R Z7372 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3996,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1152,(R (R Z5183 u14 14) u78 78),Z1152,Z1152⟩,⟨(R Z1976 u104 104),(R (R Z6540 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2795 63),(R (R Z7705 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4623 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z5603 u96 96),Z1348,Z1348⟩,⟨Z2257,(R Z6710 u64 64),Z2257,Z2257⟩,⟨(R u60 Z3056 60),(R Z7839 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4878 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1488 93),Z6090,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),(R (R Z7012 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u84 Z971 84),(R (R Z5105 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1822,Z6408,Z1822,Z1822⟩,⟨(R Z2651 u20 20),(R (R Z7543 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4135 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,(R Z5288 u103 103),Z1193,Z1193⟩,⟨Z2151,Z6574,Z2151,Z2151⟩,⟨Z2841,(R (R Z7733 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z499,(R (R Z4753 u14 14) u78 78),Z499,Z499⟩,⟨Z1380,(R Z5764 u103 103),Z1380,Z1380⟩,⟨Z2286,(R (R Z6771 u40 40) u104 104),Z2286,Z2286⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z607,(R (R Z4919 u14 14) u78 78),Z607,Z607⟩,⟨(R u29 Z1505 29),Z6142,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z5127 u14 14) u78 78) u96 96),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1859,(R Z6448 u64 64),Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R (R Z7606 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z329,(R (R Z4171 u14 14) u78 78),Z329,Z329⟩,⟨Z1221,Z5445,Z1221,Z1221⟩,⟨Z2178,(R (R Z6610 u40 40) u104 104),Z2178,Z2178⟩,⟨Z2893,(R (R Z7771 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z536 u43 43),Z4774,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R Z6847 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z772 u80 80),Z4962,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6196,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2519 113),(R (R Z7207 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31527 ok31527)
