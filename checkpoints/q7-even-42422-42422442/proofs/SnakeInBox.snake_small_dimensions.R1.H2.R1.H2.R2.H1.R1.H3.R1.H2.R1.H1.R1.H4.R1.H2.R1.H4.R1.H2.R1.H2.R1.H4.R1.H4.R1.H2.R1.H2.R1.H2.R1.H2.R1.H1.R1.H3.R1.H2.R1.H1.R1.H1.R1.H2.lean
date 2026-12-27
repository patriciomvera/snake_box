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
private def s35584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 828752496758816804) (lf 90117)) (node (lf 6509797393) (lf 963849490866438160) (lf 6509797393) (lf 6509797393)) (node (lf 1614019) (lf 112155823800392) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 6789140484234552836104) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899086345) (lf 3375473) (lf 7969885243834116915238) (lf 4899086345)) (node (lf 1417261) (lf 963853888913047576) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 137998105182220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152620) (lf 1153051256106614792) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1187857) (lf 13087637548) (lf 140753461166128) (lf 1187857)) (node (lf 8929043885775664726162) (lf 11543412780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 137999850012710) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 78070694674446) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84023517546404981246148614) (lf 117656066375747) (lf 140750776565830) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 783720901484331052) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 127553751547984) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 9003056024455457079316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3342663) (lf 9002902910864219226148) (lf 1335435)) (node (lf 125906229436549) (lf 6641530511643681980440) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1008923970718318676) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9002758780282980319240) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3416479) (lf 1153049059096592422) (lf 13624254603)) (node (lf 103915460010125) (lf 10469572636) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681671) (lf 137998641790996) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 7231871351402665394188) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398541) (lf 14362001475) (lf 1062950674377605176) (lf 44533509398541)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 138001997414448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 1062927584633421838) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 31337759301653) (lf 684626316519211024) (lf 1071984262045827152) (lf 31337759301653)) (node (lf 1548459) (lf 1008900880974118956) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1130538760896692312) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 747680006884605974) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 8781695104366632828964) (lf 10000375941)) (node (lf 3288653861) (lf 123155503644696) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745223) (lf 1130494775062216712) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 8707691939896383438856) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 79169669324816) (lf 1044942872669356080) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 7527082315773431414812) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395921) (lf 1130537656955863062) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 8560181039900245147660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 1153056756886061112) (lf 12013723795)) (node (lf 65424633159703) (lf 139650191573046) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 882806692436803640) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 738671705970737172) (lf 1024123) (lf 1024123))) (node (node (lf 84122774184073) (lf 112159850332176) (lf 9076861052532334362712) (lf 84122774184073)) (node (lf 8389107765) (lf 8265105211006091182126) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 140754334695542) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 140747555340310) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 7231952430489609371686) (lf 4764917767)) (node (lf 3825606665) (lf 810731501447970840) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527527676485861384) (lf 1130534357481406472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 972852292208951304) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980976582794) (lf 83568521404440) (lf 17180524592) (lf 7527046286980976582794)) (node (lf 3288719377) (lf 7896125283639350624284) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610181) (lf 1130522264732368932) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 6051207674188580175886) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 123158389325896) (lf 9002983993249698086980) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 16107044948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1130533261996294212) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 882786896194338836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 221203) (lf 7527055287578597376016) (lf 221203) (lf 221203)) (node (lf 2089151) (lf 1008905279020630068) (lf 2089151) (lf 2089151)) (node (lf 1892581) (lf 6789068426640514777096) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 7969741127546529169444) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 9002839860469435924516) (lf 286739)) (node (lf 1297089471120080912) (lf 918813497142902800) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1613893) (lf 139646433132616) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7969732104954111623176) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3252619) (lf 1044926379995037734) (lf 84122371432581)) (node (lf 33538393350157) (lf 1143997876692221976) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994217999302828) (lf 639588118269378572) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 44531361898509) (lf 12080144436) (lf 882806687403638840) (lf 44531361898509)) (node (lf 29140480991253) (lf 11543740460) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 1130531060959739942) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800631) (lf 140747018207246) (lf 8523800631) (lf 8523800631))) (node (node (lf 118207768879239) (lf 131949717749827) (lf 8707908146763358076998) (lf 118207768879239)) (node (lf 101717040857240) (lf 8855247897879028072492) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056395) (lf 130852286480464) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 1153051256911921172) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3490121) (lf 1044925280483409956) (lf 1089541)) (node (lf 1026919682161262724) (lf 8264843990133075312664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 131949717749844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 891787497708060680) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3539325) (lf 1153056755678101542) (lf 1155085)) (node (lf 846771849111306380) (lf 123155772080156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 1044920335634071572) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 1044912086343614476) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 16107044931) (lf 8560262128882793775160) (lf 5436219409)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 138003205521456) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986815065) (lf 8781623034677966864398) (lf 7986815065) (lf 7986815065))) (node (node (lf 5972893719) (lf 6641530507245635469328) (lf 1071986461069115472) (lf 5972893719)) (node (lf 1564843) (lf 8855446056262632734764) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1071984265065775208) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 140747555078166) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 3825606695) (lf 6420241640352802766872) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874309) (lf 882790748243132424) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 8560172030501967134728) (lf 7584161865) (lf 7584161865))) (node (node (lf 86321394720901) (lf 963849490866135056) (lf 108857020432432) (lf 86321394720901)) (node (lf 131403384971431) (lf 8855247889082935050268) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 90163174998043) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510795824) (lf 1062926485121794060) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 94566322036780) (lf 8707755023276515573828) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 15033172040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287234073) (lf 1044936279022436408) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056427) (lf 7969732111551181389844) (lf 2056427) (lf 2056427))) (node (node (lf 119307280507017) (lf 131951059927056) (lf 9003074085033454960744) (lf 119307280507017)) (node (lf 1548469) (lf 1080959576402952238) (lf 1548469) (lf 1548469)) (node (lf 12986944728738600517712) (lf 630578719991365640) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 9003056025554968707094) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 9002839861568947552294) (lf 11208302727)) (node (lf 10920940896786177097736) (lf 7896026202248525037592) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1925323) (lf 698136016963354636) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 1098953083654373384) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961448974183116652550) (lf 10469531676) (lf 1098997064119550000) (lf 9961448974183116652550)) (node (lf 7583703085) (lf 9371864809538799108124) (lf 7583703085) (lf 7583703085)) (node (lf 64327135043605) (lf 1130533259848810532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 7231862345302922264590) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 112155823800387) (lf 9076843027138708570180) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 131955757547606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 1130538759554515012) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 1153029266679037972) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286173) (lf 6715425569931664982032) (lf 1286173) (lf 1286173)) (node (lf 17248542905) (lf 1080962874937835572) (lf 17248542905) (lf 17248542905)) (node (lf 1876131) (lf 8559955857719852957704) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 828752495148138532) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 7969876235535350530084) (lf 1204357)) (node (lf 1368227) (lf 1143993478645710864) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1144037459110920264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445))) (node (node (lf 83572078723204) (lf 3449251) (lf 1107976775717748774) (lf 83572078723204)) (node (lf 90673421238059478307651620) (lf 1008889887736987672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 85221681004558) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 675616915288408076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3288473615) (lf 1335368) (lf 1153029269094957112) (lf 3288473615)) (node (lf 64324987297813) (lf 11677532206) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 1130534359494672422) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 9002839848374808018958) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819738705199775878) (lf 83572547584016) (lf 9076861042636729712710) (lf 819738705199775878)) (node (lf 499739) (lf 918828887084433452) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 135250333057104) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 6789140491931134230550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1107975676206120996) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 94568200896536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 1144037459111149664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1062924286098276360) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3441023) (lf 972878680487821360) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 7527046286976412385308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 1130537656821645332) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946281) (lf 7231952416195958210572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731948684) (lf 17046986878) (lf 9003056044246666379320) (lf 9731948684)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 138004547862576) (lf 6510288983) (lf 6510288983)) (node (lf 7852597305) (lf 9076842997451894620174) (lf 7852597305) (lf 7852597305))) (node (node (lf 1677893641) (lf 702640712344371216) (lf 1108019656671526992) (lf 1677893641)) (node (lf 1466523) (lf 9371765740242601426990) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 140754334580840) (lf 8523620447) (lf 8523620447)) (node (lf 3227927) (lf 8707745990788493377558) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 882796790993518630) (lf 1006706695)) (node (lf 7046897703) (lf 8855211858086892765208) (lf 7046897703) (lf 7046897703)) (node (lf 57729259970569) (lf 85221278613512) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033582820) (lf 1153029265873731592) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112710479126669) (lf 107212048400400) (lf 1107994367903711280) (lf 112710479126669)) (node (lf 855780147877691534) (lf 918820090991411228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078722576) (lf 828752501791981604) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363565) (lf 8560262104693537964044) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801155093) (lf 98966986260532) (lf 972885277557784644) (lf 46732801155093)) (node (lf 135802102669491) (lf 13690896460) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034163414) (lf 1130512371275055172) (lf 15034163414) (lf 15034163414)) (node (lf 14020088513050138345532) (lf 747678907372978196) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119309428007061) (lf 774698305577123856) (lf 1153055660595642472) (lf 119309428007061)) (node (lf 12685058205) (lf 918833285130944564) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095064) (lf 639585917098639368) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260711) (lf 9076861016248450646038) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 882796791798988838) (lf 13355835527)) (node (lf 3154485291) (lf 83568521445400) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 747682759690207244) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 8707836055084459556872) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96216999387275) (lf 85767544659996) (lf 1099005860212703280) (lf 96216999387275)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 1130538757407031332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 8560027918612425900046) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 1080976073842098252) (lf 1153051260133146692) (lf 810731505810817156)) (node (lf 31339772813337) (lf 15033401440) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 138001997496390) (lf 1827037) (lf 1827037)) (node (lf 17248952545) (lf 972858889278717972) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572181645) (lf 810727106085814288) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750240579768) (lf 1008906378532257846) (lf 140750240579768) (lf 140750240579768)) (node (lf 1892515) (lf 7305586267904576503816) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 972867685371478052) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 891802891542118436) (lf 1204359)) (node (lf 3557138469) (lf 1143993478646038544) (lf 3557138469) (lf 3557138469)) (node (lf 112163408068740) (lf 1144026463994544204) (lf 112163408068740) (lf 112163408068740)) (node (lf 16443547845) (lf 7305658325498614562824) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3187075) (lf 9002983976757023670310) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 94568469331996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062962225558880396) (lf 698140415546802196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 7305649320498383061004) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175837705) (lf 13691805772) (lf 9002902921859335503928) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 123156980039726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 101165472088112) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 9076680867865308987406) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963870385950048390) (lf 7526956208386795044880) (lf 1098997064119550032) (lf 963870385950048390)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1044953871208480856) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7969732112650693017622) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 8781623046772594769956) (lf 9463472261)) (node (lf 1035927981531652258) (lf 10201137176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 698140414741495816) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7305739390291907379208) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 702640711203520528) (lf 1107986671322202160) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 6715398554930970476572) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 85222217875478) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 882782498147827724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 135250333057072) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862825528) (lf 7969669061156398088212) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48929945329673) (lf 95667175669776) (lf 9003056061838852423768) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 8265060175009817395246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 1108015261108060268) (lf 17114603743) (lf 17114603743)) (node (lf 3440925) (lf 1153030366324899862) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1062940778772693030) (lf 1543626759)) (node (lf 7046832165) (lf 8264925054926368129048) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745161) (lf 1130531058946473992) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 8707754990291166740488) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 10201096216) (lf 129749620490288) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 1080949679992668188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 1130512369127571492) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990184) (lf 9076861010750892507148) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 83418980732527781374738436) (lf 10939433032) (lf 1107993268392165444) (lf 83418980732527781374738436)) (node (lf 135802102669463) (lf 13691224140) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163352) (lf 1130522266879852612) (lf 15034163352) (lf 15034163352)) (node (lf 14093884496544902398014) (lf 828743700665794580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 972878684850667668) (lf 8855211853688846254096) (lf 1153055660864077932) (lf 972878684850667668)) (node (lf 8523341879) (lf 8855355988668131672116) (lf 8523341879) (lf 8523341879)) (node (lf 140752589652184) (lf 9002650693891923230728) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408169) (lf 6789149506826970382372) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 9002893904764476096550) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 918817892505059352) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 882790748511567884) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 9003056017858387312648) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745239183) (lf 85770229014556) (lf 1099008059235991600) (lf 11745239183)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 828753601303609382) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 747675608838094862) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830433718291) (lf 131948912214083) (lf 1044943972181082182) (lf 47830433718291)) (node (lf 3825655833) (lf 17046683772) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 1130531063107223622) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 8560262109091584475156) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873420) (lf 8264961079325340647440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 8855446061760190873654) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8707538817509052563464) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 1107975676205858852) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 7969822192339821985828) (lf 90119)) (node (lf 6509764625) (lf 1008885487811231760) (lf 6509764625) (lf 6509764625)) (node (lf 1630403) (lf 1080976068271767624) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7231862342004387381256) (lf 7315693637) (lf 7315693637))) (node (node (lf 4899151881) (lf 3408241) (lf 8560181054193896308774) (lf 4899151881)) (node (lf 26941055131661) (lf 1008889885857841176) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 1044920335097200652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855504637150434525356) (lf 9076897037348888281096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9346855575561) (lf 11678277678) (lf 1108019656671526960) (lf 9346855575561)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 972868789379727398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443539636) (lf 972855590743572494) (lf 16443539636) (lf 16443539636))) (node (node (lf 100615582834835) (lf 1144031961552699459) (lf 8560262136579375169606) (lf 100615582834835)) (node (lf 101717107974297) (lf 7527082324569524437036) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 138004279394384) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 9076843000750429503508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3408201) (lf 9076689887159191650340) (lf 1597579)) (node (lf 810742502000967812) (lf 702645109585575960) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027664485213765386246) (lf 1080987063388209236) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 1153012773199069192) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3441021) (lf 9076861025044543668262) (lf 11476787339)) (node (lf 130304812884133) (lf 112160655638556) (lf 130304812884133) (lf 130304812884133)) (node (lf 13624729743) (lf 828747553519894548) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 891789696731316236) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 15033720928) (lf 1098979471933440056) (lf 3288473609)) (node (lf 103916265447589) (lf 12080185396) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 10402529328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913385) (lf 1071934784022380558) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346069) (lf 9371630615761105649680) (lf 1099005860212703312) (lf 48929945346069)) (node (lf 1548443) (lf 1080958476085788716) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 140754334449752) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 891795194289455126) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 9003056033251550101540) (lf 11074117765)) (node (lf 3825524773) (lf 131951596797976) (lf 3825524773) (lf 3825524773)) (node (lf 48933166964745) (lf 85221278351368) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 79169669586960) (lf 1062957271447273520) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 810733700471226396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 140754333909014) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 8707754992490189996044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 1008900880973979692) (lf 891820483728162884) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 13690830920) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 1130511270958104632) (lf 48933972287513) (lf 48933972287513)) (node (lf 1040507) (lf 7231862348601457147924) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 9664364560) (lf 9076897081329353392216) (lf 101715094462613)) (node (lf 4094009373) (lf 8855446057362144362542) (lf 4094009373) (lf 4094009373)) (node (lf 6510338137) (lf 5239505895649074839560) (lf 6510338137) (lf 6510338137)) (node (lf 3211553) (lf 8560262110191096102934) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 828753596270444582) (lf 4765048839)) (node (lf 7046897713) (lf 8264952076524132401176) (lf 7046897713) (lf 7046897713)) (node (lf 1679563) (lf 1130537656016338952) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 1044909887320621064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980775231620) (lf 963853888912908312) (lf 1044953867785797680) (lf 7527046286980775231620)) (node (lf 7583703087) (lf 8265060165114212745244) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 1044925283906158628) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 131948912115779) (lf 1153040265016705092) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1015892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 1071964473856475204) (lf 778323) (lf 778323)) (node (lf 9445881521099734106302) (lf 7969876226739257507860) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286299) (lf 8264925050528321617936) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 1144013269855010868) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 7305577260705321746440) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 9076626836764408348708) (lf 77978150488493595035746308)) (node (lf 303139) (lf 9371864802941729341456) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1008923970718318664) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733))) (node (node (lf 684626317392527492) (lf 3375481) (lf 1062940778772955174) (lf 684626317392527492)) (node (lf 59926672416781) (lf 8265105198911463276568) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 1098963530625744908) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 13087703092) (lf 7969876246530466807864) (lf 1140973577)) (node (lf 31339638464533) (lf 139649520484396) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1062940781927301158) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 828740402130911246) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 1144046255204073539) (lf 9003056051943247773766) (lf 118209782161559)) (node (lf 516157) (lf 810742499248603180) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 138004682096720) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 1153055654958497812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3539273) (lf 1062939679261327396) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8855139800492854706200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 9371954913417183887446) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 74772159791112) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957888523) (lf 3359103) (lf 882806686598234160) (lf 24740957888523)) (node (lf 1062952877763674276) (lf 131951865233436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 1062934734143586324) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 1062926485121531916) (lf 17114718383) (lf 17114718383))) (node (node (lf 79724190736521) (lf 16107724912) (lf 9002983986652628320312) (lf 79724190736521)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 127553751547952) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986815033) (lf 9002983963562884136974) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301641) (lf 6715317483540607893520) (lf 1099008059235991632) (lf 31337759301641)) (node (lf 1564827) (lf 1008900882853265452) (lf 1564827) (lf 1564827)) (node (lf 123160135041180) (lf 1108013062084804712) (lf 123160135041180) (lf 123160135041180)) (node (lf 3277077) (lf 7305793441184017317910) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 1153051257985663012) (lf 13221798021)) (node (lf 3288653833) (lf 7527046284777389129752) (lf 3288653833) (lf 3288653833)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 860233) (lf 8707745983091911983112) (lf 860233) (lf 860233))) (node (node (lf 95117487743109) (lf 1080943082922860560) (lf 972886377069330480) (lf 95117487743109)) (node (lf 131403384971407) (lf 810733703155580956) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 90170355744804) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488242360368) (lf 1098955282677628940) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46731190509587) (lf 98966985932852) (lf 9002902928456405270596) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 16107044936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 1062950677531951160) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347548) (lf 8560027921910960783380) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119309428007063) (lf 9664692240) (lf 9076861061328427384936) (lf 119309428007063)) (node (lf 1548461) (lf 7527091336166825705524) (lf 1548461) (lf 1548461)) (node (lf 141302345490649) (lf 8559919828922833928200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326245) (lf 9076843001849941131286) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 9076626837863919976486) (lf 13355786375)) (node (lf 10920940896786848202760) (lf 8264961083723387158552) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1663115) (lf 698139315498287116) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 1107960283043332104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1215980696489771014) (lf 13087506460) (lf 1108004263508508720) (lf 1215980696489771014)) (node (lf 62125695672337) (lf 1008892084881096732) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 1071946881670430756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 7305649321597894688782) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 112163272949836) (lf 1153049061109858372) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 14362312790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 140750642962500) (lf 679963) (lf 679963)) (node (lf 141304358904033) (lf 891794095449096212) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1946329101) (lf 810727103401459728) (lf 1946329101) (lf 1946329101)) (node (lf 17248526521) (lf 1008906378532159542) (lf 17248526521) (lf 17248526521)) (node (lf 1925351) (lf 8707529810309797806088) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 882795691481890852) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 8560172045895129923620) (lf 1335429)) (node (lf 1400995) (lf 1008885489690476560) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 963882476215369804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 747672308155727880) (lf 16443613413) (lf 16443613413))) (node (node (lf 83572548509830) (lf 3473785) (lf 140748629082150) (lf 83572548509830)) (node (lf 90673421184014633310388236) (lf 1080947481775046680) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629901) (lf 882790748645785614) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584177088541573166) (lf 1153003977374351372) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5435957263) (lf 589891) (lf 891813886658396216) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 112161863598126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1098969578946330662) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 9076626824669780443150) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963853893275631750) (lf 6346364587667236257808) (lf 1044953867785797712) (lf 963853893275631750)) (node (lf 516147) (lf 1008900880974020652) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 138005219033168) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 7231862349700968775702) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 140748494864420) (lf 4630618117)) (node (lf 100617059360903) (lf 95667712540696) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 698134917183275016) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1098953083654111240) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3473791) (lf 1044936275599491120) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 7895981168451274506268) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528078) (lf 1107970730417373204) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 828739302619283468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731948680) (lf 17046683715) (lf 9076843020541638803512) (lf 9731948680)) (node (lf 9002857885867424759956) (lf 12214403126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 138004682096688) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852466233) (lf 9076861011850404134926) (lf 7852466233) (lf 7852466233))) (node (node (lf 3825410069) (lf 702640715028725776) (lf 140753863868496) (lf 3825410069)) (node (lf 2056371) (lf 95663149350958) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1071986464089030764) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 1153029266813255702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 91264834207782) (lf 1543577607)) (node (lf 7046750217) (lf 774702707113295896) (lf 7046750217) (lf 7046750217)) (node (lf 57730333810761) (lf 137997836746760) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638249700) (lf 891787498379329544) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552868493) (lf 1143993478645571600) (lf 140750776483888) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 85767544700956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 882795697320525860) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 8707836057283482812428) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801187861) (lf 112155286896675) (lf 1044942872669454404) (lf 46732801187861)) (node (lf 105015777091751) (lf 117661435084876) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687640) (lf 107762542051396) (lf 123159866687640) (lf 123159866687640)) (node (lf 114852565098911132447113276) (lf 81369229557780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119309428007049) (lf 7527046280379342618640) (lf 1153056760107286632) (lf 119309428007049)) (node (lf 12684992669) (lf 98961684234292) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 639585919246123016) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 1153051257046138902) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 7969876236634862157862) (lf 11208417415)) (node (lf 7181017131) (lf 963853888912949272) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162629) (lf 1130494775330652172) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1153040260990173192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 107212853379100) (lf 1108013059601662000) (lf 9731956875)) (node (lf 3691421747) (lf 8855446047466539712540) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 140754334023716) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 8707601871202370748430) (lf 8389566549) (lf 8389566549))) (node (node (lf 810733704834072708) (lf 112158508154947) (lf 1153055658179723332) (lf 810733704834072708)) (node (lf 3825655861) (lf 139653010145376) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 972886381565771846) (lf 1810643) (lf 1810643)) (node (lf 141304291786976) (lf 1044916484390387732) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 846763051944411276) (lf 9371756716550672252944) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17181425852) (lf 1144014369366638646) (lf 17181425852) (lf 17181425852)) (node (lf 1990891) (lf 675614716265152520) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 1044925280483147812) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 7969885242734605287460) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 85772107743256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 8855446073854818779212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 747672310303211528) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 3219847) (lf 9076770953051996094502) (lf 5033287691)) (node (lf 95119232770189) (lf 95667980976156) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 738675560972320788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114734831) (lf 738667310071709708) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361882121) (lf 688195) (lf 1153030368606601272) (lf 44531361882121)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 107762541953072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280365750) (lf 1153029266276384782) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1253401) (lf 684626313834856464) (lf 1108004263508508752) (lf 1253401)) (node (lf 94905178124558540946620442) (lf 8855355984270085161004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 1130531064315183192) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 8560027923010472411158) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 9002983975657512042532) (lf 10000343173)) (node (lf 1035923583015338118) (lf 112160387203096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 738675560167014408) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 828737103596027912) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098442) (lf 9664225296) (lf 891820483057057840) (lf 81000834017453136398098442)) (node (lf 61026184060943) (lf 783712101901647900) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418185) (lf 137998776008726) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 7969876222341210996748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 94568939323436) (lf 1153051259327840312) (lf 10134659219)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 138005219033136) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862694456) (lf 8707538824106122330132) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825410057) (lf 98965710602256) (lf 9076843038133824847960) (lf 3825410057)) (node (lf 1548349) (lf 8855355985369596788782) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1108015258960576620) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 972859988790345750) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 1098969576328527910) (lf 2617368583)) (node (lf 3825508361) (lf 783709906368053272) (lf 3825508361) (lf 3825508361)) (node (lf 99135754527527676485877828) (lf 1062934733338279944) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 9002902895471056437256) (lf 16040960235) (lf 16040960235))) (node (node (lf 6346382602072256233604) (lf 13087473688) (lf 130849266335792) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 85770229055516) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 90170356006948) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541484) (lf 1153051256375050252) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 83418980840614172431630340) (lf 5637734467) (lf 140750642348100) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 139651667968076) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 14093884496544365527102) (lf 7969822183543728963604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 972878684850667656) (lf 774698309066784784) (lf 1153056760375722092) (lf 972878684850667656)) (node (lf 8523341871) (lf 918833288352202804) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1152999579059339272) (lf 843877) (lf 843877)) (node (lf 3424553) (lf 7231871364596804927524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3260783) (lf 9076680881059448520742) (lf 1122313)) (node (lf 11745452171) (lf 8855355973274968883224) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1130511268005314572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 9076842994153359736840) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222795) (lf 1144000075715338268) (lf 1108015258624950320) (lf 11745222795)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 882796796832153638) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443654372) (lf 7969741115451901263886) (lf 16443654372) (lf 16443654372))) (node (node (lf 47832447000599) (lf 10939760724) (lf 1062958370958999622) (lf 47832447000599)) (node (lf 466997) (lf 783720897994670124) (lf 466997) (lf 466997)) (node (lf 1827027) (lf 140750777180230) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 819734305340571664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 1008906380411404342) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1153003977105915912) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 140748494602276) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 8560118002699601379364) (lf 155659)) (node (lf 158331553644560) (lf 7896125277042280857616) (lf 158331553644560) (lf 158331553644560)) (node (lf 1663171) (lf 117653516222536) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7305649318299359805448) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 1153030367398641702) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 1080947480969510936) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 1130531059214909452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218401956012) (lf 6051171644292049518604) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1140973581) (lf 13087653934) (lf 140753998102576) (lf 1140973581)) (node (lf 31339638579237) (lf 123156845821996) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 1130522264866586662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 1044913185855242254) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 1080987063388209219) (lf 9002983994349209714758) (lf 118207768879251)) (node (lf 12416639129) (lf 810742496564248620) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 129752774836304) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 1153049057888632852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3424585) (lf 1153030367264423972) (lf 1597587)) (node (lf 1026919682631049378) (lf 7526974227183351070744) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736542807803314182) (lf 123153624596564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 828737101985349640) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3473789) (lf 1153051258119880742) (lf 13624270987)) (node (lf 130303739076749) (lf 10469670940) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 882790749048438804) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 76971183046668) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 15033172035) (lf 1107986671322398776) (lf 5435957257)) (node (lf 103916265447573) (lf 112162266251316) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 16844980272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913369) (lf 140747018469390) (lf 7986913369) (lf 7986913369))) (node (node (lf 1677910025) (lf 85771570872336) (lf 1108013059601662032) (lf 1677910025)) (node (lf 2056381) (lf 94566322176044) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1062977065811017832) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 972859988790083606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 1153049058962374692) (lf 13221601413)) (node (lf 2617548809) (lf 10201563160) (lf 2617548809) (lf 2617548809)) (node (lf 57729259986953) (lf 137997836484616) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 882780299124572168) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049483) (lf 918841536031588368) (lf 1098986069003108400) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 7896017197248293535772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 747687708499165220) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 972854491232206860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161436819) (lf 1080958476085649452) (lf 7969885260326791331908) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 688200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 101165472284728) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 7305649324896429572116) (lf 2089211) (lf 2089211))) (node (node (lf 119307280507029) (lf 117657408552976) (lf 1153055659521900632) (lf 119307280507029)) (node (lf 8389107757) (lf 1008901982364893230) (lf 8389107757) (lf 8389107757)) (node (lf 6510338129) (lf 630578717843881992) (lf 6510338129) (lf 6510338129)) (node (lf 3244321) (lf 9076770944255903072278) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 7046832137) (lf 810731504132325400) (lf 7046832137) (lf 7046832137)) (node (lf 15772262603) (lf 140747891343368) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1062924286098538504) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582788) (lf 83571205759000) (lf 1062968266563715120) (lf 7527046286980976582788)) (node (lf 62125695688721) (lf 8855355975473992138780) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610133) (lf 1130531060825522212) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 738668407435853838) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 8322089027) (lf 8707908145663846449220) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 17046683732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1130537660042870852) (lf 778315) (lf 778315)) (node (lf 9445881521099733975230) (lf 8560172037099036901396) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 8855220860888101011472) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 8855446060660679245876) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 666607517010395144) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 9002758795676143108132) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7305793448880598712356) (lf 1106053)) (node (lf 319523) (lf 1080943082922999824) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 1080987063388209224) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 8707601867903835865096) (lf 16443580645) (lf 16443580645))) (node (node (lf 684626317392527492) (lf 3408249) (lf 1071947978161913894) (lf 684626317392527492)) (node (lf 59926403915789) (lf 963853891463200792) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 140747891376140) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574823) (lf 8559955859918876213260) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 26939175854089) (lf 12215148598) (lf 8560172056890246201400) (lf 26939175854089)) (node (lf 64325255864357) (lf 98967723868206) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881991) (lf 1130533259983028262) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 7969822180245194080270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 139646433460291) (lf 9076843028238220197958) (lf 118209782145171)) (node (lf 499763) (lf 7527091331768779194412) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 134150821412944) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1071946878650286116) (lf 1409359877)) (node (lf 1368103) (lf 702645113075236888) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 9372026971011221946454) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 972852292208689160) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3383707) (lf 891813885987192880) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 10469998620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528134) (lf 1071941933398343700) (lf 130856783528134) (lf 130856783528134)) (node (lf 9372026984762366017710) (lf 1098955282677366796) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 79724123619464) (lf 1015875) (lf 9076770962947600744504) (lf 79724123619464)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 138004279394352) (lf 5973401685) (lf 5973401685)) (node (lf 7986683961) (lf 9076770939857856561166) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346057) (lf 702640711539064848) (lf 1108015258624950352) (lf 48929945346057)) (node (lf 2056383) (lf 9371954890327439704108) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130538761970434152) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 882787995705966614) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 1153055656032239652) (lf 7231862348606289805445)) (node (lf 7046832167) (lf 774702704428941336) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745221) (lf 891797947497889800) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582820) (lf 9002893888271801679880) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112709673787525) (lf 1080971122617221136) (lf 1044943972181000240) (lf 112709673787525)) (node (lf 105015105872015) (lf 819740898920677404) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 90168208261156) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312604388730732592) (lf 1107962482066587660) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 29139004497941) (lf 963869282075697204) (lf 9076689904751377694788) (lf 29139004497941)) (node (lf 101717107957927) (lf 1015880) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 140754334187576) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675347516) (lf 1153011674492731412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101715094446217) (lf 139647641436176) (lf 1153051262549065832) (lf 101715094446217)) (node (lf 1548445) (lf 819754093865517108) (lf 1548445) (lf 1548445)) (node (lf 141302345474265) (lf 8707493781512778776584) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162407) (lf 1153049058022850582) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 1153022670817132582) (lf 10134610055)) (node (lf 10920940896786848186376) (lf 819738703387082776) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1679437) (lf 738675560435449868) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 140746615816200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448974183116652550) (lf 85766739353628) (lf 1062977062656868400) (lf 9961448974183116652550)) (node (lf 7583703057) (lf 1080949679992766492) (lf 7583703057) (lf 7583703057)) (node (lf 102762089264516544363790356) (lf 1130534359360454692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 738668409583337486) (lf 16309182643) (lf 16309182643))) (node (node (lf 702645114753925252) (lf 1008918473160097859) (lf 8781713136357328388164) (lf 702645114753925252)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 140754334285892) (lf 614427) (lf 614427)) (node (lf 17249067249) (lf 8560181044298291658772) (lf 17249067249) (lf 17249067249))) (node (node (lf 85837127663780156267462668) (lf 8264952072126085890064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12752224440) (lf 918834385179476022) (lf 12752224440) (lf 12752224440)) (node (lf 1990887) (lf 1153002877594271752) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 891802890870849572) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 9002893903664964468772) (lf 1597573)) (node (lf 1466531) (lf 9371954874934276915216) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1080976068271833164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933))) (node (node (lf 83572548509828) (lf 3506553) (lf 8560262118987189125158) (lf 83572548509828)) (node (lf 90673421238059478307651596) (lf 9372026936926361485336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 1044920335231418382) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194347) (lf 738667307924226060) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398543) (lf 1597512) (lf 7969885253729721565240) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 11677630510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 1130538757541249062) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323383) (lf 882783597659455502) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386017198226) (lf 6641512492847125954576) (lf 1062968266563715152) (lf 963870386017198226)) (node (lf 516139) (lf 918828887621337132) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 17181139024) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 7305649325995941199894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 8560262117887677497380) (lf 4630683653)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 698136016694919176) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 140746615554056) (lf 15638257831) (lf 15638257831))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 1062950674377408560) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8855211860285916020764) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 140754333892628) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946225) (lf 8707691942095406694412) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731932296) (lf 17047249022) (lf 1153049060304551992) (lf 9731932296)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 134150821412912) (lf 5973401673) (lf 5973401673)) (node (lf 7047159865) (lf 9076897040647423164430) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972893717) (lf 9371648630159615164432) (lf 8707908156658962727000) (lf 5972893717)) (node (lf 1400987) (lf 1008901980485648430) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1099008059235991579) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 891795194960723990) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 972868784883105830) (lf 2617319431)) (node (lf 3825606693) (lf 9371720692151699734552) (lf 3825606693) (lf 3825606693)) (node (lf 48933703852041) (lf 1130522262853320712) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108036326) (lf 7969885227341442498568) (lf 16108036326) (lf 16108036326))) (node (node (lf 95118293049477) (lf 702645109250031640) (lf 118753162035248) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 963856087936204828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 1130511269615927332) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 8707908114877520871436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801122309) (lf 112155286896707) (lf 1062957271447371844) (lf 46732801122309)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376728) (lf 138001863278660) (lf 14564376728) (lf 14564376728)) (node (lf 2089087) (lf 1044916484390125588) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 774698306382430224) (lf 9076870070726705397868) (lf 828746454143238280)) (node (lf 1564735) (lf 98964368588852) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 8559928836122088685576) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 1153052356557783062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3162479) (lf 8560172046994641551398) (lf 13355901063)) (node (lf 11745468587) (lf 1008889885857742872) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 85221546786828) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 8707908112678497615880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387271) (lf 963856087936163868) (lf 140753058463792) (lf 96216999387271)) (node (lf 12282405043) (lf 1080949680798302236) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 91269867372582) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 9002749776382260445198) (lf 8389566517) (lf 8389566517))) (node (node (lf 810733705035423876) (lf 1144026463994478659) (lf 1153056757691367492) (lf 810733705035423876)) (node (lf 3825655833) (lf 16107143280) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 1130522267014070342) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 1098959680724140052) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 7527091316375616405520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17181425848) (lf 8265105215404137693238) (lf 17181425848) (lf 17181425848)) (node (lf 1925315) (lf 7969669054559328321544) (lf 1925315) (lf 1925315)) (node (lf 3522869) (lf 1062939679261065252) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 8560181053094384680996) (lf 1597575)) (node (lf 99517413499013) (lf 6346382606463792283672) (lf 99517413499013) (lf 99517413499013)) (node (lf 125357547602052) (lf 1008918475039309900) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369543845) (lf 7969741112153366380552) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3375485) (lf 8707908129171172032550) (lf 9597722763)) (node (lf 130303739125925) (lf 98966515908636) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 747682760227078164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 7969732107153134878732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 1597524) (lf 972878680488017976) (lf 3288473613)) (node (lf 101716973740181) (lf 11677958190) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 138001863180336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 972855590743834638) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1677910037) (lf 7895891089861657165840) (lf 140751984590928) (lf 1677910037)) (node (lf 1564861) (lf 918828890305691692) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1062968266563715099) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 1153011674626949142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 9076770951952484466724) (lf 11074084997)) (node (lf 1035927981061849222) (lf 10201235480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 1130493675550572552) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 7969822176946659196936) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136398098436) (lf 13087408144) (lf 107757508788272) (lf 81000834017453136398098436)) (node (lf 61026049810471) (lf 783712105391308828) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388905489) (lf 882790749182656534) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 8560172032700990390284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 94562832375852) (lf 1153052358839484472) (lf 12013707411)) (node (lf 31339772796951) (lf 131953610063926) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288981) (lf 17181138992) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 9002686729286012026900) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972893705) (lf 100065222246416) (lf 1153049062452035672) (lf 5972893705)) (node (lf 4094074925) (lf 1080959575597416494) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1130538762238869612) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 1044917583902015510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 1107976775717486630) (lf 4764852231)) (node (lf 7046897701) (lf 9371729699350954491928) (lf 7046897701) (lf 7046897701)) (node (lf 99135164195684672269221896) (lf 1130533257969762312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 9076689871766028861448) (lf 15906726091) (lf 15906726091))) (node (node (lf 7526974222789667537028) (lf 83567716098072) (lf 134148203872304) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 1144000075715379228) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309182611) (lf 137999715794980) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541480) (lf 9076897039547911536652) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321931657363) (lf 117658683621448) (lf 8560262135479863541828) (lf 86321931657363)) (node (lf 135802505322663) (lf 14362001492) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 1130531062973005892) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 8560117993903508357140) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972878684850651272) (lf 9371720687753653223440) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564855) (lf 9371864822732938641460) (lf 1564855) (lf 1564855)) (node (lf 843811) (lf 5534689829625983565832) (lf 843811) (lf 843811)) (node (lf 3506473) (lf 7305658340891777351716) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 1153029267886997542) (lf 1677860873)) (node (lf 15772016811) (lf 918817895189413912) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 891797947766325260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1153049057083326472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222791) (lf 11544059948) (lf 140753326932016) (lf 11745222791)) (node (lf 16308953267) (lf 11543314476) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 1130511269750145062) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706416615604) (lf 8560036925811680657422) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10256632912558071889926) (lf 8322187331) (lf 1098987168514834502) (lf 10256632912558071889926)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 140754334302278) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 8707908119275567382548) (lf 3227907) (lf 3227907))) (node (node (lf 1946361873) (lf 9371765723749927010320) (lf 1946361873) (lf 1946361873)) (node (lf 614467) (lf 9371954895824997842998) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 6125057697579801018376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522871) (lf 7231952429390097743908) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286731) (lf 3350935) (lf 8707691955289546227748) (lf 286731)) (node (lf 1297089471120080912) (lf 8855355968876922372112) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1728707) (lf 123151745450056) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 738665111048454152) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 3482023) (lf 972868784883367974) (lf 84122371432583)) (node (lf 59926672416805) (lf 83571205898264) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1062934733606715404) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 639588116121894924) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 12080930868) (lf 7305793459875714990136) (lf 26939175854093)) (node (lf 31339638579221) (lf 131952938975276) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 1044926383417786406) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 1098956382188994574) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615582834823) (lf 1144037459110920259) (lf 1153040265150922822) (lf 100615582834823)) (node (lf 12416622745) (lf 8264952087519248678956) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 138004547862608) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 9076861015148939018260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 972867685371740196) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 702645110390882328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 1144037459110920276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 882780298319101960) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 1153055656166457382) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 117658213859356) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966907023) (lf 85222083919892) (lf 14966907023) (lf 14966907023)) (node (lf 140203773452463) (lf 972854491231944716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44533509398537) (lf 15033983072) (lf 140749837041720) (lf 44533509398537)) (node (lf 101716973625493) (lf 12080283700) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 118757658394672) (lf 1777753) (lf 1777753)) (node (lf 7986913337) (lf 8560262105793049591822) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825410071) (lf 6346382602065745772560) (lf 140753058463824) (lf 3825410071)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130533264412213352) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 1107967979624464406) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 7046750245) (lf 139648178307096) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852101) (lf 828747552714588168) (lf 48933703852101) (lf 48933703852101)) (node (lf 925801) (lf 7969876220142187741192) (lf 925801) (lf 925801))) (node (node (lf 112710479093899) (lf 79170474893328) (lf 140750642249776) (lf 112710479093899)) (node (lf 96218744414351) (lf 8264952078723155656732) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 1130494776941264932) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510992432) (lf 1044912086343876620) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 94568939749420) (lf 8560181070686570725444) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 14362001480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 138001057972280) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 738671708118220820) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 123154966773776) (lf 8781713156148537688168) (lf 101715094462601)) (node (lf 8389107741) (lf 9371954891426951331886) (lf 8389107741) (lf 8389107741)) (node (lf 6510288977) (lf 7305541231908302716936) (lf 6510288977) (lf 6510288977)) (node (lf 3277089) (lf 8707908120375079010326) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 7046897673) (lf 9371756720948718764056) (lf 7046897673) (lf 7046897673)) (node (lf 13758980235) (lf 140754333794312) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1071931485487497224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 10940022812) (lf 1071975465952673840) (lf 1171471)) (node (lf 3288702993) (lf 918820094212669468) (lf 3288702993) (lf 3288702993)) (node (lf 64327672045637) (lf 1062939682415673380) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 6789140487533087719438) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 139646433034307) (lf 9003056050843736145988) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 123159664394326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 1107993270875504708) (lf 778267) (lf 778267)) (node (lf 9445881521099197104318) (lf 9002893894868871446548) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 783705508321542160) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1008905280899776564) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 7969660047360073564168) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1153012775078117412) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 882795692287361060) (lf 1138821)) (node (lf 1351843) (lf 79173159387152) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 123153624596552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477))) (node (node (lf 79174032212100) (lf 3424633) (lf 1098969576328790054) (lf 79174032212100)) (node (lf 90671650296583557193433100) (lf 9371909843336049639448) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 738675560569667598) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 6051207673089068548108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 589859) (lf 8707746009480191049784) (lf 44531361898505)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 1071947981182058534) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421719) (lf 8560117990604973473806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145159) (lf 5756068777307456864272) (lf 1153049061244076102) (lf 118209782145159)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 138005084799056) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 738672805482364950) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3440973) (lf 1098968476817162276) (lf 4630585349)) (node (lf 3691372583) (lf 9371648634557661675544) (lf 3691372583) (lf 3691372583)) (node (lf 15503777927) (lf 1080987064193646688) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 1044909887320358920) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3408255) (lf 101160438923312) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 139648446742556) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059348295822) (lf 1098963531162615828) (lf 122059348295822) (lf 122059348295822)) (node (lf 1974385) (lf 140746883989516) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 1597564) (lf 8707908139066776682552) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 12080611380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603545) (lf 129752774836272) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852597337) (lf 9003056021156922195982) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846103) (lf 7526974222785304559632) (lf 140753326932048) (lf 48932092846103)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 140753058881640) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 8560172038198548529174) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3490135) (lf 828753594659766310) (lf 1105927)) (node (lf 3825524745) (lf 8264916047727113371672) (lf 3825524745) (lf 3825524745)) (node (lf 48933166948361) (lf 1130512367248523272) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 9076680864566774104072) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293082253) (lf 79173159247888) (lf 1062958370958917680) (lf 95118293082253)) (node (lf 131403384938639) (lf 819740902410338332) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078755344) (lf 137999715532836) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192107241) (lf 140746884251660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190542357) (lf 1080962877555081268) (lf 1153030369411907652) (lf 46731190542357)) (node (lf 101717107957911) (lf 17046683720) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 891820488761327684) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675216444) (lf 7231871355800711905300) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119307280490633) (lf 6715389541134645952528) (lf 9076897090125446414440) (lf 119307280490633)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 6124958618387998687240) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 9003074039953478221846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 1400875) (lf 9371765728147973521432) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1130493675819008012) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 8560262102494514708488) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1215997189231337478) (lf 918820090991370268) (lf 1071984262045827120) (lf 1215997189231337478)) (node (lf 11216124826914795126800) (lf 85770229153820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632852) (lf 1130537657895387172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 7969732108252646506510) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733705035423890) (lf 1080976068271767619) (lf 9076861041537218084932) (lf 810733705035423890)) (node (lf 3825655861) (lf 131956428636256) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 108862053679174) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249067233) (lf 1153030366190682132) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914386137229) (lf 8855247882485865283600) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750240579768) (lf 918834387863830582) (lf 140750240579768) (lf 140750240579768)) (node (lf 1892547) (lf 7231799291609604079624) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 90165322580004) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1153029267752779812) (lf 1138823)) (node (lf 1351717) (lf 1080943083728535568) (lf 1351717) (lf 1351717)) (node (lf 125358017388738) (lf 112158508220492) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906676901) (lf 7231871349203642138632) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3539321) (lf 8781623047872106397734) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1143997876692549656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 1062934733740933134) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090799) (lf 7231862344203410636812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140957193) (lf 13690830915) (lf 8560181064089500958776) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 117659421818926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164807) (lf 140754334040102) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 7969876223440722624526) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386017198214) (lf 6715299469142098378768) (lf 1071975465952673872) (lf 963870386017198214)) (node (lf 516123) (lf 7896125292435443646508) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 17181925456) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 738672807629848598) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 8707836070477622345764) (lf 4630814725)) (node (lf 819750800901554310) (lf 100065759117336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 698139315229851656) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 7231952413996934955016) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 1098979471933243440) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 9371720694350722990108) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 1130493676490096662) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 7305793435686459179020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 783720904101576748) (lf 9003074058645175894072) (lf 1204243)) (node (lf 9002857884217955877012) (lf 12214501430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 138005084799024) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693418338862825560) (lf 6051207677487115059220) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31337759285257) (lf 94567664025616) (lf 8781695132953935151192) (lf 31337759285257)) (node (lf 2056363) (lf 918829987132964910) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 1108015258624950299) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 8560181045397803286550) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 1044926379994775590) (lf 4764803079)) (node (lf 3288637449) (lf 783709903683698712) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874249) (lf 1044920334828765192) (lf 57729796874249) (lf 57729796874249)) (node (lf 16108036324) (lf 8560181037701221892104) (lf 16108036324) (lf 16108036324))) (node (node (lf 112710479093893) (lf 10939990040) (lf 127550328799280) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 1008892084880998428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718215763) (lf 891802896575283236) (lf 7718215763) (lf 7718215763)) (node (lf 1153054011731837160) (lf 9003056020057410568204) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83417800140907063963435012) (lf 112163272884296) (lf 1098986069003206724) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 131955086458956) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687640) (lf 972885282054144068) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902529086) (lf 1098959680723877908) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 972861642219094152) (lf 7895981161854204739600) (lf 9076897092324469669996) (lf 972861642219094152)) (node (lf 4228309039) (lf 918833285667848244) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 8707502788712033533960) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375401) (lf 747687701318516772) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3211631) (lf 8707745999584586399782) (lf 13356032135)) (node (lf 11611234443) (lf 1143997876692123672) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 828747552983023628) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 8781695088973470040072) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956871) (lf 1080949679992627228) (lf 1071986461069115440) (lf 9731956871)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 137999849750566) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 747675606690611214) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 123151745450051) (lf 972886377069412422) (lf 1237015)) (node (lf 466999) (lf 139654083887216) (lf 466999) (lf 466999)) (node (lf 2056413) (lf 1044943975603830854) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 140747421122580) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 819734302656217104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17181409464) (lf 8855401025763917086774) (lf 17181409464) (lf 17181409464)) (node (lf 1925283) (lf 8559964864919107715080) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 1098968476816900132) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 8707755005684329529380) (lf 1204363)) (node (lf 125906229502117) (lf 6420169582758764707864) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 9371954907919625748556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041038983332) (lf 8560036922513145774088) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3391869) (lf 9003056034351061729318) (lf 11476770955)) (node (lf 130303739125901) (lf 100066027552796) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 85222083657748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 8560027917512914272268) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 14362001443) (lf 1044936275599687736) (lf 5435957261)) (node (lf 134702591025331) (lf 139649654702126) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 108862053597232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 1044913185855504398) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13745439023113) (lf 8855121781696298680336) (lf 1062977062656868432) (lf 13745439023113)) (node (lf 1548467) (lf 9371864818334892130348) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1130533263338471512) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 7231871356900223533078) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 8707908128071660404772) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 747682759421771784) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 774698305241579536) (lf 972885277557686320) (lf 86321394720907)) (node (lf 61026049777679) (lf 810733699665920028) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 1044920335768289302) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 891789697402585100) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 918828892922937388) (lf 9076897063737167347768) (lf 14161191059)) (node (lf 31339772698647) (lf 12214829110) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 17181925424) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693417238545760312) (lf 1153003977911222292) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5973155865) (lf 9664266256) (lf 8781713147352444665944) (lf 5973155865)) (node (lf 4094074909) (lf 95665833803822) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 140754334679156) (lf 2089183) (lf 2089183)) (node (lf 3522845) (lf 1062931982679932950) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 140748628820006) (lf 2617434119)) (node (lf 7046733833) (lf 810731500642664472) (lf 7046733833) (lf 7046733833)) (node (lf 99135754527527676485877768) (lf 1071941932593037320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 1153030365385375752) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 918817891968114712) (lf 135247849717808) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 918820091528314908) (lf 62125695688749) (lf 62125695688749)) (node (lf 1089988771729391762) (lf 972867689868099620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753663525096) (lf 6051198666989325418510) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 99516071190675) (lf 117653516124227) (lf 8707836088069808390212) (lf 99516071190675)) (node (lf 135801968320663) (lf 15033172052) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 1062957274601717828) (lf 761931) (lf 761931)) (node (lf 141304358887647) (lf 7305793440084505690132) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 237595) (lf 783705504831881232) (lf 237595) (lf 237595)) (node (lf 1564847) (lf 963869282075836468) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 666607514862911496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522857) (lf 747687703466000420) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 891803991053746214) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 9371864807339775852568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 85221547048972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218402152652) (lf 9076861008551869251592) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 783705509597364358) (lf 11543273516) (lf 1099009158747635760) (lf 783705509597364358)) (node (lf 16308920467) (lf 112161729380396) (lf 16308920467) (lf 16308920467)) (node (lf 52232641372183) (lf 91269867634726) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443654324) (lf 828740400520232974) (lf 16443654324) (lf 16443654324))) (node (node (lf 10256777027746147745798) (lf 1080981565829988419) (lf 1107994367903793222) (lf 10256777027746147745798)) (node (lf 466969) (lf 8264925065921484406828) (lf 466969) (lf 466969)) (node (lf 2056415) (lf 138003205521488) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 8781695095570539806740) (lf 3260675) (lf 3260675))) (node (node (lf 6509797401) (lf 79170474934288) (lf 6509797401) (lf 6509797401)) (node (lf 680003) (lf 9372026953419035902006) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 738665108900970504) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7305739405685070168100) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p35584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c2708412a5471ccc817452388064a8a290c5210af6148a98ec0f91dd94c6e00280eaa63303cc09853178c324a92432c40110c905fe1fd842702fe0ce440e53158c561404213531383924c46033809086d318f4035843086cf0d9c1d38368a61f00e409592f0a61b01640bf530b8c1a194a984c8890f454c1e2fc85ed260b144c2185303802200340c85301801a064a19cc87d0f650cd619c839f066948ce03b9232a5ff16dc2ea52458b7e1a6c3b0419787ce49120cac197003206528f9c20f0086088a381c463095d05ae09d816a8dff1c0c2f286fe8d13007c06391f28d0b1a242f18684a5fb1d042cf80b10abe19b414a92fb914a1f8e44387e2814b12d425680a501fd4be613882c4a5ef051c0134f2f813a036a795c3e306c13c367958f0c9e231784787c5e30d593c367868f0f0e5e3c42795cf2f0e6a1cc47954f2f9e4e1ccc79752f58afe12ba96cc13b02e149d693a92d91d12047478052f3813a03fa978c09d01bd1c8637187008e3b1c742f68720a5df436486d86b121ad4bb6521820316dd4bae108823f8c7e08fa974c5a5250d4b9e55581fd1485491e1ef92468bb315c42ec52df8b6e17442ecc575095905d60ba92de8baf17642b885d6916f169c9434805916e0e6c4048804a5cb0d1c45887fb91221fea971c70b0e0e29ba970c6370eba1c6a20fc4010c32107a96fca4125bb07f455441f983c607e296dc3df0d594b6608881051d494b5e04e80dca5ab079c0f180dca5534aa486b52758226047c0948e86a4e749cc93a52d3842609dc01352d187be0fb2967c0f702654b3600d85fca38718b4212c3fb0849105e2008416a27f44fc398872f225944fe89f873523854b2e1fd8063084d4b2617a83b8a58f049408b8ec6a4f7072493d52c58e4e1c9489452c3809205b2960c2110c7617f23c0c7d30f02207c21452bf8286142c26f52bd8b6e12ba95dc63b00d208ea95cc091012a019409849f1a57227c437989eaa5731bd437b8a0ea56f226c3c947e991121fa295ad29910694ace40b88990f2122ae45588ad10794ac613a82d0a55f054c3798cb0a55b019425752ab89d6228c420c891108147ae3a091eaa553437439190dea54f1aac07f84aea54b1004951c03f08394a86024841c8dcf1b9c37d47c984161f2410d529f9146223e39d87878f0e223a94ec5950e954a6e1fc8410a533226440b5297953607fc519474d8e821d3294ac117024a048c752529380ca01ac2574c9999c60904683474b8e821d2a61cc06f251930de64c8c39033a30da64cc1b1034a3262948c74107821d32947c62f0c994a3603b84aea5171bec372c7470dc94a2612c90108c030fe4300844908214a1e2db85d08dcb1b942c6528584ea028c07f40e5827605b2070c0e1001e039293fc7450b7a1c5c3b2455f878a19b43a844858b7249fa23fc47f0abe1212941c5910a761722940c59f0cce47aa93fc7450ede49f61f0876682eb080c1008a1a82df05bc008817487ef083c01e861b065208a21fac3f7073a0fd204ac095001a024a93dc067012549e602484188ef7002c3bd8778a4ef479442c5275a1c642cc39690f2a4e749cc858872b21d549ce39a8729217149c61f38768a4df183c20b526d84220d5411e526b8a2210c2934c2110c6a08ea933c0a3058e03fa932c60d0c9d498e31e86e306b21c7a930c2fd0771466e17a83629e6301240b84f2d9e5a447488f872922493cb679691930e5a4692796c7350e56466a789d2611e623cb439a8f12a4c34984793872b1e19498639687291e1d1da63a28768a4bf1004107804b004d497630a848d083d496e44d87a890eb226443a52598c3a012c20d525790ae204a92ac6e30e3d1f2e2718a708f071e0c3e540a783ce029a929c5a524a3118c24b524f8e8a08fc31d863f0ed1493631f823ca497084411f414182820642924c13b03211ef62d387bca48f09d416b522b83c648aa922c7450b7e1aac3b352438422190411f5241879a0fca91fc80f247b22243ce522983c648a291dc811247321f43d552378dc61bea3fac5a5092d1e363c687f4a46b226c40652338c8208f2424c8ad10911f8645087e0a463479c42d522f909222b444e484f90c6213a916c787109948ae2d49229879a07e23e4c81310ae1f22913c3cb241947862d491e08f731fc444887b88ec71d143b152258dea0f043a752238c8e08647f952218cb61a02442c8850d91487e3f888911145487613a82d2a43718c432646578bc21c6a32ac6550bc2195a90cc78b114d227e31b871a8f0b227c334878511061b32442c8ab115a22023c4c789110947f61e191fca42f479444e521587960fb2904c3bf2411484e1c391e2a423035c0fc520f842608541dc520d84ea0aba905c6470d9547c63a091f08f1f1e3c3fb8346a4131d042d186f50e9d1ede45087b68fdf22843f75207880a101c2c652058a5a1354277520389aa1412900d1e90d9947fe3348294a3fb168c3348750a3f70bd48fcc275079e0ee28fbcaa114722c8c8fac3d102ca07da8f9c1f903ea0f440b851f18b461d3a432c61908391f3644c87cc8eef1ddc43285de8fcf221c3f351ef858a22043f2c8ad0fc947b609d8026a3d71b243a891e99106479e450889ea3cb22b445551e387920fb28f0c1e301b21ef61e981f88f171e2c3de41f783c607da8efc663076a16328eec4690959) (ReplayFast.packedGroup 6 0x8c419d8341071240c419286310ca6179438d87c587c21db41f94423a052001c2118fdf26be381a3c8c60f0c1a4d1c80744239c0e06ac027801b00e601bc3c880731f2e06940d5933300de3bb40398f970c6a4064027801b02160fec66e8cdb010a1e5c4038821262a189c818902d06ae0e2411c83c907be0b241dc831d05f23d1c38f84f508451e4680c8f971c0e1e447764423805a108c0424791833618d4999810b010a1e5c211880709ea140441090310c4e0d5c816871f0e3a08e42f2869d0c9d06ae0d5841180d21faa0d5ce070f2240040d580730fa506ae800824f1fbe40047cb81ab2666013c006801900de3bb408580850f2a104444487c502da07a410247ad861e13a40ad45db8bb61092211c797100e20841fd8422882318d498584108f231e44039879d9fbe40041278e068f23381c3ce804f2002381c7cb824f1fbe01bc77686350336006c99980850f2222643cf87ad261a01bc776804f06764c6c0be530d84720ad4077479da0021e743e9c24f1fbd1e760379358812717ac33f4007800e381c0498101011e00e474d811d1fdd024e0038e0720521e7404947ab842248ca3cec633080610c43ce93050a324d1481347a9838202423cec633080610c427a8f970fa64c2c9b186550ca640bc80786af0bfe182c1fc902b0f520244014803b00723d1c74d84e908f2104c409880f10ae2224438879d0f560a2c7f747ab8cde02e432c809926a91ea680783f9205e066c0e981cd204e3d1c2708139006a27fc209880b1022226443e87ad0f564c343d48eed02563a6a3e9d0010c66194c306902f0fa6207e39990268fa740bc800926b26ed10467a39001205e0cd41878a5e812740640038e072052104404993851f2e066c048803b1e8e1f4c0da90268fa74ce47ef86551fde024401c8e9b00763d1c01f900f005218b403183fb03d64de42138819103e226c42b879b0fa64dfc19d9302a6ff18b4031820d04620ae416d902d26fe02f29c2c19b012200ec9c0c19d1e8d024e81480071c0e10440499018a65b1b4c94747a9806604e427181eb02b11e8e02e83fb09f2109c0bf881b000a22243d180e881271ea40478093007e00ec0e9900f1e8e409c27189fe8f531ea47cb81c7012200fc01d803927091ea69968fdf0c5a018c9c08e9b0f52024401f803b270b403c7a393850f96409a9c2cf471d36336c0f58a2303ea169c2ac47a987f6074c0e68089204e3d1c27c8139006207ac213881911361ea40ac84e509c640bc807860d2707100420e538180724ca4048532d8caa0fec108863524da08f4329930b1f2e0cec1ab85ff0c1640bc030903120561b843158501262a206440e889b10fa219c3d9818100124cb4819537f88f21b3c815537d87f61f544038821084e4de627a8554882310442ff9378a6f71094076930910354de632986350fd54dd6393902e882310443f5cfdf26f24002208d01926ea104474d46978c9e17f413e869705ad10469b8900f006618d4108823b056a0fec32a86530d5e182c81584790822204c42b87eb1fde0a2c1775375a0024dd47ef937984923fba9aec80d1136018c9ae53758c6a084411d823d07c600e4800937501214dde3939030a6eb484c1bd8b22a6e70f741b0839f07d94cbe997902ca6e318d49a1481791321eb2003c817000d4d4e200804526a54dbe192936d863a0ee29b5c46309654da632c866ea6cf0cac0b753058c66100c98253658bde17c4013434f869e0ee29acc10b1dd94d4e248841aa693123c244858ca68f13a4817526b880618c493546278c4e109240bc1231fdd001e8148007102e4d8299dc5ed0df5205e2ff835d8c6a194a1add347205506b602b932a805f0d6c1ae83b8800f40a400393490c6a4d82003d361102e001c017903126c6403c8138633080640ac108823d04764d4c19d83e3200249b41a68f9709f606b2017d363201e00bc81393591fbe015412790012676203444d8793037a02129acc63304224d6411e53638c664d0a0d6c1ad00a6337466d83f9005e02143c987911136226440687ad263e10442098181205e11e427181371d363d1c020832b004e05cc04f81ef07714d661ab88c0a63b4adc04248c1a6b24002003c8170c66100c81584310ca6195498585130a2217a4307902f1f2e40c480786e100a60fe4003823b26c1001e35782b50d3e40b432c86250d2221dc43f889b100e219c3d385df000e2304076931c902f40649ac9001102e4d867ef935f84963fba9aec8192385205e02b83fb042218d4936823d1f2e0d5c8189315102e22643c8805726660694042535b803e038a9acc2611fdd4d5e305864ea6ab40b42548eeca693182c9a453538e5a40c29a8c65b0d054d3e1ab823ca5431004950534d8daa193a9a5d3210cfd4d2632793478daa40ca9a2d0310e4a4c2c81753438c1e194a349c6af0eaa1a6c816865905721a4a99dc3f9005e104c98f84e3267640bc1958f46a68303e4099533f895204ca95bd2b710194cf60f78172a67700bc98f902f0c1a1c82996c5df0da64cb299cc63524d94cde108823ca66b18d4108835f04794cce014802f201e4cc6200860f08394cbe3699032a65b1964816532b87f618ac27b8426a4ab495481753298336074c0e690271e8e13e409c817ea64f15f424a53258be61ab2287c50f0a161632991c681264317cc37d531f87f2)) (q (ReplayFast.packedGroup 6 0x117c813479d83021e723d9c14903b106060be887f00d23e5c3d991fb03011ece0be87cf204e074c43f806904223e5c030805920323bb432087fe830305f43e7902703a621fc03482111f2e05fc2018641246608ec19d87b10122025421882b50fa63d1c01c810109ea3bb409c8e9b030202643d9924d01d91f3e0be887f0fbe1f3a926c87d0f4947ee0be87b12701117e18f845ea067007c06d487981f204c218fc4030a220da20bfcfef000e49ac818817f249908f632d867e82ff47ec92a900102fa001c391902f2066019c0bf819b19ba336c1088355071208dc11e83e907d60c7c31d8878a4d74954800800702fa1f7c926525586fe05fa1afc0070e6a0d7c81351fb82fe3e5c9c08fef000e47ec926c24d1fbd47ee0be800723f640043ef90310e4640bc924c32b0dfd47ee1318006a3bb15c4816c575095d40ae30a935290f70f8c8fd417f82fa001c0bf90270e6a1ca480090310fbe21ec7ef47df80d210420bfc17f10fd1f5640387d482ff05f40bf806926350d7e39590310c7e14541af87dea053119c24d500f869a0ee2703c1eb016d2306231849a82ff05fc43fc87f1fbd203631b880c90ff001c43dc24d1fdd219e01f9312907f196c8ee417f90ce001c0be8069082240c441f817d10ce01a480c800703a605fc21b8091007e403a0bfc17d10ce01a420890311e8e001c80c862310f63e5c09c850102fd21ee003817d00d210448188723205e074c1088cdd19b60d5411b823d071218ec1e4831f07be21e61dc82c7064921de40d930901dd21be108835f2499219e800800704c63fba42bc5830a49214e1aa80732491213610883570c7e08e241fc729204d20ae23184ac8d1316a4344441184221042414c5130aa9207e42d8813914220fa209c3f9082520363ae8718847f01cc108835f047d05f60be8fee8fbf001c39892548fbb184c91b47d18c4610923e7c7cf000d1e763ce80068d27084434947cf8e5240c23d7c0fb004d1e7639a90008f23072c2aa47798a0615bc426889110a51a4e1aa923288bf1cac818417d82fa381a208c63f269d0d463559270835707442aa417d84ca001a004c13903460602003d02902fa18cc985902f000e409c0048f9704d21042004cfef02fa40a400390270c664c2c817841103561e74703817d00d640a43d88f47000e409c0d181390012017c31986530c161794201843109ea19541a8818106761c6c34d876d0db50d460be90290c66100c3ce8e0700d610c428b81ab0f623d1c09c800900be05dc9b1900f006a194c305902b07f217a42f28655041a336c3d787b3113621f4406877910f61e44005869308f2025c38d8e9b06a200e497b4007800e06ac3ce8e0702fa01ac81487b11e8e4d8c80783f906da18cc210852703a6117c04888290072218c74d87dd102609b23d8c1cd26191e769af80088f0301d498244b1894e1632134c40300ea1464218400982fa40a431980071fbe01dc0d58211047a0d5c210800906da09a43ef880910564d1422f44118e4a40c2004c007010605f403b90290c6606ac9368f9700a64c2c8178211047a0d5c81886e1067608ec15a8403086213d49b186550ca6403c357869f0bfe182c1fc902d2056189432c869110ee21e444d888910ce1ec400441ab8356409c80084b1254506ae814817d082201ac0d5441188221e72258c17d20521076319930a882305f4814863300ee4004329860d205e207c814817d03574004319926b035500262ef8009030105f60be804f20320fec814841d1c0e019c03480651f2e3f7c776820d0c5a10443178631205a40c415f8501068212c2208cfef083a381c2089029000e40649a1900f086a409c0e980950202194c305902b0caa05f40328eed00d23f7c027932f096b0adc31684b510fe201c3d380ee882305f420e84111c0d12d632c86b50d2110760be8007203210e480790290c1e0074006841c89631e04118435b88c61632192c4b10afa12d20bed01907f6001c814817d06b6409c2218435064a381c8078fdf007e4d0c031862d012218c40cd81c7039a40c47cb8f4709ee04e41a081810f6621f440e84288f3f22643cf435b87f640a47f788c103a6195498d80910d5e3d1c008803f0072403c74d88130c4218d431786311fbe40b4818820d05721f440318f9710ae08c43e7889b10de0d6c994c28b0c0611e49b44857867606423e8c20d00c204e41a0850104621f4443e87b3033a0602409d0290caa1abc32985ff0c1640ac14584790f22204c42b88710cde196499748c19fde40a470388c10c6a092c7ef48c19182381a0bec17d20314c6e0e7930d80760242950c60f25412986200804508392306814800708724d0c80747918c1e403c2ff8791006a10523f5c76b034316e42ea417d83421faa002c00502f9068619281a1204d1ffe11d87d381f20252192c007205210d49b8900e8343400481483251f2e40a431a90011182381c329930b205e1f4c048803b1e8e0cd43c8830f034229823e9d02f2002073c7a383350f220c3c5934325864a40c43e9860d26e91f4e1ae9028884722b43ff839a864b4cd481441aba0624c2c9ba4007800e06ac0358e0700ee4d820d5c007205240640d5842300d23f7c0328eed1fde0adc31680671f2e013c0888325204e1e8e0d487a2864b3fbc7768f97056e18b4994820d0caa28e40ce8f4726fa) (q (ReplayFast.packedGroup 6 0xe4003933117253a7e05b803925453a1692190051fb209347f440b792c24c1c99781cf03a6001c0cd80b7000e3a14994490fa3fe49e23e3c0eb121e4ce23d2cffd1fb502de74280b7258a47f477440b79d3e3d2c02c92bf08663a5c7a18099006207ac07587a10f4a1e6c3e380b70972081a95fc059201a3a64991803308ea026405b87990f3e03aa7a5cf9508663e4a74fc06b114240b474f92bf0132083402d93351ffa0fe422480331e9604e40759339a6121df27fed01304a23ff299acf9b08923e4a999c57d0ba14cbe0038e85260e4044994c131137d408e27c84fb204549b641c880ea47f171c5a451ffa47e02da808d1ff00d622849369011089240d2605c0070b8e226c6054f379e6e3a3a991ce9903d63d1279bc1eb1e6d4c1e95d9306a61b3e447ff930d20054c567c68fdd1fc24c362e384f918154c1e01f91dd27061064982c61511814bf62e3901aa57700fc951c06b257547f603588a099b318bc1924cd7807e4cc2501cf9908763e524ffccd719b216324d6c37706f62c822edc5db2535258650191fd00ce27fc4508961007600e44d68006a3fb019c4ff88a112c200fc008800723fe07240c94f499fba3ffc1248fec9dd33bac2198ee893ff27fc501c06712c200440c94a01a03a3f741268fec93ff47f40038961002200fc01c92fd007626b60e480891d0a28048ee889b03ea280c4d689ff0a523a740f58f48a3fb258400880670326019c93e902d000e2584008803f00724bf40e4808923fa48cc74292a2a5fb019c9369271205a064c8fec1c7039247f48015271a4e24074224900c9d3f3a7c2248e96a4db114c223901292c32584033800724da22840478091262604040e3889b20063ffc2e3843b181613dc805835f24aa3f6297bc5b70aad4b76298854b14e549f631c8430a4db49b493e52c59de2112477452bf9fc611247ed52bb886217849c1527d92c2019c003927d1726023c0488101038e3b9c80190051ffe3fa402e85c70c461b0c21292b5a56a1342951c5c7140549f64b0806704d249f4940c1c7012149fe77784531de1410636186bb208149f6801900b0e524012779c6af0d824d5c779527988ea1802938c43d0866404a937c615083547ee31186c323f549b60e48554a4d715ec2c184aea4cf11ac0135263a07a195292ed03504c63fc2922c0bf004d40f63b883f4a063169c0fa4e858226047c7424b93a062406c21e903492c3019c003808f01224c4c0808131248a08441af902d064a226c31d823b266e0ad434f818324ba47fc4b08eef20363fc481e805d0c56109440d930901da025c01385e70ca2098c81a49618b8e302c4b08c0d004e03045c982e91fda13dc7fc525d8802009c0618418a48b4914192836d24860fd492cc6d30ca949567a3881b10721344927c6af0ca949367f082491fe149164509243a44a09441318fd6a4674a1c2db87cea44b3fcc1248fe2a42318ec11d51ffa3fe406c2199010a3ff111c21d900ca3fb3f841289034a3f7109440d883923e313442e08556a3bf15547f851c38b6e1c0a005d239001540c6229843b203940b63208430915b044c0948ee4914318cc218489ba50e16dc81644b580b612d244cc741250122461e292fc9113084492748878e92477a43ec3c523fd21ae35a932890d30fec98a48638e464b12430c20325b9157e3a0855e90ab16a490847538e821d4a10dc20b043507b60ef81ec881f0fe4207441587f21052118c20d0461109e1fd84268eaf1d0c3ab47598e861d62428c74123f920263a092248e9f1d043a7442987f610a23a8c7410ea11d6e3a1875a8ffb20243fe47bf90121efa400c8631001211643188609067218c422480790c620ca3d3c8070f4d1e5e40387969063221c4184827910e209a412c89110491fc644887f08fb722443ed477f91421dfa416c8a1105915be456856e8fef22b43fb47c790fa1f1a41cc88910711e6e44d879a8eeb22643ba45df90d6177a401c8690bbd15be428856e900321542b7439b90060e6a3bfc8010735002e3bf800a8efb1df400547758eea002a817c6132645409e2f986808c4f0174313501980ea4c1a800c1d301290da62018368835b110c0d64fef84224aea7efc407257d3e5e3a292449e8f018c8e14eed880249e274dc3df242933763a2927c99b7100492e487f880249ba437c07324d920a603792668f7b078c3de414783ca051a377c7470ddd09fe109827e8ec31d143b047658e8a1d923b3c7450ecd08ee108823a8473084411c41f383c607ca0fac1e303e907ee0f181fa8457083c1154229841e08a2112c20f0449089e1078226846f084411b441988021062331c7490cc510c620184308603085418044df880e137a111c20f0445117e1e391f08837100420d435f80e621ba1a8c5bf06a109a631e8268859b01cc99c418187ca49fa0bfc077248505f6200925882830ebc1d48362800f3374003817d19b60604033845f203205fc02e80631dda3f7c108835f1fde098c8008355046e0b34163814107721ffe1e483888f3b009c2f7823a86bf117c80c817f00c63f7c0c0817d038e0d7c800445f82fa060422f9027039220a222fc181000e1cd4394872f200240c4817851924c506060c0900102fa3e5c003879d00c2117c80c42b381e6009a156c2ad07420aca3e7c57509651e760bf817d03024004003845f8f3a) (ReplayFast.packedGroup 6 0xa1423a8b90800b47042e384470352002c08080050f82202c1038413263e07a47c391d7039a4d9a002c0590f3e205c00280e8919345bc10b90fb1db20ab424c828508ea292a045cf3121f5002e045800a8827138c209408b80ce43ec6de8db91e62412401e808b2272098c12488c89e63096412082552396428c166913889ff019c047400b80163b6401c84ff1e8246424cec99d238113fe79891c11e6613fc8d64f3180163b64778c0391b6f0194047400ba382002c6db8f329b7700f41564db780ca02a487d808f007e00f48b79049055a0a14798811d13a1267687d826304b23bc2464d1cb21461df631a861109cb4cdc11d822910f6089a05ac61d0451002e87d810701523f448e0800b016a1484035808d007a00ec82482ad1f0e0a140d18992816b26fc2a685351339002e054800b1f0e00ec0e69139016a0a261e583ed05070ea415740b5a1f6041c7e880b5209236dc6dd89b705120a0c2729213044513961ea83df07ba0f844dc89bd139a0aec19e88050ead02d608380a9042e0a14018c2ad136d002e0cd90fb020e02647e88059015204e401887b303d6002c82482ad04160a1445f80b502b348f43be400b9fa204e48e0803d07ee023c8eb806b09ca4644290815907f613e4464800a9e8f00fc20c408b80ce071c0454f45807a088a7a1c06901153d06035808e89ff171c0898527084213fa79bc08b001e03fa798c44723593bd60b283d10b5207da779d1c1048e0944778d04922720fdc777c72f23ad127e3b983e90ed1126624c8575093d3bae33d86d89dcf4944231857109593b96167863b24953b8e1679210915b22b40034ee1870a0fb276fc2b51fdd3a7e14f8a018cbe2802747c3dd07dd176e01984750bb50e6e3f1839a8bb7133441b8835246a4a642ed4e8b82763cc2666c2f5065d332631f823a84fb09f42fe4c0b8af6160c2594b93828e009a539c5810b1612ba501c6611403027c13f496181d611d4273490f856e045402d8099006611d407687a10f3e1e6c41a80b905d2133244dc62f0c161b3c3274819849a40d23ebc60b251d1f1e2d4900289ff226c4e344fd8c02139e93684cc89a300d4089809908ea381a187c3e5077102de2d284948137026c03480b7035702540bcc09101df00e409840eb806649e204dc09b1dca05e48fe8eeb1dc62584770830f016e3d1c40d8839012a040400380eb0352134477740eb9dd6001c53984f9064a3bbc3178ef323e1026e0bc91fd061e02dc4b0809b1f1a28e40d48fe1064a477432a8ffd0aad026e0d58007016e25841878179012a04048fe807b121e3d1c41087d510364c2440c92350c5a017432180ef06da28e4192862f0f8e4c2c19d8231056e3334664826d1fee06743eb80eb168e3d04000809b09fe13f4950856f1fd6139c303841281df28e407782b7034e3fa2487cf47103620e404a81011f32134632a85570d5e13420d5c17923fa3f747f682b712c202dc1878f491f2a28e40d481ab20351f1e5a3817b166505e60bc8ee31de209347724179800e258418781791f1e016405b80950202280451c81a90f8e3f8c7eb91fb1fc11f1e02c8f4710364c2407782b723bd13462e084d082f30c3c05b8961000e01ac04a8091020200a401f80390076243c02c8a39168e244c0bc87c701320674745490f9f363e4c7478f37013211d44874877a67203b241dc03f0f4f183c20d41ab8caa1e9c0ce81ab1e891e9e519869f06490c3e05b8555061d1e962be85d4861f02dc00387a5061e49fc77791fd08763baa3d2d011007e12d6034809086d318c4329430f816e001c4b0830f172602540809011007e183c20d846d14063f6c098902b06d210ec7f09037096a40e4317865286d301640038fdd25fa407c15b86c101de133c3d3883a861f404401f806b012102de3d28c0b039e074c05b8edf1dce0da443b8ef10c6a4c2c19a830f1de921de77382631dc90da67738ee504923b8a05bcc0b03a6073c1b487a5016e25847a18f910202021c7ff8e9f00ba402c7ec88771fd1402e192862f26160cd4591836f26e62cca7ffcf451ffe3d2431a930b066a4084187c30f16453d0e0e78039201601a47a58007064a49ac31d891504763d0c34f80c308d62d2c5a184af097e16dc5a450238d3e08ea805c1d31d09400e1e681f698170da48018eeb12c23b8477784f90f4a302a801d00b06d21e947c8808720063a7e31a823b1d3e0c92801c9610f4a0da47c881012016400c0e6902300ba47fc7f08ff110ef3d1c15b88769f333e647c685c724a9408e7a290230c624c2c9a19021201a13a45a25003a3fe493480151ff800e226c91f50239f2a406c8118b46a017402c4b087a506d201a48ff83250c760e1499b51ff800e226c986923f24b9402e1b487a512c2402a7c7cf8f1f19402e003889b262a48fc91290349f1f3e6c1268f8e9f2347fc00343698f4a25840358369114240b493881d306ce2ccc9218f9120160d047ec52bf8966118c951c0a101b949c63d2806b24fa40b44508007246648fc81a8fe1244b09347f851ff822626fa74fc69f0ca91e960038e9f2022074c3d29271064a47742a886551ffb16dc36985d48f4b01ac450902d0f4a112491290049fb73fc421d8fec9e9701a40474ee98422009a74fcee91d3e02dc01c84190e0616dc2a84f43842218ec99b802705f6051a774ce9f016e)))) (q (q (ReplayFast.packedGroup 6 0x13048ea93c787da0f845a785b10b9147561e5836d070a2ccc39d873f0e12191c8ea87c5169d4f1629385991146210427784d5168e153c5a484c10a4e4f0e45188a71082211427785630b910c5e59191e116862d142cc83cb019e07cc5a6814903a20f0437c83ed07520f743a782a91666228c10b82f3062d4e361e980cf03e605740b1808725a64e32455c4d50a5a1c1c27788ab0eb11ece0bb87b2a78316942e853bb81964eea9dfc27501f21aac1f382d6a77b1a3c3ad53bb8182009a9dcc0f3014d4ede2b7884108df11bc27553b58c2a4e0a9d9c78d108d4ec617986f9270d4ebe2cd873b23ae1d3a9d6d1ad08f54eae0698134a753191c39e53a782ee075a9d2c1d10ba54e8e179938787824e1a9d0c63b04714e7e2d381f6a73b1c243ac924b0e714e4e1e99392a737091482b5399846603d416853978f7e211a9cac7070eb14e4e2d390faa71b033c9c653918dfe43c29c7c89d10114e360f982af0552058c9c4538b85524e2630b8228a70f0c543f8938591461d3a9c0c8a50f124dfe32382ed0d994df6900874aa6f3059419953778ee60fd29bac3cb24490c5e3f88316a6d308bc1a253678ae64a1a9b0d33309354d7e2a79286a6bb191c39c53598d1e22129aac42d031214827c9c4df1f254d4e2f29010a69f16dc2e95347898622629a2c5a726194cf645388450b914ce68f886f3115e479c94e533584b21cfa997c131026a0aa403291caa65319ec06982aea647166c404531f914633063c386470e7d2216442875a98c7318c0d28cc0a62b20b4240530d8ee24bfa983cb4b0cce2d0a97ec66910a24b1697d8290a5730f6c58847f387821be40a983150fe61fc43c588a303da1d4c0548665055d4ace0a98f8aa5430bcc1e086f51012053490f8314a50322bc8f38808a4ff0cdc93cc3af055549c61d482aaa4db0f843b783f2a4bb166c379874ea4ab1bcc22f4af58cda2bd2926c73b24971e1c45852438abe48fe90b91f0a44b0f7c1f9521187be0b5a8ffc5a7200547ee3868758a3e30f643848758a3db0ef42cc80b323c7054c0f651df8c6a08e28edc73923af1e1c45151d58c962d2a8e5c03d0121470642788b4a35b201c4535191a4121bd48b7c8a30f0e1cfa89cc8a51062120287dc0cf03f1428e154904984f219fa81cc6130dfa40462f9867ea0170f741c091e29fff011c1114ffd8c2208927f7c5a724513f6e2d381f89fa30f741c283f09f3700f41134f99831602427cac04102e13e4e020817303c607c42c64f918fce0b127c3c06d23d93bce09d851e9dcb01bc772487b898621ea771c06f1dc539fe30e804b044d2676021822690f74d7494d402d808e2672002c87b23963bcc0028e7f21f600b47c3825720913e3e00682289f0f18449474f4980824cf2272c61d00961392247c48f1e67011420c4f3187ba484a779d0fb005a3bcc8e586d323b53bce00282651cfd1986330827e9db3144c816432d808e0cb40054dbd865208a26dcc61d00964e0a66cc50d0a0e163241cc29b077112c625184b08f2b20e43ca499d8c22232619382288c4f182494d446588ca198a027c2f506c900b68ea80051cfe00b443d91cb0c4e232476c8043009d243e3088652919321ec8e58029000a39fc87d824b04c2095c08c90a322724124166804b008e3f448b78f8700a6067c0428795107246b40028e7f02321aec23a84cc8c4f189c8c880051cfe4d8c8b7844b235921ee0028e7f04ca43ea3bec6410475189e0028e7f087e46b2016c0051cfe00b4027d04904ae43ea016c0051cfe013c89c802d2146092c87d404f800a39fc13090fa805b475487d91ad000a39fc6de8db9024e09948e586110efa0b34114804f00ee01bc7e8832723223ccc7c3843f005a067c3138775a5660212002c7750072001443d913903a643ec048806b00d201948518241049a41248e5861119b2194a3ccc1d301211dd68d6800510f644e40e98775007e4ae23bad0fb1db204844ce8fd122de0fe4019847511923ccc04c80590eea01ac0349191214610cc4874775933a3f4476c800510f644e40e990fb0f6202447c3803d0272412410582850eea1e6405c48c9800a21ec89c81d3133a3f4403287b101223e1c01e819d119241224cec00521f64c4c01e8f31209121ee87d887b04aa412243dc87b21f636f46dc8f490492428a43dd1cb04c643ea40bc06502560724046479f807a4c4a005c61b045100166de8db923820014824803d001601ac4ce91cb1de6428c3d5879f0c8208ec43d88168f3f26748e58005209200f48e0879f04513bce4ce8ef323952b562b8851e933b002c00290490f471844103c6330ca503a60c28146801703a48c891c1001610ec8d6400b9b7236f400290491e92428c01e86110452002c87d87a31e6601940958091040e3b644ce83cf2322001482491c1064e071c7c381f31fa214840f584f915a91e8e8c88db91b7a00148248f49214618b401e800b0202470487d82b70f4609247e891391f1b019c9404f49807a01a43be4eef8c22089a4cec005209200f48e082270c22186c77791ca902f089c3cfc61b1ddd081e124913881d326748e54005800a00fc0749331239503a612c90fa8117183c291400581163f448e0916f21f60904851806904b2472c31a9337067608ec15a8255227200dc3048217001646b422380051e6604ac76c82ad0932) (ReplayFast.packedGroup 6 0x4894588822f05b64e025a2cb450dea0bcc9dc51eb8e0a1c2c3848b47169e16f41f0876d0ec947561e2838127a22c8c5a286f506310b161598afd169a0f1433482c506da47ac5a793f316460e04599870928021e1c8ea935ca80322c445191f10ab61d429f9c36d257319a41e286f50e9a228c45287f10fc64fca5a2c151168947ae8f58b4925722c8c5a682c505662bf433483c50b2a1d4445287e311461fc41b686f527e54ffe24085650b914fce174821905224f0e1cc8312a5732d3416282b315fa19a41e285950ea222943c4838714724fc41748647168612fc36651eb969a0b1415991eb0ede4ae459183c924494ae6242868b169a0acc57e8669078a1bd417486470e9a47a436351eb95fa19a41e293c3162247ac44692b9169e0b7c1388669078a22943f1829127a22ccc1eb93f2a7f30f349fbc14903e54fce13882df114a1f8c14883e106da08649fc8b230d160e1c2428a39169216fc323854b0ed21c1439e53d187024f4295ccb1105be19a41e292b90d1e47ac457875b0ab64bf69fc8750a3d719a41e287e123ce4fa43a88851015216545508fef16910b165a682b315fa19a41e291eb27e60fb41ef83dd07c22ccc5a782c5137e4bf445791e70ea221449fb8aa0a5fb1c249ff51eb969a0acc57e8669078a0f341e48aa11646214445287e305d208648f592fd053226fc13880a910f22c429ffcb1125724ff63478756a7f70bcc1b98312a7f309c444e88a50fca1f8c3c482c30522091c36353f78b1e167c0fc80d116854f6e261937ea3d719a41e2821923d62a849ed88a50fc60a6405480b124562d0a9edc6f5252147ae33483c510a202b49ed4f91914a1f8c9f442c585662bf45888271169a19a41e2868f25723e442ad875123d6227408987e505893e46347875b110a22cc0898f90a7eb164429e85c8a7e70b7c1f683df16214fc60ff8203154226fc9f7c0d124554fb62a2873aa7d714f427753e984e20b7c14a53e78cda167c3a953e58b3e157a9f1c46309294f8692e8b44a7bf2d143f888a324b94f7642284f308e617229edd2fb05314f661c98314a7af1a7c07c84b2a7ab14b4379873aa7a713542968504a7a3086459153cf8b6a17529e1c7510b362d129dcc3150e764e563c68896a65f2104277530788d64ee2950c6790ce617f28edc08902693e0e2d993948daf1bc422f44ff8cb6184c33f42b389fe2d3c1e582b315421b5c5a481ff14721fcc59983d90b621c243ac88af23ce3b868ed8b4c8fe70f7477046d7969a4f0c1598aa10b460f1c27f8b4f07961b5c74d83ed207a2c4495c83dd16961a3c59987090eae22bc8f387510cca4c1c06982888daf0acc55084ff169e1fcc51c85a306da1b5c5a58f8316660e0459186f51012191c45187870e7e43ce2a28b449f071b5c5a5836d05662a8427f8b4f27861fcc51c83d90e124a8459186550c8e4cbc1f490f3279a08b47c187df082201bc0994f8386da36b46d591f905e20c741a28f830fee06d4445873ca79b09d407c82d0a1e72c44171822f21e6213482b532fa6ea43d41718b108daf0db41598aa109fe2d3c9e187f31472168c1e383cb0ee24dd41f985d716224ae41d483dd0a4e4cbc59980a90e1208bc36b834b033a07b43df8b450ff322a492a46d78ff21fec3fb91e71162222c3a887570e7a199434586430dad4a862d192a092231bd49d147f38b460f2c4888b4b0ee240f47e883f306da0e1c59983a916460bcc3f98b44a78713fc5a782b315420f2c4df81fd147224445a58771207a4dd47e88b1116660b84384822f27034414426905e9223168c1e589111d360fb458892b907ba1a3c59987090eae22bc8f391dba4aa2d12488c36d070a0e1c5998b230c8e1c2437a91db101113fe1e584ff24da2d2227fc3e105662a841e581ff0b2e28e41f6921306da0e145918b4d16661bd4179938702a62d12159c3cb23c22d0c1598a3909fe15cc2b8858f0b4e2d245a68b45040614fc4df80cf03e605244888b4b260e12fc37993c3253924460f989bf0f8a2d3c488813101f24ae248ad00b23e22cca488cb490b622d1451c853f137e4e043ac8705029224544888135026200ec03280f3004e058409d8b2307821be43a788a3108213bc26a8b472793156428f5381922a244445791e7026a04c401d806501e6009c0b08b2307821be43a744ff856628e41e590fb137e080c5a484ff25fd4c568e08504a3ef22143648565262a220a27fc3cb21f626fc8f08b430ee22d345a593070b3e13fc3a591d58de62d1227fc4c327010ace1598b4c862f1724422889485670c5c8fb8b2323c22d0c5a2859907960f0437c874f11461fc43c382b306da0e1459982f3062a05240fb85a7169214f48ea42b39222245418b91f7079613fc067938d025a07cc0ed806d02c6057415944ffa3c22d0c5a28599062e47dc59186f9079613fc0a493c8a797191c36653c987da0f7459982f306e64e1a9e3c68f113113fe18b83cb03ba07cc0ec803909fd47de1e5838702ca07740f981d90072033c27f4317a3c22d0c5a28599033607a41e58317060605948fb81f30b4e033c5a489bf0982066c0f4830323ee169c5a483870a4e0fb480593c707c22ccc42c8b4f23ca4f162d891f0862f2d145918b4d0df20c5c4df8b230a4e47845a18b450b320f2c1e0874f1146229c9e28787108a05240fb85a71692)) (q (ReplayFast.packedGroup 6 0x328c1ab8cb29913162c0f185791912317c145803f007612746b18cad08f2343a5becc330242314249fc93f009600fc61d493f989200f4669493986aa4c0a302c9390c0a24fc61d945704ca08ec31a8ce2927f181449c945704ae096411d863518ad181649c860518da09641208c8324d231c2302c5790b161e7401f849d07460ed41578939191a515401f86b50c0a334c23c8b7d17360ae449f8cc48c0b00fc12c82410c0a11e46ad926919f51816120860500761ad432c802903c62df4558866f17360b8443989d30f06022449f821b1496053464e4c8d99d609641208c8c9b13078c68749398f3a0e8c1da82af0b1607940f1857903ce497c023849d1272358c6448cad08f20a2c687c1eb1561323668792691b5124e62bc858b03ce079492f849d0f3a00f401483a3076a0abc49c8c33049631c411d863504ca320a49cc6b5051624e423c860310d62df45cd88710572495c94d893f187e112c67f493f847618d436c49399892092c67d823b0c6a09946ad479d87460ed4157894112720e8c1da82af03ca0eac0f3946128ce515449f879d05a60844013840128b610046438c8d1abd24de12b8c5a8f3b515449f81e503ce24dca328d891b660ae468582110f39362649b893f0b1607942c081e708ee362425682b908063ba467f5465926e07940f38c8719120ae46388211004e1004a2d5455a8ca515464354678b1615e424d5465850a0a2c673546187460ed4157858b0af234bca328c7492730e8c1da82af0b1615e449c8d2f18ea5184a32c49b19960a3449f84771a45518e1228c42a8c30e8c1da82af1281517e2c09453880612ba4a0c1e503ce250249cd45307460ed415789390b1615e424d945f18e209041268c6d1dde320aa2fc1e503ce0a2c49f945b08ee497c67f945d8482001a4a0c227041e179c013493f83ca079c49f8941004d516ea2d847708e631e2a2dcc7f08f2354aa2bd4570482095c61f5457998a092c61d4c99993209641268cc4a8a70e8c1da82af127207940f38d0b28a6009c1079456a8a70e8c1da82af1272342ca2994578482339a49cc58b03ca15e40f38211004e10042f3849d1272321ca2b822719cd515e2008d5f050a2504646c4751b0924e62bc858b0802127449c82871282515c646945984b2320a646c5790b16100424e82871282515c2f3932d1919515e200847908ee354a49cc5e7080224e4145894108f2089c6694939844e31b249bc1e503ce24e449b8026a8ab0a1c63654538bce089a272c64100ee1392a28c329044919c633886770bf9513e109821105a151362ac8520a89709ec16b54498802101424a47018bda1784380429981ae07ea149c299071e0a4a42bc5bb10ae12daa23d1531cc610e48bc54458896112473e5443a2b6394422b916aa88303dc2168324a87f05449f8543d99b212baa1dc4d50a5e13ba89cc59f22724f9aa1cc3a12865487e90f8318a86f4ed492853dd80e21492419c59310664f72a1ac5bb085a12da16cc6ab05ab0b641d482d4a7bf0f449ef543381f21a7c16b543180e210c22afc593267a157aa15c69d2855501638b9404a85f153c45b542d8e0e4f4aa15c3e70ecd212e42591e724a9211e2d391f48f1b16740a986f70a5a135427788470f1a4fc2a14c0d103e9509e1f0876f281d50963b885d6a8471a2c11683df05a5508631f8238a83f1654404541d84e20b74448541b8df20c52a0cc15d282f136c0a35411877a0ba4a0854158b7610b438154138076023aa08c21905314e962d383cd03ee0f843b785b9274a0fc2a07c3c9070e0fc2a06c06f046d502e3d58324a81309a48168362a80f1bcc26a932fa65e228aa02c18b06c9174e2dc85d2a80716dc9b54ea98c8e0ba4911822323e6011c75481eb1ea950069ca873ea7ef229432387890d994fce45187f127e30ef410c837b06314f8623580a6a7bf05940f952fd8b4619a497e53d187be484a454c3c323da1be43df88a927cd4ee61dc831d027a05c2992c5ed26494e062cf8750a4470ba491146e98dd2137a921c5a7034147ae16f93589dc31c1c5a7d29f08bd2d3639d924b0eb106863b781a09697086418c4b4581524fda599c5bf19b928e603982368b5b3fec87e82c58c2e0892159c5ad05660dfc51c42b38b5a0db41628b4b0566490a48ac5a525fd0ace2d682c516960acc57e8b4d078a16541b683f50eda2d3c2d8837b16460f2448a9213115e0e9c8f3874f1dc21bc49bc8aa08fdb0c240f645ada702228c3f8889d23ca0acc5a682c516962d142d68b4923d61db45a785b115fa28e43f691f116660f741e283ed24260e7c59182190dea0c4c1c987590e0a1c1c1b2818b168d4e061598afd169a0f149f051eb85662bf45a68b4514720b145a585ad16920fd43f6c595078a0e1c1c28b2316660bcc10c86f510121fae90f83128b5b28e457e83c50ee240f41c3838516462ccc17982190dea0c4c3f687f123ca228c9f38b430b4a1fac2ea8b4f0b5a47c25a2c2c516962d148f59243a07a2d2291fc5a725fd47ae1628b4b05662bf45a683c50b2a07fc9f88aa116860f3433687c507da2d3c1ee85b10ea248fc59951d58d361212879d3e7243207b23f5c5a50fd52d161598afd169a0f145a28b3327be47525a2c2c5169643cc1598afd169a0f148f58b4516460f249c087710eda2d245a7859527e216c49218b42a703) (q (ReplayFast.packedGroup 6 0x13343ca8084991b0aa43424c8b86d2147a644cc7700992e6e0268b9b18ef182c1034b9b89ce086c5cd8c5698d709846a44c5f927232fa628d25f121d31261d183ab07d9311e31a864e9737092c6834b7d81324dea273c4e703ca079c5be925f1736114422b8d52973731442248c4896fb086c132886889cf086c13284e690eb17cc3434873824e046463f44e790ea317c10d86b910e6312461984e718a1275e2c58581095921d60268c650da221cc6248c330436162c2bc8c51092e1b0c23a8c0289cf03ac23a812109cd21ce10d81e503ce497c434c25918751f7632d92c08eeb07940f1816c84371dd410d8d2b009a1ca469c872f0fb91dd610d8d2b18ea349c43988751a3e188c3ba8c43007e00f468d8ccb086e09741238d1919ea348c0e987df01d624e469c880b19724a640308501084d1dd6014825f04ce111412980571996346467a80470822327c69c89d70336072c65c81170eea21a24ebc0570052045c49c8cb910d2067c3ba487590e600a410d8d2b18ea21d4621825f13ae332c0238c9e90eb21d44398d27043634ac026858b076a0e8c2c083ab0af200fc01e82a9199609741238d1919ea074c320809504761f4ca1984b3092e4d424ebc1e503ce097c13382531996346467a925f0d26015468d8cb908a2067c69180eb02364c720c9c1e50a26064a49fc21d05511f763ee8d3490eb086c695804d0c2e184c43a405580ae01540298d1f19ea1a4c65c4875999634d412e825f048e34646218cf50fbe21d2443c26704be34644648cca90e7086c69581e503ce21cc013820f0422332c1238cf490eb1c8c69c48739a4631d42c585790802346c24b881588ea24623cec1e503ce4d9210dc04d0f06182c10d864e8f07162c2c0862f0c6612b2348c433056519be2f586868c07182c329449d83ca0eac1d881930332072c1b1422188aa0aca10dc6d51a7901363ce821b009a346c025803f1996310c12f82451a564dc467a404d843631d4697879d07460ed4157858b0af210243018479093a01341468ccb008e327c01e8c430052078c110866f2536203c40a923d0f2e089430d8d3509d22f5c56f80ad029a1a42337c4511ffa34aa110c03d188608843378451087234ac1038d1e8cdf011c64f803d188600a494d880f102a48f43cb866f022e1a4604280031c0d19be0238c9f007a06c4621404d8af2162c204849d043631d469784790f3a0e8c1da82af009a00f40238c430cde1a4468c8267049e34ac67a863526151a463378c9f06521a445c1466f993e21d469a404d8af2162c204849d043631d469784790f3a00a41d183b5055e19bc621804d10e61e0c1958b95110e34d2439cc431996096c68c478388f2180c3c1819b03a2070c6938cb9089e014c08b931d25351e0e0f1816e8cdf078c558803b03d6327a20ec12108ea274a10dc21b07460ed4157879d0cde357c20e8c5b007a00ec65594550af2162c24e8c871b0a11d46c4469783a61f4a20ec21b07460ed4157879d0026005420e82651b49107612b8ce70c22162c1da83ab049609846858d4b0c6a08ec20e85fd0cc63b8c34b466f809600fc49b8ce68c0b026408380b884370e8c1da82af0f3a086c302866f0516162c2bc87830936314423b812113ad1e0e337828b03c600fc01d8783127e329408e81eb134e022450e824104aa09640ce8cfb1a82356c1668cbc8f0715e42c5803f093a00ec01e828b08f2362464d8ca70d822e6c1208c9d0c76408a337cc33007e00f401d945518da0964641862f261631ac6368c7907460ec433746058c0a086c5be8265190618bc641879d002600541d183b5055e0eac125825704c231c46368783047618444394b7d84963b8c638490f84ae338a302c58b0af2126c3028119051601ec1d183b5055e243c4ebc13513a5243e23b82651b01181612b8604910f1bcc5ce469183c62ac40a98b948c0b181403d945705161e741d183b5055e162c0f2857903ce497c0238611093a09843489451049633ec64e8d1308f221d62748b948d23092c67c46058436046414586050d2121ce2f986968d233b8c03d83a3076a0abc2c58579093604bc003847713a51816317890e883b0ec42c384110d21086e3ce8013002a0e8c1da82af0b1616041d585790b0e221c30282d30436095c1328261083a1e0e1d8858718da320c63b86110c6a10443c1441d8af2162c3ce85810b0e221c1da83ab0c0a0b4c10d825704ca098420e849d05ae0e8c157811928b60a2c07c89d290e321c492b929a8f0717f4348d4510ddd107600980150762161c0258ce319a218d430784110bfa4c2c377421b876a0eac30282d30af216042c58587110e1e7400980150762086c3488409127e096412a8c57188e18d430784110bfa1bbc20e84ac8d23086c619828b07460ed415783ab0c0a0b5c2c58579093a312423c80f916fa274a10dc3b50756181416b80f90f3a00f4a2a85790b1600fc24e83a3076a0abc1d5860505a632240f185810b0e086c49f8c7904b209546ad8d410fbe0b348008d67197a355c28f84fb15662e5c05789d684370ed41d586050f3a00f4a2a85790b1600fc24e803b05a60ad401483a3055e086c636847913a60484003421b8d6a0954a2d821a8cdf322c19b84e906222e1210dc6030cb2078c558866f10da21c4439887524ae1e0c3488415043618843128153266e) (ReplayFast.packedGroup 6 0x16042bc86830ba20acc2a38922805b27544eb81d314e62e440ac802c93ff27fc66f496192c233ea016c08f056600fc0164b91825600a25bec44105652b4601c80908bb7176c6bb49d793ae003401c802880a307940f3805093ff36641238d0293af02444eac58b0b024a4a4d7cd2319fe09346c049a7886a0aca4b0ccd3048e356a4abc61b1b79254e22882b291e70ed41d181e303ce03740708043055521ce21c84248f3b10e4159404d8b16160443984af11e60134643879d008a10040f281e700d6009c2f49382926f07940f3821100ee009a3cec79d0af2162c24a804d190e24dc479c8f318b524de1da83a303c6079c01c82ab01c523ce3ce8ce704ae34ba45fc2ab102921ce697879d19ce013464383b507460aac40a812b126d20562c581e30af2079c07080db008a12523cec04d190e162c0f2857903ce010c3ce8d0b102a497c24a92d51a5e22fc0958872917f013464381e70086162c0f28815041e517c0134815902a162c2c084af1a5e019462d879d0496342a439c24b18b520560358c5b10e61e762c58581187201346438043041e162c0f2858103ce009c20184af009a321c0f380430b16079410780270806160477184ac809b02a40268c97117e1e7440a8c5a917f342c03780288f3b013464b80a90f39103e0f281e7081d01362c580a9117e316c2c080e7095e01ac02648bf81ce162c054858110e64a3401448739a1620561258d2e8f3b01940264795887e0aca3c9c45705651df6123800689fb168c1e3875089cf34ac2228d1e89a301dc3be44cd899a33d41328d06899b092c1298d2a87ef00a400683f7186a01bc26883a3076a139c15784cd1885139e268802907ee30d4038815889a300a41fb8c3500de30fc621824d18ad1336777945687ef00a42668c4d188601dc61f82b70756039c1da82d107ed133621080e714e50fde073821b025a26e210dc029043631d408b810518860194648421b824604740888c3300ca31a2075c44d056502ae159802d815600b421b844d1ae502ae6a78d5b0882355a016c02d1aed01462f385e9004d00b621a8d988053013401480ab005a226c6c0402d80a200b4055821b01d6098c6a2841107ee36443918d8c81d702ac20e821a8157014401682110d06133407580ab06bb10f42248d4e815703ac266802d005218ec11d82b504360d74090868b00a20844341822d09a2353c055862300ba2df2268c1e703ca00b410884d1004e086c0148ee306ba04842c5857900a21a0c24b847502622312268c21b099a1b0c026802d00a20844341802911360d74090896109cd03ae10d84cd009a00b402882110d0600a444d8ee306ba07940f38403004e00f401d84e701d6203c91e8259191e134464d44e7807a13f2266c04d005a162c2bc805104221a0c24b802911363b8c10d835d076a07941d181e71ab611d45398403004e00f401d82a919c632a41428d8886bb00a402684e7043600b40148ee300a208442c581e50b02079c1ae803d28a6009a1aec25918d900a61ae8051005a084410d81e503ce00a46c089d70806009c01e841d84b2001a014c051005a08442c581e50b02079c014803d099900a610d8051005a0d74014858b0af208443418497076a0e8c1d582a913ae1df416b879d09fa03e420e44fd9ab6096466944cd804e014e20184ac80530a0402980290f29014e01e89408053084434184cd00521124641828519c500a61088683099a07940f380530f26100c01380290f3a0484142847519c6410427e479da8b231b21aec02d009a182c1ae479598fe0a1400344cd899a31e2001c47500051e4e2c585810af2161c63e828513fd00b6026821b005a32643c1c7830c051a0e0f281e7080200fc01345db8866356a266c28519a500b601681e703ca497c2c58579092e014410d804d099a31c40f381e5041e00f401384030b161604256824d09cf226c64144cd83ce0794107803d004e1e7492f8617102a33ec12686531ab5103e107803d004d00b667f8c7f00a2086c0f281e303ce093412082491b02001c6a2820f24be00f401683f7004e354c6538d8d09d207ac47940538842275a001c433006613342ed883700061e6c05c40518436139c028805302b20132055cd630156324a0acc58b0b02052e44d84ac81573b8c67d40538b1607940f1857903ce320c62b8d811aee00ac439843f07f6015c0298159050a338c107925f092e356c568895312ae02ac01380471952052c3c98085049609840cd819f1a0e317c6a4414ba46a1dec0a5840e82b3320c62b8d811aee21cc0298057087e00ac2c581e503c615e40f3825719c6083c92f84971ab62b445c88957004e011c10e8ca917a205340a98085256e103a029c1e503ce11d46288d5a80a3139c10d81e503ce322462b8c510436139c6448d8100a236a435d8c5710e6320c0f381e508062e6c10880270052356c225847504ae338c0238ca902b2014c65f41598d2631aa029c053033e1e52028c21b09ce322462b88731b02320c0f381e508062e6c10880270b16078c2bc8051092e356c23a825719c6011c6548ee3025e07ac4d74051809a196c2738c891906079c0f2840317360844013821b076a0e8c30a925f0552338c105828500a21a0c3688dae80a301246548c5710e6320c01481e308da12a40978c9513aa269c45f8051013218140a581588f2b))))) (q (q (q (ReplayFast.packedGroup 6 0x189a8fcc6450d99315e2ad875a93ab0f144ea92fb18ad47de1eb83db17f932fe1178cbea3d7097482b51df87b62dca6fece151bfa097470f513f8eda334a895c563102613ba6c8c62f1b2143ee4188841090215a427750b989860b941ed868f23ed408e979800d25ad3f5e7eb8ff3273638ba7ebd02304a6097c7eb508fa742417a820c6a9266e0b42190c3af06420aaa817c7090e7534661eb8d18a05b38d482f82451ff537461e7831b1ba1408e6ff82471c251d9e2df87670eca1a846364f3785c20bb45e14f0584c2099412590649dfb092470b4ef78e0e2fd2774c6ab06a218fc64c4ed9886e394a743ce231c6a093473e4e0785ea0d826eac4c30901374614e83b89b9f0f3c0b480d503e536f644e91e510d1046e6e88e8702363c026d9c70b217104266e88dc5021238aa6d4c463096d369603381909b334a3c3278d918c621da26c6d28525e60aba6c4c22f06ee413a6c2c5bb095936061d782a89aef00e40464d738df60cda687c5bb1a1d1fe60328f368f7f1efc3fc4d078d16341a6b7c4c90c8a1b2a6b3c3db1f0508761e7821d02d20cba6b1c637264a1c6a6afc3e107e11dee10f877a997f0ddc65f4d5b80d233226abc2d705a218ec6a9c069266d353e87390e30d62439243dc609006e21ea6a5c08118cd352671a8c7f20bd30fe33c8c3e9a8b14bc9014d2fa74234ba42bc07310ad350606c8d3d8b52230269cd26b0a3934d6a10817f046e01cc2904d2f82fe50341924cff85ee04ec1974bfb99fe2fea693c3af066d347e38b87689a37159c3ac4d198e124ff215ec2bd0ead344e33d82ac9a1f326c28e42c1871e0b02685c6450e7d341e38287688cc711a435086629a071c141a84cd38d36334a67fc22f178933ee032806d03ad33e625e840b08fd33d610a8c9e94e70e9c5394ceb88f24422673c64b04d5338e3a482790771337ea1884b299a716fc3b342bd87320af41a247af81fa1eba668c1e505ee47e2662c6f30a8a4eba14cc169053132fe77f940d209d32f610b832e99734bcc00692f099671bec19842b1879e19e410f82b0995b01cc11d4cab8df60cca654c16102d2009a653c3af07420cc2652c15f004d328e1988333008e089a5ccc66917312b8e2cf85a315c5327e17b8026993b1bcc9f64c6d8e2a31b264dc583095932661698c9505ad20562bc858b102a126a649c1f7192607e213ed20f04fa0ee264bc0431ddd325603793369927010406f4c9187a2323e0fc81f700824bc2645c2f9077132262f285e10e3d316e62d833680a710140294c79879e31e23bed08f0efa468a643c22f20bd320e718905918ff01a411b42c387320b0a63ed0f523be417a63cc2ab18eb0c6c1dc4c71864e0ab2636c7110bf9315e3368c5688cb09e42324c6b87a603641574c698cce130c9008c5f8cce4e0262dc3af0561315e058829498a31a5434c85fc989b0f440fb4c438b7612ca61fc3cf043e09d41554c3b87b647aa43dc4c910f530e61ec939c986b1f2c9c641b9889e06e2619c59127d52f462d893388d13003c344481b87b64ef23c1c46310350d762d7878282b30d740ac4b9b87ca50125c8c37b257129ce1e89378882700d420949ff8a8e4b72434c3d910d11e862db87a093af16944604627806e189a0c9c0750325214e0e1885293ab0f149f349a987a643ea4cac0751db11ca689f87230e561ca4895485583c62152115c617045524de2018936921f01dc8164887a7860a3a439c17d20560aa2434c5b323f5208631e85170861206e98284968f97033c9ef47a18b4a173a3cbc7710ba91e0e29492028ef70f3c93c8330891b123425947638b5207e2377cdb909311236979807109590e4e1f3869d0ec508ae02182a504550d2e243848d0b190d261a583930691188e02081ef26b63d22302c049083517762ee860504ca094c77b46059e0a092c77e45dd9b9e37441268dd480af07940f38056893b184c9a5426980ea09a4289849c89cf01945c844cd88920aca1aec35d1ade10dc6a944258a4a17542ab43f7803a4b320dcc1b90f9503b636a902e810b02144ca814f135102160a98151131d015e1078043004d0156026802d8f0600b42668055015600a403b802b8f0600b402a80ab00521334037802a80ab0154695825f19950156132890e805700b42c58581005612da016c783005a0fdc6218c57015621a2015c65b0f060ec42c384cd0c762754437805504ca095c6bb8c95197e338c1fd8057021a185c055802919060074006802b01324b041148227064e0ca41408ca90dde04e442682b501da1e84984879b0ef6206c30285dd10e611b40be8d5a80ab1e0c4ea84e71972347c695805504be188c66584250c2e02ac4108029043631d43cb800d00560214443819f193d27564ea826704ca34624eacc6b1a5502ae02180aa92c3182c9a64775a8ae33d4a318cca8d0701243ba45db8d06176c62b49238c960aca341c6831a0e0914671468384a6097c66245db987e091c61d440f8c2a105a0acc5db1b01052e0c581d88157185c1528226805b0eac01683a307d900b62c0858713ae074c0e389d5005a084420886830a3e052c81680aa8297074c2c081c70b0e104428f858b23fa052a016c9d7038e074c2c08587005a05643058c8b23f905664ea802d0806103c4eb81d313fe05644b0840f13fe0acc223844d1b0105664ea89d703a6) (ReplayFast.packedGroup 6 0x534e17b94d28a2f145c25854d382be051aa68c61106d127462a389d0a99f0f440f18c9fa41e327c1dc509783ba07542898550a0830aec15b90968dcf514482086e70c26183436c50e7857e439aa66c5ed0bc21beaa65c42d13fd32ce1078215196553262a5853d1479515e1f39456a98f14f45b154c58c961cfa65fc9b9197e26f23b1c0d10ec532ce2fd85e91965530e159844f2179530615994bfa1aa38b422590bea97b26dc2608afe9d4f3a9c1468ff0a977151c15954b9886212b25bdc53d138529265bd8549149152de9f289caa6d30f5c9b44c178b2a164c2c88c16a96b15045ae54af8a7a2d42a52c0cf02694f360fd80270ae6051a6b9c2271ae512de2c184b68dc70ccc3718caaa71314f4540531d8f0e4a3e2a5873c99574c7465551398cda0f1489c51f9878a33128f1c019001a05ca63ec4bb23f116b659585ad07c240cc8f14bfd81664c12282c50510112f1e1578047271116b659594af251e2dbc2d68bfd294a4f349ba8bc705c6191c63e53cd845a08bc5e3906d87be4f322d6cb6f295e16b49ba8b3b16320b8c347906c8b5b16b45b754afa95e2caa97ec68f07864bf2a59ce7f058a47cc24c54b1870a0fd2a57cb6f295e0f2c2d6cb0504320ba42d654af87ba0fca2d6cffb0b5a39fc16291f309322e62a52d4a517594a3e16589c69e1f4a3c3178f0ea95b206c90b8c5ea95747cc7ff81f2a71f0ee41a682d085970b2c1f09241271d4ef69de8b3aa9531914159548b8c361bf2a44d48929162f9aa44c6f52911523e414802e87ef523c1fb85fca4f3517c93c53bda77a2902a4dc6bd21c1525e94a8dc9023a38aa9c7d38f05960f84819545f803e006407f43f787ee008c07f53eb8dd60c029c7c17505960f84a078b2b23c72dc4a548b0485970b2c5b9513d877e16748f142c3845e0ddc1619368a20308dc63f807303a9423e0ef8aa8a0db4404117908e9e6f525c9c747b58b52058ca4d42cb96e241b43da937516de3cdc165913d23c22c645aa868f05ca130c2cf866721724d1c3648105071e47ba89ec36d02ea2c6459d83871656517c5544f37870a0e0458c81751e6e1a3c8f08b55268e0f04595506d8f6a2dbc1e583f107ba4dd458c8b3b06ee08bc89e93a120d91ed65b793eb07ea0e1c5b887b5160952a65c88b6ea94f4bec14953eb96de2c145b883c507ea529c59d8a4106da4faaa53c3810f6b2e44595430783be1ed418381eca94b2e4461854a38782191c63454a184a6417aa2fd45f292e2272a3ac14d28e9527e10c8ba8a93b1f8c1484c6b8cd231aaa4dc0d703e952669918ba080f310b403c549787820af68f282bd0ace47c2a4ac4d90b19524e26d814707661632a48c585028d50ee0a8943aa443167c4044c6b8dea1d3260ec67b18d51d4e1e087529837488432d946c97332e6460e8bab0cd630ba5cccc1b0cce2e6260dcc1b1751523e010801b01fd5236385852d0e75522e37b8c24a9131bcc5f05487873e0abaa42c6ed09b60c02a41c2f306251f3e2b887cea9030f8c90e4f259e4a43840868e6ca8ff1d1c17f83b8a8fb007c00880dca8f7007c06e54798df2166c0a89386a8ef1dcc9ba42bd85e60af2a3ac15115d551ce1e08c5ea433486499147b982a61ee2a38c03901b951be33390b8a8db178435652e582f64b928fbc2fb06c940ce1e583f2857b1d0c38482bc9e9347947c14d1f8e2e0d425d7c3e51a3d0c560a986f706290e6e31985fc86170e7c1b2430786160c1c1cd828e8f7701048198f488f6b0ef43da42cba3ee2ebc1ec8bc682130b2c08447b58f6a1eec21187e3060b0e64182828ea5cb0f6438692e510d1518630b9460a8d709d490694698556519e02194658c2208a2a31c25f2165518601e8228a8bf4824595545b913a482289ec68f2279516690492171f05506e3c4920a868f054ca0d41a385e622bc45887ef0ff61e1c18a834703461ceaa2bc2751dd21aac90e5455a8424e843b44d998c1a366205ac04b01690fbe1ef83ee8f731ee418a400b855e0aac021800aa8a715f424b5451808601041974ef798563bdc5fe4c2b8e121c2c61554318e124932a05c00d02d9501600b800d01bd4ff63238c38933b0f444ce4c07a6f600f4197499d82ca26749ef4a7594ea15342a28c0694eb2a0c2a08a74a7db0f149e1c647278649729f5d33916bd11fe23f91ad27c94f9e34f936aa7871514379916e983719b460d45058aba141269cc5bb1a714ef60bd8b66a75f502c16a471f8be617ac38f48978cd24c123fec7fd112d4e7631f871ea737084c10882d2a71b0f14175866910fa4bec3a653818b7a1da29bdc32f263a089a9bcd2fb052d1a8e35186a90bf94dc62f5868099171d1c64550418082010c19a4661a0820b5a08dc57508d6324a084c0a30cc1040e084811b0206043c75253658a8a308214cc5a907a20a629adc6e30cae1bea9a8d1c10a054d3626d858ca62b16cc38688690a5e13540bd9314933b4c744ce832ea697479c92e53398e12331298ec32f0c360cca984c82d102611f42b4c56909d54c161e2829525f61d4a96ec37919894b362cf86670ea54b06198861719454ae61e2925ca56f02c43368292a537166c3a5528d807605b262bcc570ea149e60368190857b0f5c8f287f7057a108a89fc3e1227d49ae138828ea4bf0114797523d87c21db4a075203a5e6003479751fb88e6)) (q (ReplayFast.packedGroup 6 0x16ec24a89ff27350c761e487cf09661a542c5831d08d11a561c38c4d29fd11a623584690b120fa41c083b9275e09fa30fcca321c638b413390b08957316c20c43f79c2a391c9e68e6e83e317842184109874e0e7419840a38212028c34a86990d3e1b4c368876d197207c41c394fe83e332e46a081e3079e12ac25484a50b820e1c1f483810dca3b9415582ad076e4c8493f81f10b1a3bb42ac861f07ee136493c544d800e4db612082571c354c862e0832b26b631342b985590a3649e64ff94da9dd71b4c65ccee31c25324610794d68213042405186d3102b402c7728e128213028c08484a90d3e1b443b683c9070e0fa41c0927919222054645889f29fe17042d481f7063a1564a2683b913fe35fc62a87951ae9324665c94ff03c632440f9857726d938267eb83231a5a31141298cf6997f15fc2c484ac93eb0f2496849df8b76014a4e8cf7303d63b1a414ca05197d152622891508237046c2a389d105b6277a051c0a3079e152441480fd1dd619ec231800f1b1a540c03885d89073101c2fc85ef0e36146a372c3cf06360c9c62681f30aee20e22a4c82900da01c42a485271a1e27fc1c381da8a9320a403885d9001a1064037806d01fa028c1e7876d0b824e6c1f683a9075627d436a85492642408c37282a88a9317042ac854893eb0f3c9cd83ed074e402c2e086d90512408c4cb91f50ab2194c31882b30a4252fc70489f5097253e29cdc5c1070e156415994bf1c1253e45bdc4b9138120a6051900b079e1db42e08b7b01f63a6c1ef921d27360e1c3d58c950bb217bc31a86d90cca20a46e8cca903ed2dee051928520160f3c2e08d8d25e61b54a068dc500520aa45bd86e59c260e1c1f48dd10ab231543728d28a9f717a432954f9a97e421c1258e609c2b38548ae84392305535e10982aaa96f385472393cd886e395270ac44508a2451265fd0b11c5a096c7f846e787a232a467a93cc81d3136c07442998a8e2aea051c0a30b820f241c3932124261b9c1d383df14920a6470a46e7870e0f24073921320161b9c1ef8dc5197d4ceea068e139c2a384a14cc06f0531381e0c58e06a6430e1c8fa8165212e176264dcc9b0a494a5614382851d913d4ea5b89b68a9315247094299847617b414c4f2f82fa105c77686190669328e651826104c639ba651ce3d04ca44a214cc06f047650342f082f50df6328a051c0a305320f241f683a707be003ca2f94f89e0b0f24782429981460f44797829908c616a4a8181f90db202ac80594fb07d93cbe1e88f0587da0e9c52486d91c3a4b02373c6e71e5d387630993210d0d29264cb86532676328a4cbc60d0c220cc20dcc1b90a931b942a449598b62157a372c24b04ca42522a4ce1d049a39ba051c6e50b760e043b680a30a9212b423180e11b8a2dec94a454981461b941c0876d085625645bd82010a9125663d585c10ab23c1436c8665037238244cb41b99c5a438c129905482370b841738a4881471b942dd83c9014612b4231811a81471b942dd805307020fa403880a308561eac04e94d712b2171c5bd8ca9189a16a464992f10086001c0dc81230482386a0dccf531c5606e485e54d78f5617042ac94d70db202aca6d54d78f563c16329861129ad324e78284188dcb1b94a7f482982ea265a372c9ff07d20f242e0855903c61b942ec81f9189a0274193831d02d2324c23184ad0afe0ee441494db2a071b5499884948dcb078c20184a3094e01c4450843101461b642f885e10cde027424980ab19520a6467a86e4aa030f741ef817e98b7012c62d54ff8b8205d44c881ff134953f6298853d16b952f64c8837f1322272c4de89c3297a3272190c3cf064125ae2c9859112d553ee1ef940d1bf9265ea7d94fd03fe266c4cb8bd1134153f60ff89a2a9f726d44d989b117a226aaa5ed24b2789525e4c8853f13854a564e685b1138252f44db855f13953c161e88169008a07ca6e2d497252a047c0948dc49c2b3c14a7d824d04c63852a7dcf051c3e092471f54f982da4deaa6bca0529ad21d62f28874a1370f4467a83330662083c6544e098252048c7304a05940a38741208e08940b095c1258fe093eb282c4fa8a0513c21c34117909aa9ef16a424a40a387a2078c038840303e607e418e85770772483c0518ca8a97b52f44e189bd139a27044e594f58cda2f42a79c0af153153c6a2880e28bef033401342f78bd217dc34340e985ee03a2337c5e10cdd53be2ca85931411003e007800d01fd1526a7785490a76289aa77c54b144553b6325916ea9d707740ed815f033135ce2ca85970b222bba372c3370dca35caa74c39d0ed133ae675912092b3151c29e8958994b010465254e7a2ee464c2228e60a9cb2a8425c8aa2a4ff0f3c93f547f8bf6010c0718027079e0a6ca3f54e3807632940484b93839a071c5c954e180d600f404754df816202b455154dd98da1da29c4c531271131d601e8db686470c8c63a430f8e8a0bd41874dfda9ba5384a6f824704be37f2a70d4dd04ce09446fe54df9c02094c7ec54dda9ba537c121825b1bf9537e83282451c7d53768028fe3049e382aa6dd4db29ba091c12f8e1ca9bb38241298fe0a9b740d473782452129536630c86fa98b70f3c022804918b5384ea6c904f20ae099c70954d9a9b238bc1288e24a9b3094c12790b2a9af415471682451fe1535621885ed09bd) (q (ReplayFast.packedGroup 6 0x64a0549598b4e07ea4a0c5a30b9248c422f48e785e64b9246bc64706ee1cfa455c38708e3484c1fa83e10ee50e4629e86f30b3e1d0426a85af27ea216442d881323ce13ac3a7874b072211c42b7488787961fca427c84f112920163a18271100a206a40ad3230df24cba344c06f24d111a623483248bd708e411b85e11f1d16060f186888aaf165457144a7876a015433283a3055d0bde1de8886853f16eca1e41098b6622aa03ac0752811028e086810901464fbc099829f0da612a42e08c930ab20acc2a383f6853f04d4a5280bf019204cc07b82f70db2325c14f84938bd217c4329429f892615c42ec80530c664c2c14f449387a231346e884930637179c32942f781560bdc70e84a7053f0f446548cf5066d0436086810901460f241c083e9026a04cc07c80f701e650342f580d30196155c18d85c70b02236c4d7829f102a1b923bdc2590eeb0904844429f8db20a7c3ba89fe8637043408480a30eda1b4c36a8c910a4e343c4ff831b0bca179c2f0860d0b761c6c9dd927f09b63bca2abc5eb021a0e04051813301f2503409a83e9079204243b685c10b023c0c2ab431b8c220c6c3298633197d155e06580d301e603dc2ab84a90ef5205610f947f18a11dee159877b0ab2536a3bdc17d0ab20fda2abc6d90cca0a9414f805529b6155c3bacc8b0b76014c64f92a1085632fa2c0c8e703fe235a18dc31b05360ee42c0805300ad17aea5d80a3021a0e0409980f9281a04d43bd8c970eea1b5436980f301ee0fa41e481090eda17042f586530bca179c2f1860f0e3609fc40a80cd27c615dc64f481585663bf440a81ff1e0a291a40aca99155a2abc55194e512b117ae3ba85ef0bd618cc40a827f056632fc2ab8c9f140a0114a5f48158b76014c2f5863313be09fc65f9303193d1dee0868381014604cc07c940d01e603dc09a83e90792042440a86d914061dec18d8e7f008625041dc80e30aee4f8a3bdc5db0ef520563328a0100aa1dee704877b14620b6c519477b83fe2a6416d8a9a821b028c08686d310290436051810d294a1dea46dc8eb03fe236a3bdcd410eda028c0848ca5021a1b543bd80f71c5a402c1e78c911a1e3c0e3218efd1e06425c0ff8aaf155a1bcc8555097948e29143799096a15716c484b83750e7e492c8f85097943629143848377169d410655781ff148d3c165198a3b0e1208bc25c90909a1f149c32989ff0bde18cc31885bb1a1e4eec0a1851a9a83028c65280f920164cea3bdc60d0ef504366a0810c902b20540994eef87b6241241cc5131945129e2f385f50d0d124e2f785f11951043605183c9194a03dc0798eef0cca015408684030946129c09a83ed074e51449bd92c10c2620e4249928a90730bdc65494f0821b3bbc36a80a3021a042409a902b1e0a118c25685bb13fe20e2794ce47089239ba781caa503fe28f277eca3703fe2a7a77dc54b14613bbe36c83c907da0e9c5244eeb9dd63bec79482b91e053bae82090e720a93b961e2874e821b0434084c387021138b609a80a284c3098c13082551c15370e1ce8364821304246a0ceeb194932ce3698e12994b04cc0514c9b802e003407140e982be03a2621ce2b048a414a4efc5bb0c6618c464d46e5a89a3f5a084c0a307920e1c09a900b0266027407b810903ba53ac65989df194904261e480a3026a0e1c09980f7013a17040848463196615442dd8053095a329484b41098792028c09a838707da0e9ca28810902ca1f2c9bd41098792028c09a838707da0e9ca28813301ee02740718cb30dca0a9433c8109065e1bec2fc8ca48dcb1b9436c89970ca528e651c9061049638da51cc2611df9093e7139051049e42aa372ccb30bda17bc6528caa8c3f16c42d78b6c8147028c30f431d939a26f438494bc823716c44e640a3870e028c34f86d320164e8470940a38c3e0e1c08d80a313ea0c942688e128237046c05185c10dca18cc3c08a390c3e07540b3815f0aa253ec18e4a39870e187e08d810d8b821562083c103021a041c08a8dc8863b100c621842d24cd046e18e89f52016046c30f81db1472384a30fc31d023627d48058e130c3e34d44ff411b82360f3c18e83ed074e028c3728997040d32e62bf858909650c761c394ff01460c7408d8dcf23c210641c386e5299220e61fb82b28dcb1b4c192431d82360e1c37286d306391b960f1838107d21eac37294c929b50c7608d8dcf23c2028c20c8403079e1b54319831d0f9e32440628dd100ee532c9cd435f8b76147218ec2ad043e194a090c1270242370a08dc35f023607740af816703b6028c3b68cb9063a1a7c1e487f31966350471685bb031220e493384ae9c5b076ca7580731c2535060bf8e12863b0d7c08d81dd02be059c0ed80a3063932e61af811b03ba057c0b381db01461b4c18ec325080601d41e487f319660c74a7544b78af612da651c0750861316e00b800d01b520a632085fc8d2b2dac2948b6288d7011420d435fa9920d7c369846a8afb50140fc435fa9920d7a235c11b0c3d0d7e08d835f0c3d11a6621843086bf028c3e7832502360f241f6950129fe31340fc80411dde20a218ec02708d6310a0dcc35f0a35046e08d869f0da60e1c1c093a1299206e208dc0a3064a028c18e86d50f9e0e1c1c093af0f5653fc626832729b6046c7eb431d81461b643e7838707021eac9b1831d0afa) (ReplayFast.packedGroup 6 0x1a040128047125609fc8d7402581b21dbc493802502b2236a13fc9010cd224ba0acc0d90ede1d7c3ae90cf0bde179c20184070c9a154429281c928fe0aca012c0d9265e011c86785590aa203641e681e307c21d142fa802302b209fc01283b882b303642de90cf0806101c91292d10eba5022012c0250bf21fcc9098300808f03641f081590e8a17d42f385bf287a19fc95383d3019e07cc15680472969056606c8159219e17bc2f383cb07c2193415992c107da074ca3f415981b2433c3a285ef0bce100c200864d05660564a6d487b85c6482a21cc3cb24d9036649584390bde17d43568403080a22f406c85b70b4a42bc2578665059e01549038885025210bc20184011a42333c68e887b19ed22162178d0128ba349206cc8bd08721a2c4938935099604042d8949f080210142d48497015253dc33280d9118a240444182eb0fc222141ca838b05292316202840129ee0364332890105d61b2245ec4390bde17d435690cf118a22f4201840501f212bc2db94bd26ed23162018405080222f407c91dd095e125c2db80d1258110e62f785f50d5a433c2018405288a16dc25780f91db238c400e8015056610e44b888cd097a535ca5f808d21563e9221cc5f50bce19fca6e88c5087212ec322919ea9bb007400a808f29ad536e7d294bea9af51fc25e84c912e1532e21782aaa88b0acc49394451db21dcca5fc4030802456c8c08437234d511626284b912e1510ea229442a97b074c09940d9880a10042d480d9092d527ea4f88eaa96b0f341f6549f840222f2953c5bf080600742028023254e12b2a3fc403080251fca23843729171114722547f880610048a1845122f151b620284010d9e53daa28c83110bd499e10c809a9ae315449334d699ae235a2a26c8090a964cf2a1ec1e30b52481a781c403080a16fc7815431819e04c2902c59d0dee4812a14cc710511502e385906a9d1f0e04747533b87924ceaa04c1cb0a494f362d49428a75b0ddc117906aa7373fdc7f2824b1c1d4dee1c383f4a6b312ec8aa533b85ea0e0419952d5a4ee1722718c01d002a4b540144dcd9b9a045c0918eaa9b9b38c408e8dcca65f078c2d38a38a197096412090949de73bcc86553218b6a1472867d26705653a8e8678fed051a3a8a97ac25921754ac61ef92b0a5cb100c18d92e5086a11342239178a4cf499c97a831b25c94bd69338447089a10d42f785e70806194c8bc52e588061004972914708a6450a972c4410876454a965c69b0e354b0646d8926a4cf17bc2f3840324ce4b043299182a583100c9338401255b45142249176a4cf17bc2f3865324cd4a2e1e587c4a4cf10049335279850a3b4a933d26722a210dc8c95267887a10cc8ae431b8bde0c6a70ace15088611642279146a49710d42208e488f9300dc3e450e7889a395a858d43123e142be2d2944880a716dc02950978b6e163276cc5ef0bce1932228c4511db1381e1c18e06a01f168c9d684fc9f4b17342e592069f1f0f241f94f038d3612b251cc7450b72481a127ca39049d3bf627484149de743ac2808fa486a70d4c807465f8cb6197c16b4e9d80d21ec2716c3cd244935e61e286690b2a1d426bac535296935c612c8d6904ba42ba6b4d11f04aa435a6b2c2552251356632d946d0cfd24de323864b1819139617193588097012c217893709c92ef615c8bbc9aa317043b94d478b1215fc9564c4f80d60c7c048931303a60d92468c58925e91f4602e87d091931d1c3a2863f06ae1c6a023c0471191186e11d83628873234433388c4885f0acc30d8d4702fa10bc627843f08723552627cc530866312a217c61b1a8e05f42178c4f1aa2112c6b84d479b7216242bb8497015612526a1c7450ee51f560ba94ff138d186e30d80650afe10bc2c484ae8c3700f404883a50766186c6a187d50169186e01e8091085e42ac30d4d43807a023c21783b7074a186c73f817d265219546a18d471ae211046c14d4788a610ec6bc4d439aea366c21e8d7e8c37186c6a18d75086635fa6a1c447086a35c230dcd511aaa10ec6ac442f885e350c30d8d47007a01ac0488d651de6074c18f8e2c9acb350c74e861a8fab4c5c3ea4d47a12e3a746ae4d439a86425c2178db91ab9350e21784591b721d1c3a28d591a863c0c6b44d438e561c8c6a18efd1ac9186e2178db9189510be20187490e8e083c30d85fd085e186c7c78449089a1144629820f08060edc1d98585007a53841138d7f26264c6c0a3802727764c1a3ead31b03a60cca30dcf8f08921144204861b18a63bcc6c7803d00d602440e987311a8d177e10686e10682177c3ea82309f1f425c7c78c5900d600f40488d83088e366c855c1d31c11425e107861107353e3e2258d8290531d243a3840310513d663a387450c7e1c62782c7470e8a3c0e31e85110e313bf63a3832929150e6e3a4874708060e6a779cef31ab211246bf4ef3889a114c6aa4e9d8c3a148a716cd690e56350a704c3a5075a0fb26a0c2871d39281e6a08a170cda281a6a0c66b0cd22822687c3cd03e532961f194dc8f9318243e447a980ce00ec3d448718c5a4b2a019c479006621c44354c9f86223d6260ac2cb14251a36405868d0eed2f96a4f8be497472e8c3368c14992f08045554c03898e13046014c4da3c6504a571ca7b14a202cc5154a01a4ae10523e4c7c90829277e034823a935f)))) (q (q (ReplayFast.packedGroup 6 0x333c6998d311a3a34dc69d820b006e196423983f90c4a1b84401925723f63bf42258ca11d3a3112030c0090caa1b4c65c40338012018492c86330b1215dc106936312c24c2c24a80331a5234946988d1d1a6e11cc22384e1180100ce1db83ad05a618cc32985ff085e0e9415585770b124d8c24a806300d611a498781ad0066001c1208d00806710bc0198ced04823442019c42f00660ae4120840119d233542398bb68067343467e8c73088e00ca0d6c42f19c209046824063876e0eb416981ad0672018c2098d7f08963152209c44f088e314a031c063085e331c20082b917650ce6217892b19d9083678287810c6610bc1db83a526c625849858653055617fc106833919da331c6748cf1196e335467782b90c52196402f83f90bbd0ce62bb8589092a0ecc1d6836b0e8a09046808d151a1a33f41438473173e1c245c6420d8aee162424a83b3075a0dac2178cf71a4a34c46678d331a76347465d8d37041a18a432c8473006e0fe41a086e117de200c3798a00835b33f41258c4a80c7090412b8c4080c3002432a86d3197d00262178cf30e4a35f45f18db11d0a32d40048d6d0c1201846d184350826202c94c81ad1a2e018c438932b09ea352c6e041ad9a9a1c946be8be31b6201846d18e85196a10bc67980091ada182421a841310164a640d68c6709c60b3421387df198624d460241ad885e33cc12281ad1a2e23246e04061801201847478c6680c32f8c6d88d4d0e4a10bc67981d31a7e090468b84270aa900265f18db10e4a35342178cf30afe15dc2c2860f06d200249a186351a2e0914633886703a61092004c0150e4a35f45f18db11a9a183c1b48dc10c563a1465a842f19e61d243a3857f0b0a368c28d84f71b2e01844ae881d0bfa0ce431a8d17048a018c633803f1f1a330c1a080089b2f368c3928d7d0876365a6a5c7470e8a18c438c44278afe16146a5406190e2109c68b8061059a330a6a5c2cd11921492222c44505652f8e3928d7d1b2e2f3621e82b28e4b10bc67987251b62096469f47259d0a32d475d8dc11a9a10bc6798589074a15fc1d68745076618cc9858dbf066e0c449a18d6d09d22f8c5e987251b461e0432a8709179a0dac03b926927ae40046a589ea9d770acc76a8db11e0a368c9b18eba9dab35342178cf31daa319c3ef82471a2d3b56217825f19e535366a6842f1daa33ca76cc5e10e313a162178cf31d0a353476ac2551a7d3aee6b684471b2d3a1600a842f19e61d243a38e8518ce097c1228db11a2e084431a85fd0c1e3a3e6b680471b2d3a162c4857f25261ec2718c057055535c61f0938098c30f1c05990f28bef005406185f698870054064924480af005402b8028987700449804479987611e476284731d7511e623b847922a130ee8ca8ed308ea457a51cca9903fe28c24b8c841105d25ae379859b021124d62808dc0925f131496a881a8ec316e43b0492b9a66095c6304927878e07b248ec67f0559236e1ee88da92330e048cd490b8b62206a482c3df2439240606782a891d74b549e248db8702013a45ece85117a095412c824120c922f645e824323d523369e2927727e920161ed8804918b2024298933c880b03e416a440385d23f5a185c3dd06161fca029c3cd0fe500560298405002a100c25685bb1ae20aca2fac28d050a43622f3c66b187510062178ce119aa1384677431b99d209646d34053802a014a113c3b7299503fe21e84571c85011e22582b2804b001c9b68c428047485c9f2401d8b3613540a88814802b011c49380150b4a009485786d125fd00560128047124e1dc400e84010046089c9ba88c501fe005409585e70636510c15945ef84ae090412c8e1e8bcf00740118025008e249c3b893750bde231407f812b0bce0acc329947e802b00740118025008e249c3b89375118a03fc1fa90cf002a1e6409a42278bea179c3438025008e249c3b88226918b100c20292bc917b413c12390b28f6f11d476a45f9a9fa1722023c04712d6009434f87b70bf216c434588c5116a211445e48c59dde1d6a45ec5c925ca0aca442c3851d351ede3db880f89720aca3f4c7070e6d1ede02389188ebf0e9c909464d843241322fcc0251e0624d2208c5710a49101e1e48e8e85df3fec13fd045049a3f9a0acc3cb24e240ca086c40b22e5036611482aa808f011c012840508020364a3685a929ee125c36890e1234e0964055800681b30094781804711d6056400e80150802512424c827f0da60434a3f808f012224d42d880d8821b009413f86d3008e23ac0ac840109320804023846d0bce0054086840105de454c12c90bc85df00943578627101e1fa4203919f21ae0a1c12b824105de398c76f9088880f35a42f3801d0bf20964123905308221bec954427f808e00940ac822786361b7a086c007021a089a0acc0250bce005433d86d10d9e43848d38259044e001a086c0d3293d011e2028401008e1254a7b849911d6527c2e288db01b30094781893501521a2c20180d923ba2474482812b07b61d6c45787b7227a242c086937a81b34f44497891d1216486489e4047804a19ec3328f03126a24bc02388af23ce16543a883c51201011e2d880250d161d6c1ed869f1209009601280d9008e056485782b3125612ec48c41598bea179c332867f0b4a015451c4047924e009449584c50565009602385f50bce) (q (ReplayFast.packedGroup 6 0xf149f2866d258921de2ca933d264506e63d581b881331b7432d86de80b3016404c887697c70beca0b4bdb80761ea4013813f0a3d11fe336847e97b3165437a929f10112ede1c2871c976700f425a4b93955a4c8c5524b8d83ca15fc2534b8b816a12625c4c14903d92e0e6b48006929f4d2c42d45f58bea3a923ddc3db129d07be0f787ba854710bc1514ab78b423182503c1532409280601a8efc93b3110c925445188921142473c37111cd0fbe1e583ee820f0f9c083491987ba2462113c3a5044d20a6108882888cb19d423249d3885e33924bdc42f199d0c1e1e1830683470dcc0d1495187c64e3a161c3d70585253e16f92fc92970f9c77444ab881e12aa3b3c3d10ecd251e1de8c6a868f0f1c1a34305871a0c12191c42f064518a61f286288ecb16f43878764926316ec9f3490d84ea3072483c0d31a25240e1f383b892030f4c48048fd87c24b6a2fdd27d0e050bbe10882ef0bd2417c12390f48bd3090412c90a0805b00b4009458b9fbe16322bcce19048e395a24ac1c703a6147a00dcc9112c2006a18dc64523990afe25d82b28577090412c909e842b0bcca3c42138a721c2c39d41fb857e0aec82941198b621d6a009c01307c224c42fd801307c20f742f8871b02320f7c18d87090422417411789028233004c1ee890c80c308647fb40218cd24df2009c4930026006e108820f003634b4667824719ed006e108820f03f6018467240139296004c1e483eb11fa241c08c85e90bf61bf433285f10ca61b7c01086690036253a010c951003708644e94013920e19942f480130426006c10a8021077215e40f1858b0052038c9c1849492773ab40f58f56837b4e6c0de905b048a38ca483c5f10bd2194c02a920f0792252c1f5890712f6251c2f485fb0dfa1bd449d864b23a1206640c8fe093a70844107895d1fed25ee10c82ef8422083c17749078792241a4aed043049a3f924a5c211041e24d624988bc837f414c12390d6805b084c10a83cb192200b41dc41bd84ae090471041bb837606d40de81bf1bc106ee0dd8e3d0366379a0ddc1bb03623d6a495c92b126a06940d88f38926b24ac6f3819d1be924ae0da81bd03523772468c219209504862d293608233048408c895082431bd437b897a82331bcc4a541078d3a1da2081c103020e04846e981191d11232605880af156d21c650389d313b2199c4ed45fd85ae17f4168486d8f562412435d24b1c85037600b800d01b920762cc840b0905042637b8108902f4c8c91893f48adf11bc2b748158d56491a405c6f709dd1c3e389870f09c103ee13a80c501f64f82401c5b90ede0f843b245d38b4e174a151c29d05460ee23eec09d008200523e9c65b0c7213823e8c5a50ba91ebe0c181870bed005600a8f868eef00546524767802a3742392c01521351b9e00a8cf48dc3005437346a3802a533a34bc01529c51a2600a8ca88ce300543514659802a3142314c0150ecd189600a87ae84fb005413e45ff802a31b22fec0150fb9177e00a92a08b130054338457f802a4eea2bbc0151869138e00a92d289c300542fe4027802a009a234c43d256a1f4221ac7730595109e0e28e8a884b00e440b441d89aa104e2cd8814880333241b28236876f0edc2008b830cce2e22200c66d0cd22f621dbcbdb171619ac5f440098012382219ccb59078a2bfa106c6351aa506b651c8b0480df10bc12c820c806711641594009856600cc0048d2d001200cc0378d2508a634a2037cd2500de11247828d1d1a7606b43a394d8835b1c8c69b406f9a5a349421e8d20801300240d6803f276a01ba030c25900c101be0d685890afe4a4c00481ad007e01bc2c483ad0aee0ecc2c28f8d0f62023c0a38419093617dc095944f0637240c16d88fc835b00cc217831b04b206b218dcce5041b099461e41fb849a10bc12c8cc680df10bc1db83a5055240ac1134009806610bc0fd8ce5001201bc0d6c25718b101be1db83a5085e0aa467281ad00c309046844009806607ec6ae8d83085e339403080090b1215dc3a282b30896111c62c8d9b03a601bc1068cb90ff204ac6428497050a11d457f420d8da2306a037c3b7075a1f4c16b944f0da201bc04641fb885e07ec20e408d885e0edc2c483a50aee125c646406f841a0edc2bf83ad0766161401c806f011a23441688641121e1f7c3499337189e147a046c01500720ecc2c2812b013a2e4c046406f8e8a01bc60d420d80d6351a0fdc4cd085e096466a41ad802a00e41d9858504223a740348f4b1f1a051c9dd406f8e9215fc3a286ad1ab218e438180d300c701949794061806610bc0308cd504b23572030c03300c215dc2c4849500c610bc1db83a5055600cc6728d83050e11cc57f4063885e0acc224841c80c310bc18d4033802a00242178749076e1d1c1d28033042218d446485fd0caa258498585ff0c1e1b4c15580610d12018c159806f0aee162424a81fb1aaa3584106930f035a11dc63d420d885e335412b8c4a83f700542bb8589092a1d1c3a482110bfa17fc46481fb1b0e363c6c986e11b1610bc003820b07f21964312877710da21ac6408257261e314a0fdc44b088e07ec6cf869718b907ee037842f0b1215fc23981ad187a0a1c9eb812913a506b621783a50aee1ec498781fb035a0a1c1458c6e835b10bc1d983a5066e2ac45ca8b9d255e2e0a031c42f1a4a) (ReplayFast.packedGroup 6 0x3bd49ef8917015211f2324c649279a1654416877903e520b61e8881f903e2422324c91b0ba623640b2890888bb080c45d93ef0b2a0fe41fe845d0152033c324445da7de245c2d8891b101e1172412c3fb12491576474855d1259208e05493f88abb1574499479787c21db4920455d8f2e209448d855d0de621044518d79253a23fc33391e1122d207e2e9891a8f2f0fec4c383fb0f2e44fc4c2479787f61e5c2cd89768f2f0fec4bb83fb0aba1bcc42088a31dca1d2c4a1866723c225b223ec4c108f91de605480cf07f20ff4324c8ff1896245a2e9c59b18f511f62e4945108f91676383879689db01ac93e445d8b220fe41ff8d0f029213b440f85c8869308bc1a4445b82a232021fdc45d0ef20fec421898311ea116c9d2855488b70fec3bc882f08ba260c2e988f487f7246c22e884312be1504421877908ba260c22d891b0b3a0fe41ff8c4107f5116e48d845d029e054c471942712990fee421845d0ef2260c4af882d07f20fec411845b227e19244bf48439226246c2958779105a24cc496855d108644fc41388c3125120be3b789330ef31de422e89208ef3246c496859b0ef120b648d882d0b3624b2416c91b08ba20b43b7882f1306259c4c5898d0a56132425d855d0de6234c4ba884127de228c22f88fa905f1174490891b0ef314b43bc839718a520b648992ff123611742d3882d11ea32344c0482d8bae149c41685a7190a1de2416c5a5122e12ec4998825a27e24a23cbc37d0e751de63a183ff07f60ff42d987070ef111ee3798ab688bb246c22e882f0a4e2f6c496445d91d211ec22e93ef122d11ee41688ba88bb117441685b508f622e463585a7119511ee22e882f0a4e16d447485a71fde400c9c985d5015205243b8847b12b612ec4bc447b87f20ffc1fe859909da210c42088311146120c3cb866708f51e5e4c493e512891176416882f0a4e0fe41fd83fd0f2e209447888ed1172166447c8843104e20c422e847d00f6231e0548134904b20b4417852707f20ffc1fe85a71fde400c0548149104a231c2cc847d12e213b2412cfef015211b41e6895907f24e4c91f87710d0a455449488250cd62522461c3f907f6315a3cbc82f0a4e16d41fc83fb119e210c41388d50b4e230c4aa845b0c8a1e5c4b748c38b4e20b441785270b6a0fe41fd93ef1186116c32288cb8f2e232a46ac8cf1086209c41785270b6a0fe41fd88ef11da116c3e886450ee223da467c82f0a4e233c47c88f0919f20b4467896927de231a467c5a720060524416882f0a4e0fe41ff84ed0b3625cc9f788ce905b20bc2a78527127a258c46e882d12d2237c6368823102615744b9482d91ba258c417854f0a4e0fe41fe88d511c231b4411882d11ca23c47f780a908fa167c4be48e587f20ff405785a108f92356417852707f20ffc2cc88d5108613b40a491ff11f2310c47248d591ba258c417854f0a4e0fe41fe8827106231b423e80a9015e3fbc46a48dd92c624f4417854f0a4e0fe41fe895511ba256c2cc896503fa1574476884318de3fba4b1c93d020230f462a895518d6258a62ac4bd099225ba61ec82f0a9e30f446e81fd268a23b261ec82f127a153c25e88df03fa4d14477493d923620bc293893d17b624f4417854f187923962ce882f0a9e149c1fc83ff09da053c47248f991f215761fc83ff0ab924f6474892d0b4a400c0a491e1105e153c29383f907fe166c27688431082209c4518c6118aa4ae449e4c618b6a17543b892b9128a132449e4c5591b21534636482f8b6a307462a482587fa0fe42cf847d105e209415983fb0c8a318422d4c6f906202a423e498b8ee21dbc4c54c5598aa509447b89890bae1dc44bc8c6f17b532362a08bda98ab23a49748917056631544964c8583be23a2640c6f709e12196022886492b33bb4799895898f70fe41ff93230df24aaa639c541056531be2a0896298db0fe41fd807f08b907c620c8417001a07c2635c4bb0986230a23dc96509760fe41fe847b08fa19ac05487bd129131862a0891a98af191422d4c558cce0fe41fe84bb201d314e1ff83fb0e0e3e0c2d9935098a30bd41c18b9a98974f9433688a51062120a621c5a307f20ffc37984ea9883204c2764c3d83fa23925edc5a307f20ffc92a86f325552f4e3b890329727497448d4b8d8cce13f247dc76f11f52b4e3b785d68abb1bcc2cd84ea89e70f2496444f189e215742794819a196206255fc275073e0bec155920d0086006a538cb931539297e03888a08beb4a542fa4a2380d61ec20b6c04128f605b249ac59525024f12440c3d303f120ae1b793b08fbb220444191e523ce315a3e9c5b710551ebe3d787d31446054c53847d3829a054456947af957e297c0a78bd28eef04ac6bb401380262f6a3b3c01317191d9600987648e1f004c3ee46e180261eba34bc0130fa51a26009870e8ce3004c62145f7802617da00ac0130029196600987768737004c1cd462980261d9a312c0130dc117fe00986968be3004c34445df802619c22c4c0130cb115fe009862889c3004c31242ef802617fa108c0130bbd083e0098588805b004c2bf40278026138200dc02700270844107893505de17c400983cb003600b261acff720b6091c878402d85de0fa40164c1d8b4e1742602c2571c4530061258e1089274c2c36f42ef89260bba3b1c3d10ec52fbe0688d3c97d3))) (q (ReplayFast.packedGroup 6 0x130439f888b11261fdc3c486cb0d162ebc6b88b3f0e0a233a411c817251647844118b2516a22d5c99186f90a7a246e1bd931e9047205c945882316c22c5459382e52945208e26088172516478460b891b161a2c6c29e880910ee22942b285631062208a48dc4c1102e4a2c8f08c17128a2cb437982e51235208e3468823082525168f08c170982251240bd1e1182e205c5ac8b7916c614f426085b10b9221648f293c500a62cfa40bd1e1102e2d6c59289351293014c59a4817a3c2305c40b894789822cc45b289458a7a1bdc40488771146158c42084eb1287102c1594817902e2c9c49a8053166d205e2d884c1102e4fd442c805323ca4f145904817898216c440b493d85520ab430590489267158c2094371871252d210ac371042924b66028fe6925300640068170924b27fc9b28a8a9243497c9f148f18a82238e37b873e9173006421843058fc20c12405c0d5003519262a2864881bf1bdc0a88c3280432dac01089c51172037c01089c510160f7c5e982ed16d1202e010880b13891bae616870917ed037e4e2802111722d9c06f86eb1389202e1708b168dd7080455340df91c600844e280df0dd60b845e046eb80a62fd49e888f10dfe515c615871d0d9b04a48d840df91c6008402989c502522d7406f93d11652515ca7e861f10ed037e0298b3923c2202c06f928b29fa187c4758b6c81bf2c5c1728b68805f00bc375939c80432dac36683df01be238c4e28021242623c422f8b0316522d7445380ad0f1644f247cc5e5204d23d6033819880431b3401088e307964f4474d888524da2edc37f88f11086440a470d03900151b3601088e10b4a4c3447080df0042135c4e288f923d21b32470c02111c623843b8892111ea0f2c7e8871d1086441247ac8f51389248647091d50041238606f8021138a24845b488e109862d4a490c4850d160f1c5a9934716d123861e38b6d162e4f1c5a940df8042238c47080df154e23de4238fef23fe15743da91e1018e47cc0ae801b0b6e4ba4270870303a2073c32a80771bf9037e4e288e3004223841ef80df15c224845788771206623da490d3d129462b1206fc02111c2238c42388f123fe05740b183cd0aba3fbc42385a703c60f7c2db84e11e66002432a892101be09ec05083b90b1a1bb426f49218dfe3a6c95890f1218a07440e6890f05661134a5b48e18042238426b8aa711c647fc0ae8fef108e16dc9a28463091a00249928f9291c300844908aa7004227147f780a9268a2382490d243154d202e2cd859f182500865b389c504022a9c010880b07be238c1e683ed00a6484c1b6884329fa2f6459448f18dea1bcc5ef4021938a08044058aa700421db4716402196ba1bcc2ca8b6911e2132c3238021160523c69ba8773154e2da426588f09017202c5b3491f90a221f697d887c9237199c489480b938a08044058aa69227191c9be480b938a238c4898b1716062d741e2827124ba23d4452922b1dea1f8c054880b165123362d888cc922f035c915491391c616544e291e116a61304a7e88f10c3e2db42e4885923ca4f140298b3891e3478494588f09213485c99148f7938a038447b8eae91ff1db4a1546e98e8a118c1a885bf0dd21632478c8f116d123ee323837b0e7d23e692a8b5c9087210c5b648f791ee02c40578ab291ef2e5c0568ae091eb2c5c5a9941d160523c65b38b5316ba23be2ca86470cce20b2476c16503b123a60b180d51a1d239606d86c887df1a7c36d83ef0db9238e1398b6a918702546fe46738e8e49822fdc14700350fe62fd940280b30fe402c4273947e09cc33948838c8a1cf21a7c3df079609d41a78e9a8d9b2c5c5b48b6d168e0b943478d6e8d93275c9da92528ce727140fe8aa687df199402a860b07960fbc13a9247120a19cc31a8c95004e1d1c1a9468d8cce3752313c0090961135e3b78914871f1a3c33384c305ca2264364838f071647ba139c8c3268a230c471827313890a4e2aa92e884e747848ff81491fde02a49218b6d16d22c0c36683f90cd20bac1e2891f08da4ba42938b5d0b361bcc92e938d113a228c452839504e6479442087e309de13c4149856309ae1824313868d0eb51b3633482eb078a132432286cd1106479c92e8b5c91c7230c8ff81491fde02a42d389c516d22d4c2cf84c30cce4a1c2938b5d0de61d2c45190fb114923865b68b6916a62c5c46fc59f28dd23761f2876b19a523667998eed206123561bc86f3193a42c4895888c91a705447bd48cf85e64da2465c37d17b1230e5b389c51177080c51f48b985ce2c0a421c709167120be2a286f322de49523e4d0651b22193c305860d0c1e1844833906920c23f6433386f50de61f22416c6f326f9209632393f106f6500240fc211157d202e10c828e8ef349743b2d21727891a860a883188c930544405430f87960c3c1c082ef043e329a2e9d1e7128d170e3b781968abb1dc471643ff8e0a236a086c6f302190ff630c841687f315741fc88250b2e077c1ff83fd12661d0c2d885d28abb24b41fc88250aba170c1f081ff11b2484c40f455d8aba0fe4412859703be0ffc1fe85d39002229c49683c7172515763a0892c88fb1a843b243fb81664fa21fcc3fb07f2249206bc0c701ae006a22ec42d06bd0fe61fc853d12350fe6474855d104a24b422e864911b216c42ca83f907fa22ec48d85d31212) (q (ReplayFast.packedGroup 6 0x23b63608aa0824f049c59943ef8ee20fba297c38711d9116e2a2845a89e70f74279401d8a5e0072500c0690f31041e08081068eef01943bb46078c0e280210dc10104352fd674d827507be129c1e58bf489cb0f6c2724c55844e31e2109c3790425314e45a884529921722628c3d3019e07cc09880f301ee17c2625c54b11d716c447546979e221a5a621c3df04ea11741af886d0cc10bf613a82fc91e709d44798c98903f015440f84a698831ca48dc4c3d82fe16ec268884d06aa14920dfc1bf000d21ce0be8873055530b6132824b214101be0378c44985739b47e0819f1eed2f6e35f91ae8ef71d1c10882268d5b1b7436d83250c1610ac329465b97b61482316c65b0c5e1b3c35641bf8ef606fa309c613066d11f63168428824f0f8423e411587ba19ca087cf25021e049c08a8dda861b0c3464f42fd84660bf402b83b891e708a436882aa8437015410d881f8cca23ca17ec2fd046a207a602c6f716c52fde404929d0de62c9a5fac32305512f8e38b891897bf15c49934bdd875e051c2714baf8b7a2eba32bc5e50cad2f6e26c871a97972c74a0f8b0c847f08fc28e4bc1831a2f8a5ddcbdd0e122f2a5cbc80916c5064698180dd03212e4e40c8ff120aa091c8714b45a8d20aba578d0d521ae113485e4191a8f60642570d05f21ea091c7fd4adb807e107a56ac3c115912b1613a83cb2716489a049c5e1012516162c3858490db12a44364abf9e224cb2559cab325dd197e1ef82750796489c4c6865f0cfd2ace550919f0d7246a2550c6b50d7e4682545d0a30559215e2ca859314f905fe0bf940d274208dca10885680df01bc62c424d9c56386c1268e62931b0abc30b82a8931719cc33a45858b0a52141dc47eb899613045dd47538fd61d4a4c4c459089a3912255c4170c3212aa158cd270561261e2a38ada930b36e41564983886e4542087d0e11e12043c71a4981807e49ba4bfc4a119b125f60f2934c8a7f290c29f8b60810b02144d8899b029a27aa481c74504ea240a358ce631cce1ac4732497985fe505a4bbc18f031a006a4bac57315a919d633e8675004d13be37984ee92e7511c228948b228525c6258835e92df12c429244b7896e0d7a4b0c0c50ebf06243af480b818a202a440c53d0a962a22411c3d30ae6136c44081f701aa05c2365c70905850c762e0831d0faa1b2c41188cd910a515a411c1071396041c4dc85c1063a1b2c3ea89a5104627244b0838713760b8c46649618d960f8490a48cfa74250846b848cd8c8e482437a837b114622943c38789119a171c39f46cb820e0c744e589cd0b821f544d283cb0d95208e1e5928b139a272c365c7f3137a4f1445791e724aa270a083c2010b820c741e587d50d960f7c9ba93d1153a041c55584cb05da191c55682750b82165437a937d0ee619942de8961001643c2083c31d040217043ea86cb110a2a7c9e88a9d020e2abc49a8aac8d97080418e8aad04020c7454d85c10faa1b2c55582e509960a044678a9d070e208c1f085bd12de2a8c6288aab0c8e2a6c54f822f06ee1f24a0693a102fe36a24b7c6470b2a0b94265866726fa25563798aa490472aac557890b0d1e208a467c5951012227445188a523ca1e1c3c4890b155e233637a837b0c8e482c39c868b0e0a35c2365c20125162abc1e587f3153e4f1445887db15420b84117808106ee339a346c48113350c7634689550d1a23348f089c10b261b2c083831d023626ec40788ce8d1b23348f083d30b82080c51d868d25da25a65228945890228f2346c203147a080c52291e1147613044a2868d14692586a358d9112c1120629e848092ab0f4c8f08947938227244e1853d12d1233646686cb12274dd444285c128ae1dca466c8cd13961b2c9e88885119a041c48991e10236251c50589f30a7a203c43b49478d964f4444288cd137624d44de48cd8d96041c8f08e9b27a222141b68c17128e2d645b18b3f16f213044664947a3c225544a38b5a92ab2554593896d926a2cda4aac5b123c214f437990b116422cd42608876820f09d42de83e70d3a041c5d7871319311d7e0c2801a8d971b2c3af8955063a47844e083d3139253244e189699396120625f85930de6199c94e88a3114a229c4208831108a17242b2856309022d14619431da516402c18e496793962644a648965938626f44b1c6f312b70de485849558d961d7c8f089c1137625544ad84bf1391257e2a592d492b747844e085931396264446788090ac6228c420895981be270a4aac6cb23c2270440786cb2516046c3af89bb23c227042c988cf939651344c8475f87a623a43af86cb119d25361bd8cc09227284450789eb126a27da477c6f7278a1c241b9924c919f270c4dd86f7137247844e094ef1396202444e91e5119e272425f866705c6244a467d28b00a6046c4e691f113791b2e8f082030d96233c5198a3b147a29142e082030982251497682e511dd2516945900b148e233451b48cf9b9e0f4c3afd1f502ca0e1c07493df0ae615c4062801b0312075403585250ebe1b8a419c0072112090c88f46cb84061b2c52291e1040628ec51a8a3d0d1b164c40488a7108a229441884c10406170429e93f50aca158c2d88413148e44fc0a492ed1a1e02a43464823a83622ca40bc83311691b2e8f08817251616f44118b1d16b22cbc5b18b7505c20dec323853d0dee) (ReplayFast.packedGroup 6 0x2642e08c8d0ee64dd42a581ff035a2abc5558ca98b62324625f855e991b0264643c6a507be03e434f944b190704c4099803901c51a961ef832b84ea50ca04cc32b102e0cac51d80990d4a1e5c19585c116262d5c60b8b590a96320c57f83390cd235e445188a5114e21043f1884527d202a4687814916a21bcc619856316861722641cb590f2e2d5c1f094b516a20db43798c87166a085459288cf1905321e8058b250c8e31f68b788088d4b0cac346ca3b03fe2a8a195c099065653fc1e6831d113e1a945188a45227e314ca0e868c8d4b080c1e6913f128d0cae04c832b146607fc54d8b1d0f2e2c6c1e68c8c86570cac04c86a5079a1e5c4b449dd84e20b7c982471798fa0aca352d13f148a286c52184bf171a14fe33388a50f120dc617193ca865702641f085c10a7e1e5c1958b7519521a9459f8371119e0b8c641868518d6321a1b8c099065614fc35283e106e11a963cb8717175e1a9444ccb75097e2cbc5ba8b630dfe1bdc17190dc8657026429f8797079a0f842e0889913ba5324467832b0cce0b8c6418685190e120459b4c87845e4162641c3cd019e52d46878327127a15645c9432b919e1e5c59e8b610de608bc1958685160e19b416d905886571e5c59e83cd07c2033ca5a8d0f0656233c193822f127a416c84f82591fc927763cb83cd0b260f844ee84bf0cce12046418b0127ca0b7c9fb4c83819e52d46878b37164e0db467049dd967a2cb44adc21516c1226638b8baf0d4a2ebc34587970b26226425f866717ee22943c4887a9133152c59686f506fa164c65a453f83fe2ab489f8aab097e14fc54f8aab119e0b8c11790528a7f2ebc345900b056e0b8c44c40998132256c29f8b1292b702645ad453f813214fc40b48d5878a1de240bc9c1040628ea29fc53f013228ea29fc09903fe2a8c1ed85b10b82305c5ac854b0a7e2bfc19c8b510de649744ad88a3166a1fc4805943f164914fe2dd89a9019e14fc2b98d0f026204d444e80f30076479400a87590e0a4f2229fc0cf1a1e2d440a49323164a402c59a870911a9026629f8b1f0a7e227c04c853f1465026629f8099163612fc2d88b1d102e2bdc4ee855e902f14fc0ff8817153514fe29f8cc098a717045e3d2ed13911a862e08773235d14fe04c853f12be1a82403c593108a201c9ff495f96f22ddc1e6848116c914fe2d8859312be02645ba85b10d4217043b9853f24822d841ee86f312b62cf2350c0990d42291c2d885931486257e25f8c5312151a860ff859315562abc25f890b0b62257a04cc0990d42227e519820313711a8604c86a11465220614b80a91a1d1a8604c9297163a2c7c40b8af7078a4f9444e88a323ca1fc49e28b0f07ba402ca5a8b0d06da086437a86a11629205e4ee85b1163a033c58a86f312b62c3c1ee900b178e52d2312c1ff1535026604c8c91190618941fa836d102e295454b8a6f04e24f9445187871512220437982db045e1cfc5f4825f1a91205e04c8c910c4a32fa04ccc911906189404c8b0b168205fc16d8c868133324464183f506da189440b8b09167e4f1438488b10f0e4a3c32180990dbe1b7434385e5113e0b6c8824c91990618941ee8c912482330a648c1ff0b82324480581ad155a332454e4c839906330666086251922291c65fca45198e28c2641cccf0c4a33545858b79168219b45b28cbf0de6028c03d817f05b608bc6418e1d20b533860a4891099ab164c40b8b3f1952334e40788ea902f16c440b8ca58b623bec57d8ca512b5333e660862519230f3480594ab19a6333c5858c91166209c433683c5114a0b6c10c949c99a72cbc58482db04321bfc5b186f71fed333e2d883cd07ba0fb48058593199e205ea648816999f0db457c8efb0dea32d2664c27105b608645f44cc18c4a330466185c1035a291c5228cc7946e53d451e4cc38c4a17040d6900b1436291451a88a9147933060ff85c1035a2abc55685b11977152c40bc80f0abd18963128cc119760c740678d0f029228f45228a47146e532437985b1278a205c5e84cc18c4a330450d8a3d148a291c3b2ca370eca4952660c6250b82402c37f816f143628f451a8a4529921bcc65bc1530ab23dea312ccb719760c740678d0f1982373c0b081350262369403280f30c49330618e890107120ea4a5a4cbf96f22d945988215168132ee18e80cf07960f748058bc707d932de0ff8593196e2abc54f8aad154a532465cc5b112c532de0ff83cb07ba402c1f68a9d155a0db437a854b196b2024451878712461cfa4f2c4bf0982279257ac66b15e92f1e687813512521ec2480c3cd019e24045e38d0e995b0dd41a44a0394064dba654c54b148932963798b00994323ac57d4c9f816253ca648cb7927ca2c2a646c481162932165ba93e5160d25a64b48a4298e32d84583941f0de6033c596874b1a1e19946384c8183fe2aaa56ac3c715a931e64758b0e856f0f1c63c41fb856e07ec78082b91df131ee86b8c7b21111a961f086a48c7718ec6564c7b8492447a63cc3c1153931be0ff8aac98db199c3358a5298d7199c3358b0897c70f8438b8baf0d4b2f8c1c0804f0d4a32b2630ca7708162a2211fc23f0a3527762a58a32919323244da80b313b90ade86d908d056e3c8a62bc4bf0982267a5a1cb57098a2d0a599d25d16a12afe3698abe95430794a4947ad806a1eb234bd3250d2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c5ec47eb82f62cd2346c7eb13c1007600e868d11320f941c094b4803b037c04c8b53164a00745ac493d815224063348d7925f6504200ec01d16a1239e4738ac102a22b7a473c14d029e2f5a465c7731c59226606f8b5b1132037c2a585b116b22d444b1900b1669226606f8899164a037c465480f8a66203a465c533101e2d6244cc09916a5200613d801a8d1b037c34642b1879e0ac2392c2db24d50b4e91283f507420d5c169446f913a4edc451430f8702333206fc203061e037c04c85c10e4a16bc29988991196154c1e485af0b2644fc34288e7120212fc6428b7516c2228c45387410cda135437988411b3a11bc40049018b2617242af885f16ea1e2466348e796122c1c2408b00919707fc2e081ad155a44fc2af84bf1555226604c80df0e4a16bc299913f1132232c25f8b2d16ea00745b048cb8a6616bc2c985c90abe216c597881311ce2d8a44cc59316122be44a88b06900f12fc99e4725991a1e5c1e688ca8e272e8c614430f81be02642e083e107964a2c392830f0e2627fc2a989470796333c06794b51a1e0c9c545893d0bc208e45c94713a5160f2c1f083ed06da07fc2c98c8d153e2aac2d785330e1612fc32388070b910c3e9458593061e1c4c4e285af0a6625142e4885d0f0e257c4f882128e274a2c1e583e10502164ca5a8713097e532446585af0b92216c40991e712022d8c4738b2e861f4a2c1874725a016037c94580990e4a22644e285af0a66164c62989bb1396254625f933d28e5226606f928b07c202644ff83cb0b26232c2d788991146229c42088450b9212fc59688e716c12266a5a8ce505022f2c44c89018b2631c43338bf691972da45b5848116b91c9606f928b01320c3e0ff8593191a2aac55685af0a6612fc99e88ca843b0f943a283cf05ea078c1dc827719c60e0410e830f0e4a236c039919a84670f2c13a82d112a208cc3b348e78dee50ea06fc0df11ce080c4e648e781be240404c88e70041257e4f489fb003a27da4a2c4bf142e27bc00e8a0c91cf080c4e585b111ce26ec805896691cf080c29988e7137a0f74a5a836d0e0e2f62480c0df29fd12de11a890481bf037c48084b712bd23fe676885e896f240406f88ff0b62164c04c8c4b097e251429985c910b2217c8f28789121621a45878cd515f619ac25b49458132164c62584bf1289312e59e8b6910d21c340bd88b1245a0d745b048ff9202037c2e088fe928b312c59c48ff87ba23fa480ccc10132187c06f8c8d0b2614cc0ff8aab097e172442c885b23ca479c4a2900b155a232e15b8c5e901f1c1c46542918d321b7206fccad079a02642e080df19aa4b441b682910a6633c438e81950aa6203c5bc8b3f0e0e05ec7e2480f92022d04585880f16c924062998ca50e0e0f147e28cc5120133c61e68cd5201652ac6788b2f19e62c22678d00b19aa0f34a55853325a20db4678870716162cc4679c21901f2026c0994cf199aa232c57c83c519773314593429199aa187c5818cbb16d5037e06f8290901f1c2c8fc40df8a66170406f871d032a203c5a0817b0e1626a62a98fc4920305ec59b480f8b5e14cc2c98755116a21143adc80f0b911d56434875481bf402c06f8b79166200745b240df87ba52d41b6900b0eb622bc458881323ce1e1c4808b2f16c6135406f4901a83e1c1c9ea8b268eb71d6c6b38b1c8eb714cc3838d6711962c32148c61f16da152c1488b3916d6152c4b18b5c85232db458b83db0c3e17041ee900b296a2ca41b68b6b283e0f0437a889d114622948f287870fc61d6c39f868b0c861b643328901160609c416d8290920326a448085d90aa60a742688b92995b07fc04c8cad154e14cc0ff8aaf155a1c1c4658a9d20163322656c593191a07fc5578a9b1ace22bc45891e70ff632b454e8809155932b60ff8aaf0e0e402c54f817b195932360ff8aa696971c2c5a0494590d22a7a3aacd67161d026616c8a3b05b2205c5a5809907be52d41b6894505b22d5c66a8aff0eaa2d6c5ac8d7911461e1c3238d03251d1d5604c85c1128a2d2c1ef92410eaa1dca5a5c2d90d190a4610c8290928b323416c8816900f4c7442e46a186fa0ef45a542d985b202643508cbf100e26445228a4304022512403c2d9148a0b6404c86a1197e290c6788a310cd612fc6bc88070166251650d83cd1289201e45394c9100d33c604c93bf0d430b6452385b10d420c744c88a31148a1304a64855e8d430b646468cf10d0a291452184bf0cce1a82678c09919df1704a3b4ce185d208647fa48ff8ee6490216cc2d9013233842de820329fe23fc1e6894699cf2c1c3368b7499c30b6418e82030236525c4db89cb0abe12e44df4ca1934a02cc4db42fd885e0bf2646c09912b703e434f8133026251045684713967a2cb44ad8b74896f330c65042d9991a3384673809907be52d492085c10ee603e41a886ab05b21c4c3d5886f0ab212da673c09907be4904673809899db1e246614ce78b82339a674c4bf198d339e68f877299cb402c13a890099c302641ef8c8d296a03e434f87cf02660b5474e900299ab09d44808ccf819e2fd2664c0f90d3e4eba646cc8d18dd331e3358cc385d24f2a660c1ff155d32fe2de88fe996b03e434f86ac991b02642e08c8d0b7a23fc9df854b03fe06b45558af527ca12fc453880701f20d4416c8d1f015204b43898d52991b) (ReplayFast.packedGroup 6 0x475c10947fd8e160ddc1a487fd0e7928761bb93a893fb08bc38b49ef8e1627f24f0c377045e502a4eec379205d268e7a48858920f053c50846ef81a619ec3778906933f16445df499b8996130453d435d8e1a21a48e0835c9103284443489f68fdb034c33d8b8b120d05ae0b58041007604b2184c3bd02920c24440473b8b461d041de80b3132e4f9444e88a708461e2c3f645058dea1cec445888d1092479c28249978cda02cc9bc93e493130f34a5545fb811207342fd49518ee616b248cd3230df2054c90f48e391f2137a441c18323ed091e1238e0f2086094c7f2484f90de213a0ccc011001a0662123c883048e097c7104883a13e091473c426784ce220c12d825d1ce9220e720825f225d099e803903f04ce3832437c86f1312251a437c44708a6115472444419cc6539c2208e52909f3ca4730484b960a0864595481d82764b0a3ffc1050035100620083608977066c25d45df81f2177c16a47eb83da05243eec55103b114962dd875f0a4901e60748079010e00b23e0c8b30fce22c43fd87ea80f30304074875f02fe01e401641279a320b8c09347b9a72a23c23c7c69f08091c5e82f942122091b2e4be85f68d8b47cc7a2812c8d53191c1bd860c8c9f0e0417a89970c9e311c31889188cc7151447141a383461d6232fc53908f918ee60381d48c1b42cc7fe8fe88a830e343c744bb8a72249218aca0727660c52249c535110511fe2df80f90d564daa23ec707249a359a1fdc3af05f217f21f2c0f700350ca6a10921b20c90c561df831486430efc89e86f70f7109e613c86628637021c00d427781524f7a03cc0f700f1013e1f2919b009e18ec3b4410d82be059c00d410584ee4c1a02dca4100b628ec0828771021a28f452282b308161bcc4c884bd236620748ad86ff0956213a086d345020b28ec51e8599020a043452286f30cce1d2c45287890e2d041608282b314f6266426486450caa02540408e62852b0dcc79b4105852a264415991ff1fde0024522804101520f340f1832106522a1418d8104865327843338a4286430c845428a4d0c8a0bac1e28c68864312f420589e108fe199c528431b87be3a6c13a93b8852b490c4d18a89152a3fbc05482b3152e199c4f042338b661c1c9e9922f24b908262d9870710964f4a082c99b020a295a093c68f0d950436973899e80b7290402d8209024e1dc42da85d50b4e175c1fa836d0a4e0acc0868a7d14f2289492a86f329d904363b8832104661dc42da85d517a60ea41ee829526ea15cc1fa8389187a28f4205810d218e41f41948241202d0a569ba83cb07ea296c5438a6d08161c24325822f0ae630f44af907520f61b3ca6882aa84671dc42da85d50b4e15cc190823312be1a6414a810d14790a5670e849284670fd465a8a5314b62a1c2058233080e29b461e822f05b64142119ca87145a1bfc0b78a650dee054c7b341278ee20c841598a3b0ee216d42ea85a70ae60fd489f8cb515122a5c6308a5d024e1bcc5e983dd14de30f44af864b045e1a6483a930b20f10826520805b0ee2285a0cbca07272e47b2093ca5d152e295433682db0d51016e5218a3b024e290402d93930466065c3338a44832f291451983db0d1e286c1e387dd03031b14159405b94820a54080868518da060407c8131026600e402d8c9b0121016e1ef804d09ea07a42d391ff296a08249438e9d0f820acc00482d5253212ec4bf8f21211645ec02d847c830331b40c08a45032e317c45287e307f628ca0cbc3c7078a28720c0cfef1e660acc25d9155081628f2093c2951482049c9c9843914fe2a5454b8a89145e167c33386f3078e4b3445188a5108220c41598c610a8215a40f584f0824f049c53d8a9515261dbc92181970bae2b8c29389dc824f1a140c08a7f149629f453c876f024e19a437991d90566183418d41818d0a31b432f818107be170c07c89510262320c8058c9b013e19820c0c86f0ede060493687ff07e921be6368a9714aa297416f86a98b3e2a2452a8a5d145e1bcc1388bfc8cbf3fbc9218f3314ee31849ac42959482287c14a8a3b046627bc5214233a7260f7c74d80f9248e197c95881330d52032c060806910de4cdc00d900b04660d340b7949093df4e4c5228a1b147e27bc5194295947629045138a45143e28fc5218a31143631ac51e885101660f14011852d0de622941ca8ee10fc60a5412a8296944f169c2aa9286943f2904523876f142f15542eb49dd93ba2a145138a4d14ae31b45c683c71f21277640187050ede0f8437989dd0de61a145a7925506da229c1f8878b079244f437f83b723b1277650f859f1456287463689dc89df1354277481d9d9e3ccc8ad4569881615042b4881c8047008c7c14a0d805a36ec09a49ef878e16cca5649e9a64a137a4f0c59f0de633e48d6874a8d8b12ec32286c4931f1bfc89b4717a7b6264234ec8a50f121c5a1fdca3107f6286a1c9c59902110b4e1ee876d0d3a0b4c1c9438f81ce04ca082c59f0cce0e3c08290b88d9722cc3f388b10ff61b2a4b3ca5f0965257e36d86dd18ee17624a8ca55152e299c51788a915110c86207887f0dbd002e190800a928f454c8c9844f1cc521ae1fb8e1510d5213e42780b1015e2872427c98f0166264a3f5c2e30585184e54583af0c25007600e80df01322d4c2d787eb166a2d645a8870b06f235144278c9c928b)) (q (ReplayFast.packedGroup 6 0x11cc51d42c3a27e05ec5218a4503f2402c51b41f98b2a191c17185310b5e1c2c1bb873d1116223444a87e50fee479c42282c326d21724359838d0ea105ee0fc900b113207fc17793ef155e2a7c1ed8f830e0e05ec1bc88b10ff60d22177c4f50e3a065429982030b821ffc4de870702f626a20fcc3c90f8a0f24299820303fe13d42e0801d05de0e040fc93ef0c9e2aac1bf86470aa644a20fcc5c1178e53fc52991e1245607e44db42ef803a14cc0ff82ef27de2aac54f864702f61ff2177c01d040653fc52989bd23c21c2c1bc89c323f226da16cc2ef06e10a5e2ca8597145907863a285bf06b5037e5b08d791601031e05f80c701be4a2c805829700421f2c5b58aa716da2ce41e381e0852f402c94583c91176055c4e293ef019e226454681f3151e29a454094290cca2f4206fc0df247a402c5818b6b16da2ce41e281e18ef22d7206fc8bb138a037c0abcc8d147d037e9f78a2e818f02fc3468b69018e2d4c2c980df097e484c1f0861f16da242c45a88450bf1031e5b4802127de2a9c0ff8a3f070e031c0698289242619945a383e1098a187c2728b6c818f2c0c16f802127de2a9c5b588510cd2227445188a523ca1e1c3c4890b16da0f842df8b5d29fa191c37986c71a0e1cda05fc0c714b601e623682d9247a0e1c1e4868d02ae4dec79883ed07aa01e423682d9070e02fc1e4840d052e07845128b0883c31d0c0ef846d05b20e1c2c983c904e202cc1e1847103c24f92238d4c714ba2cfa14bc1df16f22c2c5b2874104e202cc379829702922ada206c7c9155d055e23682d9247a0e1c2c983c90d1a0c740ab8955144e1d041ed867103be08041e389b71ea609c405981e194ce229a0abc31d08da0b6491e85930d1a29b40ab89b714961304475847115f5055e346846d05b248f418e8a6d07b61d0c9ef80a902ca07a41c3819b0b260f241388a6f27ca50743368297114622944e182050ada15ac0f0884110621bcc3e184831866496c206815694df11b416c923d063a29b42c989cb298e13044758471167d29b65bc89cd283a2c2a532c4c111d5296e52d8a6494cf1e2c5c4829694cb11b416c83870b824dda52ec59319a5296e2368a0305b10a5e9f283c50cda0a5a513caaf0402273203cc0e9014602240438078944b0f1c444cafb0ef22c023e4ca99155a2a9446a8a9e8ce3269454c941d155911c61e483dd03163f4470388db1ab6028a1ffc6470f910ce60998131010e17da05fc0e902ca4f7c05f80c90ce21d7c04381d4818f1a3406383ff08e2222491e8b5920162d6c59a93c5115e479c19c87cb154649545a8433996b20ce4599488996ae280c5ad890b116a21145ad85b1182e2d0ca5785c888e30e1c07483c9111211c23c2c7851af10ffe18e838707920ffc4e08aff04020b741388aa302ca4f7c5ac833916a202a492e887d114a2d5c3f1923d051e2d6c10b8779199a2cd21ffc31d1dea11c44aa923d0566253c10083c7023627344e1925d07b61de444e89bd23ca062c1ff8758929f2abc4d28a99154a16c426383c5129e4a0a238c3870b8211c2501c3e12425258e64b89c8905b13143228963040226dc41689c292c72a64552882d8cd220b24aac9cb04022ab218dc089063522269bd83ed0752028c0448087003617dc983470f8e1e076a3b2c6f316c107e6054887c818f1a340fc80c7299202649f7811907921f14820900b111228f43b28a1a911316c40ff8aa512c62a7a08ccc6f1489031e04c83c90d1a170418e87d514a648ac0f185a90b2a031c0fb94c90c5222243ff85b107b616ec231842d091a1c0c34580e7023222bc45988b523ce1f9c42285c914aa0f1497c925d0252270a444c3c90e8a0f843b685bd19ba280c1f841f9813207e49f78a5712aa28e4069900b144a07fc5228a37078e16ec0988a3d01ee1bcc3bc8889148d289604c93ef14ae255451c900b01a62ab450d8a9f0a9616ec0988aa501ee1bcc4448cb9155d222680583e11112191c171822f20b6366482b495581324fbc140895503fe29145128669113a228c45291e50f0e1e244858a4717c60dc451b85c711ae1bcc51e4955850202649f78aad1436289c2a588a30f0e0dfc32389550e7d295e6408a4283f353fc18e8099079217042d481f90152294c5e3887d14ab28c410189b690fb09c416f887d1af1294e522820313951ffe4e68203148d0a5e44e88a508461f8c1788cbd052d037e06f8a3e80f301e43ff4a4d8b522fbc0689436949714f45804a2f803a28fa513ca991af22ab2512ca1b1462214452249e58b2a16445b1499d81a60ab2346c1071619189629d89408ad3279434641078c4a2c742b48106928316546bc84c52679171690983a7070e26722b4c3c90ad22bdc3f987cb161e484c54d83e1078e2c7c3bc8b148ad32c541e283870ad20fd43b68f31163e1de458745698ad22a6c1e2925d114a1e2458d866912821714661494196361bcc29e8941098a2c422b4c3c524ba229441888a310821bcc2ca93ef02ca343c58980a90cda15a2083c3c9113e3bd444f89b916262c5426084810a7a0e4458d8b17144a041c2af8af6944b16c489f8b1e8ad315a4588489f953608044dc42ef8cca09e617a85bf009e1c1439b86f1066209e410f82ee8c4b28cc44f801d27de18924cfc595133d201e4038b8c8ddb1bb41804a1f917a3d1470942138e9e) (q (ReplayFast.packedGroup 6 0x26242e087730bf20bbc2f3866d11a1179e5ac8b790b62179a06fc5c10ee652c46b98329081a08241e1831501be08644d6889d123247942b6c56d166d187e5bc8aaf0c032d945a08153105517e65978b2d164a32a4598456f8e1208bc16d8716840b03e4908419782a61ee20aac20502aa164c2368329032e1e5c029861f0bf21d6a18acb7916c623bc59f4209965e2c9c59888d51641065e1048197062a44fc2b74315862a2a922b7c61f27ca22748f288a9154e2abc26a8f83072e20020cbcaad16c6065c5b5455f8432411a102c20502aa157c2d788948abf0ca437f846d0d0a164c32d8c8516ea2da444e88a30cda157c4208b610e821bcc26a8db50add08160aa83290409179e2368b7904f62dd42f38b1c840b2ca42d78b2f19222cb20aac32902aa4fbc102879700a6140e59282ef96b22d6c49a8b34840b05549f78329164a2d5c5a88b5916a60fc40a4893d1a1d055619482ef04120554102831596ba2d8c37a841d166e52c43b68b6506f63b82102cd7302a61bdc18a94b10eda187c1028b6b27e6507a102c6f702a6281c26a83f1107a204c5bc884910b6223438382b327ea140c21e873682ab2a94553832905de082426a85af0dee35cc080819b065229c455688a3118a0fc420e820510821e1c0aa8a9f0f8613aca5892350eda18043f48aae841335cc54e83c316522c9c2e08b2f0f5a228c45388410f0e1e2c27781eb0f1a2c841c294b10fd61db40bb820916611e363798779291a2cc41b6876d07e90bbe194878d05dd22c61bd82190c8e40247fe91308f1b1e345b1888997222d823c6c8890f1a22565b58b9116d10c560a9831516d620ac59c431582a60c541f88b3e91132aac5c88aac90d70dec23e483182a60fc2177cb29165e2c9c59682ef1645200637b85930e82507c23788768ffb102c98447fb86f6086417382f68fcb0dec5ec465b8b26196a3dcc6f706f6192c3dc93f08fbb1a7c6c247c1877a08649fd47b584322cba3d6d25d165d1dfe4be80d68ecb1ed452640df865235e43a780df0df22cb23b1c809167d1cee05989ce8d6b151c56e464f9192282a249c3730e16124a314c27103bf077c39d4625898223122a8cbbf133e2312299c14908251076298837312890c56179831487e314a420e433d8a5221da18ac37306290ca606185910b260ca419e83f10ec612be51e820313850fc66b980c2867b007453c43298186163c8fa8d7285df16bc312427b96ea12fc5ac4273867a2c220d6c7071695041e2638b7a8187041c181817b04e6402c6648107079209cc06193ef003a25a451d40c384f60c0c083817b04e617040d68a5702320bbc0ab85af08fe00740618c9114750bbe181817b08fe026213dc303020e05ec1e48d51244909ce0838a55060605ec1e494c904e627d43e28a5307021ffc1e285b104f6080c51e8779146d09ee4b2899084e7041ca64830302f629542e08bc705d209cc1c0827b14a619a41a883290aa6322438f868121c909ee1c094c90b820ca42a980210e3a0bbc13d90ea865353fc181817b013216ec299846301fa10b425742738b82041c5e394ff29920c0c0bd8a5507be0f241f88a530ee635e445188a70f0e21141a886ab0e0a0ca413985af0b92132c3d689c306fe3272194c30302f60264299846301fa50d2083c5c506064f4406384f5020e0ca41c383c90aa248f43f9871d081a0f1c30d82db0c522d0459b8d67242e4952314c3771b65186e4448b0a8aa30e1c18193d1018e1f7419483c90b821544555862907c2193c59e861b16c20524a0392548c9f0ddc3858765169d18a627a877316ee3f44383871d167a0ddc8a045518652154418193d1018e1f742d786b48aa30c0c9e880c70b5e041c1e485c114062c1c3b98b0b1fa2206c34787070f822bea19ecb071602120457f43298b8a2c241c383c9060617049e88107018e09c427a85af0fba0ca491e83f5155a2de43f981df07861d0c38383db1ace1c7459f88af11621dfc9168b63285a05dc19e8629225a073c051432996ea191c1c3830327a2031c3ee84f5020e0f242e083290c9e0acc2a884c523250ca65ba864709ea2cfc3858377045e34bc8358c8906511f7627a94fc8f97270c1008aa48f934a7c77247ad87921f144d08993292e272435ac9410565186e17a93d1070e0f2431d933b0dc6061ca66861a81eb029c19c80f50ce317dc8ed801a8cb719ac25f88ff0b9118fe5849255160118a61c387dc8bf3216442d91e523ce17e49f28b3516a621a45ad45f9967e2de44348b6a8bd319a45ab4581993e537c57f456da78a2d922b5c7ab0ad64cda1fdc64b0e6d0f9e303923b0f590b0e82d8e3304a643c213dc70b146d03c63a283e719a20f3c06980f1094e240a078c3cf04ea034c05382c3055e26341fd801a818702642988a2e814f09ec07884670186029a1fdc0f507f515ae31f85208a6716a42c0862884ff2b8413f85e915c10fde1fb886b1c2a276487344e5887e460a241ce87185a528487a447180e64cda1eac8010cc10e3662b899b13310dc66a783710d6a1ae48da4371a37e1afc8db435b8cb61472161c275079e24fa0bdc0c70d1a05ec1ad82c3148e291450d83db1f060f1c45791e724ba28f21adc17b05860d2627a89ff0b5e291c5228a3d13ca0f6c7c184d512d61bcc45788b50292204c8f38845200613ac94e93f50b52) (ReplayFast.packedGroup 6 0x462135c0c700f209ac9f78297017e28d4061c0c305df034c5fa426b80f213d4177876d04d62912177c07905de291c29887070fc90bbe03c8a4484d70c0c2e086ff13fe154c37a91c4825b1bd448d941e818f04b40638079003a026451f85af271228f451d80bf04d6290c25f8877148909ae03c801d1466026451f8797069104b603c801d013228ec51f9389143616bc0968a4301462912096c079003a026451f8c87143628f405f88311489031e03c801d018e28d46288328818f01e400e8099060603e4099943114621b1493340bf82f628d2051c597100d01e6159807901be4efc03c80df2516195406f83e124264a2c051868d165a192c26282e321ad028e2a380df07960f841f6836d110e4a2c09680a3017e031c3229191167e2dac083c2e3045e233c82b40c7825a151c06f928b16ea1bd429d9208817f037c443928b025a165c2d780bf098a0c5c4628b3e817f2cf420e8b748147151c0968b1b0c8a464458e40798566037c051807919dd028e0518079025a165c2e085470ee60fd41c3853c814701e406f8887025a165c2e08547020e1dcc20683f5070e2cb203cc2b301be1a9406f86ef05de037c37788870d1a01e45928b5b166a0e1c05180bf0e1231fc38e93ac80f3037c09688870a8e1a342cb826b16622d041c380790146031c38e8c7f13c109ae25c868d0b6209ac1ed85c91642268c06342ef81be221c17780df110e04b42cb83d70c022de21ebc547097216c413585c924621d8a096c0df025a0d0e2bb94a48147028c9bd412d81be04b494582b30686037c09686ef15450d0e55780df068609ae25c859304d50d0e4438a9e84d7151c475412d81be0f2c0968aab01be0f2c135812d8aee033c0f988e9025a057414cc0bd07c909ae37680df110e1c3c14c84bf04d62ae4567853f283d09ae14c85930e1e0bcc1b9834304d62ab21a1c6ed15350a6638780df110e0a6456786f5283e228c56687870a8e23ea14cc2990e1e1bb406f888707960bcc1b986b507c20fb438b859504d71bd4a0f9387113a228c0a487f70fb61e1c1eb82e30c8e08bc46b826b0686149c03d93a68e2f2b9c06982e30c8e08bc32a898721c6415c0e9940d02591ad63878aad0dea507c49a88a30f0e1ad446b42998e1e1bb406f8887157a2ae437a941f06e6228c3c382991a162aea387c6ed0d1a037c4438aad153a2a7c0fc80c68ddb244c06f46e98caa4572331c3bf1231196e1e289968c7f0df4331400b875e002a277c59b09dd00be7ac802e8c3f258c5b7438d871a016a30dc52710dd17e6a648a748beb0f3496845e981ee50522f3c85700b505ee181817a818f0c0c0634591828a1bb2082c19b113102f60608104803b066c00e40bb8b7625ba009d31b002500be1d7802e800302f400080ba8acb16bc46245638bea001a29ecb3116f21bd4404853b8c960dec8b744938dea4fea18bc547098a16bc18b8492881b2ddc5ba85c10ee652c449a8b3c87ef0fdc159431581f21b12083c5b1098a24bc63c40df81be041c5804205840a4b42083c107227e037c18a832915f22c241e080530c350c5606f832915f21bdc5258a990c7e228c3c382b304e70deca62410781be0ca457c8b07020e0f3420689b70996292c584831504e5103606f8b07020e0f349f78272820f037c1948af91532054c5258b0907f6131457e40df86521bfc06f8107164e27945b18b970dea228c3f8840d0f822cda206cb27079a103206fc0df020e1f2a299d13f16c9103610c837b070a52ac804440b8fe21f8c3fd42eb82ba1ba20cbc6f71049041e15983290dfe041c263819705d6102c37b840d0eda46ca206c6f70f7205248018d0f0b5202a420685650b622de489c8b5a881b14ec2c885c910ee216c3fe8b5888172cbc1e2925d114e211494185b1227e2cc2175c3290dfe041c263819705d61bdc3dc81492006343c2d48f330d0a455c8d5840b0bd22d621fdc93310ed0c5643b85a90ac614cc0fb42eb898e2cbc59682eb0c8a1e12083c2b301be14f40cb8329020e0fea08dc42d0a49041e1e689bb139644fc08d8877062a041a1fdc32901be14f41fd8196862b16a418a81f687f70f344dd83fb139627242b18481082627040a487c6832f0acc0cb80df04021034556913f129d10362c880df04022ab455582eb1059065e06f8329137e26940cb89ba87f727244a089ca86270c4c753828b1a810c4e81b927921c90c264dd82011539082638781dc81bf52ec06f4205874208120aacb9116c5037e06f913f0412055406f830927de0feca0f88a30fe20c4a1fdc3c50b2a0ca41db8751114a1e245968ce916490c4e37a83c504320dec5c887c106262cf4178838517350c26194820906122224104832906120feca0f88a30fe21bd40a993f087f72e445554309965a0ba43238785098a2c8a104c0df227e0ca459786ff04124fbc342898906110c560a487b886132dd45b18b590f6a1bdc335904684130ca459785e70565037e06f83fb00a64fbc1948209062a0bbc9f2866d114622943f887e30dea0ef46648219135a1f049f88b0f062609c418443fb82aa10341c2818b07ba1fcc1cf83bb06ca1c1419483fb05661f942f3caad032e2d8a1fdcb2f164e2c8c3d686f311461e1c1fd440d9ae60ca420682090c3e0f0c18a8219135a24644b640df8652170406f93ef079a232c34287731fa2)))) (q (q (ReplayFast.packedGroup 6 0x5bc37f94c9196e28f203cc01d0186013a00ec0df07961fcc027820100f202641e3801d139a26f43bc89c28133013c04c81e90231030e0f494fe8133013c03c81e912a9013e16c8099009e030ca7f810503c205c606382ef0651041650d801d155e030ca7f880f02ae05e406340c38b2a53fc0618a1b02f6170437a854b02de2a9437f855911a5013e04c82d9003a05c4206804f020a080c8f083291376013c00e81050b52400c0a491e1081a2954a0f86f511461fc4350404f809e47841948a35009e16a4801814923c2087ca0f86f527e5013e0fc840d009e008410e801d0b8228d4805855313fe4b8c38e8da106520f3496883df03c609d46e78bf5187e322c62a80c50bfa03f4351421d881a08d20fcc40d003a314c0fc81050406478491589b7065202a448089ba83f3103462981f9043a4784915893d043d07e600e85c128ee07e210ec40d043905c616c8099003a05c408285a920060f3442a840d02f60c2400e87ff0406203c4dd4171858216a480183cd10aa10340bd8463063a05c4010431d858216a42069003029202fc1f884ae8613008423181718b7605c417ec00912f90b0620680bf046b205c00e804f07ca00842ca86251321026616c809900f2037c00e823527a222141848aaf126a2a7a11acaa500f2227c00e8235155e0f6c06f83cb063a00842ca85290fe61bcc6b38a9f08fa22cc475835d0ef20cfc3f3812902260b0211ac0791349026606f91e107960b6400e809925a24f44029836d05fa08d42608502846b037c03c831d29fa478401085af0b2a00742e4885910b621748f291e70f0e0cf411a42fd81be4f448f08079063a0084298839107f6270403c80df063a00842d78595071a26ec26a932305fa22741cb8f48872301e406f831d004214c41e592d106da014c9e891e10b5e165400e85c910b2216c42e91e523ce1e1c440833da6460e445dd93d481330b6404c833d098e0aca19ec0df23c201e418e80210b5e165400e833d16b62d4429485c910b2014c1eb433d81be01e418e8595003a0cf45b294fd00a623ac59b409981be478403c83fb013227021fdc0791385026604c80df05b2014c2e38079063a00842ca84d5071a0fec346841d115e204c8f384650de227c41c38a732425119627584730e95107603c80df063a359c01043fba64622741ebd1e50ea90e3603c801d1399026606f91e100f20b6418e80210b5e165400e853100a6172442c91e51102026434683911ace282a19ec0df00f20c741c8802085fb1d0499186f908dd0b6616c82fd020225541018a450202037c8f0831d00a6305c5ac869514ca2cfa17ec2fd081a272a198c59d111622348f287ef27b21d6217ec9b300f2046217ac0f90b7617a423186cb026105e607c93410bd205e216cc01d16f109ee0699226846b00742b640fb87a6078c07d869f04ea0f8c339921d046a0bf410882aa84f3007467740998b5e0cf2027c099063a037a00ec04f003a11fc063412d87c204b435384b683c3078451a401d803a013c18e802f87960d4435580a3120a207c0178902803b00740fc8203065226ea0fcc0df065228d200ed13f03f2066c00e820318a653fc91589cb23c202a44808a54843f037c51841f9809e44fc0fc821d119a037a10ec099148a179c1c68565004107e6027913f0146037c6298a4517222952096c2750796489c253898a814709d41e587450b7e20541a886ab01fa2414232894b0cb2523c33e8e30809f013c0cd801d02f6028c9f7812d03c307fc54e412d83f20784027801d01464fbc89f8aab0a9604b20fcc1ff009d078602781ff003a028c9f78aac8147028c027819b02f6080c4dd40a3809e028c0fc8203003a16a40f1941f114621040f084d312b107e64e58203009d028e027819b29fd013e20e80a3081a0c7401085af009e05ec89f8a4523c216541c688c51469028e051804f02f610741e583e103f202fca7f80c701a60fb41b6941f0dea228c3c3816f0dfe286c51e94c91276054c39f86c307f507e6027913f14ad028e08c804f883a44fc03c831d004216bc02791e1182e028c34685690aa214a443b85c91792217437b894c8147478460b8079063a00842d7913f014609e410e94fd07ae172442f878923c20f5c0fc821f26fd09e68f08079079609e44e08481138509e603c89c88147478460b83e100f20c7401085af227e2dd4a7e827b0146172210fc667129108765b08b5707ae0e42051c85f10ba191c3c4878710f616fc34587690e0a1cf439b837b06ee1bc4597821d167d013e03c889f0972165403c841d063a00842d783cb227e170430f804f0402132c462853103f2191c18485c9153e0e1c42f885d0f121e1c16c404f879601e42e0913f0c3e013c0fc87f31355013e03c85c1227e187c2d783cb0a6207e432380a3137a27041c28fd10b7e12fc18482f5009e1c54388875d0cea119413c8027111a087c8f386d7066112fe41889c2897301e44aa441d81be44fc20e8a3301be10345228a311486264443e941d015248ac40b441d81be0ca489f8a35147204645c88a56881b4fbc06343e58b5e16c454743d78996300a0fad1f31ffe07d21a4c75f2832006a18bc0f912610a5e1cf8dc284d709ac18b80c700f207fc14b859527de030e0638079153a030c0bd4317a27e031c9f7826b062e01e44079040862f031c03c8297a7de) (ReplayFast.packedGroup 6 0x135600e8bce899f00745f544cb803a2a0a263c01d17e1131600e8c26898300745d344bf803a2d9a25cc01d169112de00e8b3a895f00745b74481803a2e1a237c01d14c5119600e8a6a88bb0074514441d803a2a42209c01d171d104600e8baa881b007456b43fb803a2b1a1fbc01d15d50fc600e84ce87cb00745dc43d7803a2f0a1eac01d15e50e5e00e8c22872700745fc4391803a303a1c6c01d183d0d7600e8c30869300745d6433f803a303219ec01d18210ca600e8bb4863b0c7412c825f18890c7662c82571a590c5e4f8816f010a3e2a184d1ff0ee50c1604e812b28e108f6305823c86031064799803f1b91009e3a38749004d0a0e1ce828285df01ac2184267803a2dca031c06304cd0bae00e8b1885cb243c16ec4a319b10b66082866285874a1c07c91dd246604cc043927c8583022413c42bd803a2aa213cc02d026905760ae82b284d700745c39499175508de11b8b270de62cba11bc6f51809087e10f823684cf38cc0858f06846f310439491310e5a473a10fc6f110c61ca48dd87332265058e8918129216d0576427861b02ba251c225915c82bb115c2a44105803a212a00bc8e9005e00841e9801704ea0f7c0298585158a03143af8c43002e4dd474d805307a60f7c13a88e923c200bc01081e30a9e0744082800903ee1dcc1dc857502ba0c0400c866110da1f720aec5e50bda23ca00bc02f004250bc47491e1005e008400b8163043e1064029865704520574133826b07e905760178021011e08dc0ae818503ad099e0178021043e47840f98053002e195c0b18d3511d21064133826b86d20624216845d0ae6400c0e683f684cf23a4029865704520f4ca5a83a9023622f211bc3d309c6202c15441f3803a25420e1cf07022643720b1c01d002e23a48f0810500a61bfca4494210cae08a41b488bd03a6091a082c01d02c5018e09181111bb1005e474802f00420f4c00b806302ba041440584e3245225d40e1938b0511041600b802f26aa008200bc01d002e087c37f9489005e0084082805311d20f4c11b808f04ce0db40e881cb03ee07cc2b9858f018a4bcc4058bdd0a4a0d2417f842b04222d1413582c302221772135c01d13da278c5098a151e6e27e2133c01d002e23a404786ff29120414029823707a652d41fa83a9046b046c7094017803a1bfca44802f00420414474801682ff06240e7806b03ee15cc208411b8daa2d1200bc01700a616ec216817f023615cc2c1900303a2073c1fa8cb30959041647491e10209087e00e88e923c2058e94586ff2912041600e8419126e19548d19167056610cc225918b1e8239e2061ce7923161e548d1406391d20f4c0fb81f312c225d2030c5a7005e4d7c010402f805e018c1e8838725a100be031802f11ee018c01783cd23fe05740b18fef0aba01842d380c3191e07d4a028685076e0f7c32a808f04ce0e141ea40c380c600bc8ff8e9b03a222da030c063005e1bfc8ff81492486157427a80610e3a030c37a8105043e0dcc9d1855b16c24ff45b2421f8dea2cf45f989f705da1c1c88140c396ea2de45b18b3f0b661bdc323837b1871018637f91ff02921574442838500c21bd40828b6111622c02030cb7516c6030c584402f82ae007401786ff291213d402983cd0f8a1c7408491030d9a0802017c01d046a1bfca4483cd005e52ac10f820105ce018211ac235003a1dcc60a4235805e018c27a81e3046a16a41759002846b00741e694ab17561a145cc94890dfe157a017c06309ea4dd40178772843f00741e08ba9174214b448d925c843b00745aa417b803a2c12031c06302f6211c586817b00c608748ff81492486211c59883db12d62c9a10ec17b108e018c59742039b7a1d3a0bdc01d1632018c029815702f600741c3816509ea1c740849101275a2cea100c01d138d07fe00e8be683f300745af41e1803a30920cbc01d17c105ee03183e12426055e00e8b2a82332e8c33486671729037e1b982bc80c7018c9a280de81331c1c4f7406381be0074181809900c6522458c89c716be2c1416e827113aa2d542d481192005018e00e84f52516522437f80530e3a042488189c7022204740918f351dba018c7414109803a3bda06fc09901be04248ff81191629042608480df013247fc921814902f6055c8ff8149248602640cb85b31036041445785d31601065e0828b6482af47fc0a492430132055c0bdcb7716c20f6c4b54157a3c202648ff81490782055c2d983db295a25ac5a84157a3fe05241e0810502ad05c6138889682af0b949218c1918d21914604411982920412084c0df013226e44e49243138627342d989091035037e00e80990dea2dbc06f8b5e820b1354296841281bf4c8c296891a8133007406f8099268a2f1204cc09901be4d1400e8c2506065224296886a81bf037c2d491e1200605240828bc9177e030c5c0410581320f6c06f85a92006052491580a923c216cc4e58b7516c62c24172881b0a5a1bdc08483bd115e11f42b083051009037e58e809900f247fc0a483db16b20e4c5b140c793d21232061c52d032d02fe00e85ac813301e49218b7880f300745b8404f803a28649218a12803b007402781e9017e026403c80c704d60c5c0ab4099803a013c0f480c31472295c0ff80bf00f205c451a8b910131030e13c80bf803a013c0ff81e9017e05ec04c85c10dea)) (q (ReplayFast.packedGroup 6 0x1f42160c3d517220fea157c32103f10a9e2d18752854b0a940bd866900f10a960bd8079015a529c27e42a3a40213f213dc4630b6e09ea14cccd909bd09ee8e18697096509e62d2892113ad08d662d927d2385089e647891700e21f4a0fac5390b3907862f09370837b16949f1402391220e540114189919202b45744185956219a4573416798d62bfc3348b58825f339c5ab412d956a2bd4572410d8ee2489202bc02900ae0ed41d180550cca22fa084d16f0e9503c619381f4817714b426540a384ea0f2c05180d30552085c9f782bd00f20f1c13d8665265213f445187f126ea1dcc078812d02ae124c25b40a3817608040518434819747843ea40bb84ea0f2c33d890d055601e410b80bb02ae4f443ea40bb857a0f1c37a920911461fc49fd84b7110a1f52046c60f0c2a1b7a016c00b0402402c1c38e9b02ca0bac15e81f9096e0ddc170807902921bcc016832d216d00b62cd83c724aa229c3c581ed015202bc156867b0439002e05e80cb001606243af81850581002e06583cb00160fb41d380bd005a505c18d81d4805b04bc1a180bd0196002c2d583cb07da0ea41f083f50ee60eb41d592d1110e0234099813501ee00b408684db01764bac11a408d8016032c1e583ed0b760eb41d58343025e02f4043831b02ce073c2ff8d3908560232065c3cb00160fb41f092d1110e042438e8d2f05d64eb425b400b825e002c1a180cb110e0e1c89f84b700f20bac13381570aae0a520afd4cd2615032e352800b870e057c005884d110e02fc9d080ca82bf4efc0f9400b870e002c83681bd03a6157c32a86ff0a92057c8dc8d75053106f61c3865503c206f2108c8ed15661aec36191c6837b06f411480430269078632a8387025e221c2af81bd016a185c15981e11c5e430422590d683c3078470f8e750a760844171822f072508461eb866707c907861259075089642220dec55f1fae17bc08dcfe30496382a065c7730b7e127a005c00b0312071c0c282788017046c2dd812f026a04cc00580cb019e03e407b82790ece03a426d81e103a2505c5e086ff0a9216ac1d98aa10176129497581bd0db251940fd41bd854a06f20f0c11b026603dc005827909b61d9c09a80cf025e075c1af821108561dea005c11b025e02f409a81330196033c07c80f700361d9c07484db03c2089c108941717ba07ec1cf8bc100162d142f5854902be157c73c824b213d084626d81d10b5625c20fdc4db282e2f741cf82aa83c3046c09980f9026a3a7c15382a5019602f407b801b09b603a40978c3d0caa23842a48246823716ec09780bd010e022418d87b103a603a426d941717822f741af851f073e0bfc2b5842b10e6046c32a81e128c2157c47082b30a922e4c0df844722cd078605e831b01d2021c3d88bc10112136c5ee85bb03a6147ca0b839f05fe0d7c215811b0caa04bc439856b074e15dc00582ab055e085c09585ab05a22a8425081fb0546057e2af854921e1046e1088b4525961b62046c0bd063602243af815f017a0c6c044875f025e15dc2d5808d09b6021c3b381cf06be0784113858d09421b6c36c83cb02360ea41f641e18d4a08ec33c94610ca622f2046c0bd063602243af808d039e057ea0b839f02bd023605e80890ebe0c6c26d835f011a221c3d5408d825e02f4044875f0636136c1af81d90aee16ac32a80870ece22f421782290b1a059c2f184a105aa08ec32a808d117a04ac05e831b09b602243af80870ece15dc0978217085e519ca3080b50542057ca0b81cf0b560d7c2c684a103f6078415190c121c60ca622382b2854715dc4438299054613ac1ea839707262cb41b7866285470dc436086bb088e45b214cc32905c60cfa0f0c1e10d860a6419f41fb83f62acc1eb42998d86114c77583d683c30acc578844908a642fa0afc3a707d9023605e831b09b602243af80870ece15dc097813102be0234217946102ce505c5ee948682cf136c0b3408d817a0c6c26d80890ebe021c3b38577025e0ab414c8615282e02340b3c013039e16ac28b835e82bf08a448e412f817a034c09786ef2756021c044831b02be17942f685f305fe19440f081670ebe505c0098689246e157c2a4877323a1059e23180bd27560c6c0af84dd0e8e034c25386ef03c2163404382ff02ce17cc2f684310bb20f2c47e83ec83c3179404485710545057e0af93ab0112034c2f081e105474e0c9284299873e36020f0d3ab011204bc2f08229010e034c05e857307960aa41d783a907da059e0e385fa82bf19d42b0412f81a604d405e80d3026203dc09783cf094e1d9423180890636158437380e903c24ed424b8ee70ae6163c44d94d30392060c7c68cff06660a8c37883e1097e057c0b3820309724ab421e89828407464c8c1869122b9078605e80d3026203dc18d80e9086217b409780890dce0f3c23192bb092e15cca698f8d1955057e0f083f7098e057c26241678a560e44206833d099e057e1e38202825f02f40b3815f06360a640974565810e0c6c074927c8ac3034c24c8db9133908ee043823a803b0074a3a405b803a016a21ac01d086911a600e84688abf007449b4551803a2f922a5c01d27790b2e00e82ca8a930074a444547803a423a29fc01d173114f600e91de8a7700745fd4531803a2902294c01d149d149600e8b7e8a07007452c44eb803a30ba271c01d1841) (q (ReplayFast.packedGroup 6 0xb4e37a836d02ce0b4a15bc14d156d09fe10283df02f2029c38293ef296a33541b6827f056e1bd40b39291116e228c293888e85a74a44451878726b90ade13f8cd5079a402ca5593ef025d09fe0bc91ff02920f7ca5a836d27de3354805855d040a2d5c13f8b74854f1bdc614427f87821bd42cf874f11461fc40d48318840b402c13f8b2d040a191c805827f19aa4fbc1db8685165a107c57c4205840a402c54e427f840a05e4805855d153908168058205070a28d41b68b2f078e029c3828cba84fb009c13e420582f20f7c8058e9b07da40f41d08b2d165e2be44288669114a1e2407c82d70d16191c17486c682f305e4805815682f307cc0bc82f100f2402c10287ed056e0af2102c21d02f20f7c195817b03e60bc403c900b0dea19b41e082bd020a0a9c1cc865a83e705e405383df296a0d5c3c7417982f2402c0f94179840a0fd41698205014e4dd4805835702f23d1432a827e840b029c3ae820506ae1012102c0a70eba08120a0c14109010bc6805837b02ad03261bd837f08dd029e05380c900f1029e05380c907be2dd4a1c810c825f1abc3428b2f06ca2c22053c0a701920e14805812f05e2191c35786550dfe0c545658bd501064fbc66a91ff0d0a0edc49487b11ce90c56159864706da0c5447881510dee22347c0881312521ec422d91a3089639e218acaef079a3354a55922317490bc60f480a70192191c3578655070a402c597814d0dfe05bc16cc2371f010b0687686b321dd06a65968219160d05e62418ffd088e40b41208c00819306a40bc900b014e1bfc06481e9070a05bc16082d9029a3e2a16cc6ff1f16053c59342c1a01608da0d4c1792016029c064838500b6245437f81e902de152423792b3099505e605380c902f2402c2a4845f11461e1c37f81e9070a0db40d442b785b207e2139c82f03f106a60b785590bf21cfc7bd864b0f5d05e605380c90ee20fac80586ff03d20e140b785a306da0f8c0bc8b2d0dea202445188a70fe21e2c5b08663068e054c89e82f11eae32c465783b904b20a1413a882f14a105e680586ff03d20e140b7836d02f204bc80586ff03d20e140b7827311461e1c5938237029a2e4447d8cb1195e2c040d4834f1e7909ce9048b2682f304bc379882f029e3dd43618f568193029c1c2836d20160b0418a87710192046409782b727862a92097c17900b5046656486f514562b54576854524ba228c3c3827315b1032616083150ee2029c401838506da402c66a8fef27de0c2434280c900b6052408c8b2d16ae0f0437a859f1012228c3f88787063204bc37f92d921f23f3c0d493348233029c1c293ef00b6335416083150ee20db41dd83c108aa4f0c08c445587761bd41e082c1062a1dc405393ef19aa1a141b6900b0e9a228c3c388b70a4e1bfc39f90f90d8646aa1ddc3bb014d107e174865521d90eee1c293ef00b633541b6900b15f20f149e18b2686cb059c670417981f205e48e1934109da500a18ac0a7070a0db480583e31c5a4dd41f98a9907760d9418a841f159228849e18ac2883f1bd437f864c87ab088c8f9803d02690d4661d809085830d44160836587c650e41f942c186a238b480582c126ea2a621a8c3650d5e0d443b94365a0160d941ea8b2d19aa4fbc4c486f50aa214fc34286ff208d0d9615e80a7070a402c66a93ef1312016c4ad86ff0a9212ec2a98363820a40ea053c0a704090b2610c82e90d51029e05383f482d7095412c910c828307fc3348b2c814f050416483e320164b441cf83a3074a0f2c1b18365059e05ac053841f0d8a04cc098803912ee041404d441f826217dc0a183cf8b4a118c84b416ba0160f8c968839f06c60b3c1e586c508aa05ac20f9263079d107e96883cb02d61dc4206c167025d0f3e1e7840d1fea098c81f440d84ba0954876416b82d60d449bb416b82820b2496883cb08aa402c1f1839f06c60b3c36283650d5e1b4c099816b081a0f3e85a912f04b2401a0b5c133026200e480583e30d8a0d940b58f99013505ae80583e3296a0d943628133081a2e0c098803902020f3c0b5805b083e42cc77f927308d2313c856441f850e096454c8481029a3d721e7c1c90566087c20f83ce881b103404d825506fe49cc0e4805a881b062c20642c987c64e620a0c2c902811156368868483130a040c4864e88a306c40d28f3e889b37b40ce8dfa87232cb40a683908893176497f43178dfe0c5a0cbc14f032d111e496905e879f0f3c884910b08a644321e7c3cf223a112489443cf889a111c88f42a9879e0ab430982a888833f3473e819f1f09094e1299083048a4072129c25f04a63f7221ec43f087a39ba21fc42f0866114c21d8e568867115c22a84e4885f1104a738459088645e21d7c4f709f23f2a07fc2b3075e25cc22880fe885b10b42aa4193832630da206c37f00b50fde41f867e87cb11dc2398ea11d2e090c75843d7a21e448423a8eb4876b3364a6a43b398262fb43868c18875f25cc1d7844b0866395a1d7ce49087e451a1d6c5750f490eae2ba9332872f25d49af43958b4a514c9e042ff8a8a0bfa1c9c259208d0e46596815115d90c861be832086e31dcc7c7436fa1fa526c87a4343808a1e9a19fcc0703b90cf62078984865b053c23d42ff86f20bfa190c5b30e0e14e428242ff8e120f6437989dd198a150444542d582560822168c5b50ee2) (ReplayFast.packedGroup 6 0xc3c18d81d3010e071c2b5838700163d1409585f701423ccc1de865508a60fcc29084510c6615ec9eb913f18164c2c2a48abf23660ca41b1445383a609ac100800b070e3d1404381c70ad60c3c2fb8f33077a0fcc0e9826b0402002c1c38f45010e071c2b5830f0bee3ccc1de85210c664c2c2a49015218a090483c43f38caa0da489f8656877b2e4c0df83af0652113a187c1c7039a505c26d839f074e0fcc1de86550eda0c3c22843bd89b60ef4228c5bb09290ef61358201039a071ca0b81d3010e15ac1d38387073e0fcc4bc92e100163d145c98451095e157c3b983bd037e08441948615089d0ef626d85bd172625e437e83bd089e1524194877c88a325e426d876d0e3618f41af444fa0ea4304120901284d712dc1b6800b070e113c17382ed05c2120425780790a4a0f0437a826b11461fc43c3948304b21ce4384870b069232fc260426b801609aa227c38700163d1422783870dfe15247fb444f870e002c08242b388c20aca226c44f0565020604082b2889712f415944478a9a0aca221c537056510fe29a82b2887b110c159443b88760aca21bc43705650ebe22982b281fb0ebc07e438b8a5a0e2a0c4c8c9031110ce228844c872f153c1cb433d9e660cf2217c1c5103908f6367823c88471dac3b0441f8c1e18121bfc543056509ce03693dc8213002c29880790c8e0dfc13982bd03f21bcc2a2859b0212199c202d1e1043909ce005853100f20dfc323827287b30804909817481bf0f6438491e51a36037a0d1c1a30ab6159c3a780df11390ffe77984f909ee3e9a1d7c3af1f8614048dd429f9f463bcc27d90d0844f09d41e583df077103f67db918309f6463203fc07f056503461ff86af00b6118c97491e11fde03448ff80410b4e0f3492181e300120f3c09f8555122e0a7c11380fd18363c449c193e2871725ac27786f30b360e2c420938487ff4d14521433387922922197c171095d0a3e1e28333065e1bc410b874f25f60a3a160c38702f60874195941d00f108461088ab305822acc35b86bd21ed06260c48b9e87f703fc25486dc87ab18cc1a8c2dd086107760338350837707740dd805a877f004400c8090877b148c28e43bb85ba5352001c6bb00050edea3088bc874311dc675439985ba15521b2c13f06b312c41abc65501fd0d3e2748ac2868f021c96743458c2a4a92198c1cf066a1522107c14d029e2e1204cc0991389009e33b820f004e5252145cea305163a641438ec285170a14145901e85b717e42ac86ff02de152400e8f7a8107020c159427f84fe0aca046c08d270509de1eb8eb108e63aca0b8c17b03f205c417583df296a484c1b6853127da01e20b8c17b201612dc03c82df03f20f142cd83770de64f0c0b882770a6107ce80582db05d607cc198820085b705ec1388157020a0b6c03c834527de2fa410e4345877a080405887250fc6229419dd32303f10cc60bd80b1079a014c08294ab0a620b9c03e8e951bfe1ddc45640b1815248ac058432b93ea0baa0d1c3d903450c561be85390e0e16cc19842f387b20bca187c65706d109e61bf93c2846b09e4460823528050bce1bc870913ba2d34446855b22550b5e2c08ca11381065e64f8adf015a2e5200ec01d08ba11bc0a984ca803b00740cb83fa855f1b0c8e642a7820205ec00587d482ff0dec0ff40af8c8e0dec85940a3879651ac44d860b054d00b615e913d03f1002e0bf82bd02fe00b40ab854707960efc00584af25161fcc1338079096e037ca2d400b80160804016815706f60b5c1758885014612dc10e82f3015e0aba16bc00b005a0b5c25b83850402191c357815706f6195488f82f989920aca16bc2b50016080432382ed045e049c13383e106761abc01685bf28aa415c6c892650a92416a016c2d705020e1c9e8888705d612dc117802d095e0c3c13383e10b7e515417c402d801608049e882eb05c2221c01684b6861f4f441758887024e12da17cc3e10eda16fc257837707fe01e20bfc00b11d20b5c1e58017005e05949ef91f500a60e1c01080c50aea03a43af801b0a5e07540bf80650dc60be4970943485af0b5c005820085af0b5c16542f1a7160a0a16bc3cb1fa24a2c912826705d60b8425b826f8e1227f206fc70907b21d0c1b982f323ca1fdc06f84230eae0d14175826f28450b4e1e4830e82330464596402d870e27d401691011b1102c6058821c856f09d40bc42a7988e241213fc42f087e10cc21e8e54840b0f7c1f983a102f3029c1ef80f91aae4d020b3c1a51bd504be2f28ed8814f05e40538e9b025e081480583d5207a1bfc08c837b0352402208cc6f5054d029e053835720da0db40bc812f04fe0814053870502322a6458486f5169e149c2eb8771160d0466178820505a61bd41c2812f04fe402c02d816716ae0adc08c4167840a0b4c37a836d02f2029c38287710bae149c3e4858f02cd0b4e102900b02f204bc1ea80a706b20e1413f821905a62dd43b88f9d02de06747a6416782f20e140b342d3870a05e402d8a930b4a059e3b893cf142d04be178900b040a0b4c0978e9b0c8e0dec58482e904321832097c2d30c8e1abc80582d70d0a2c24097816705d23ff487642d785ae029a169c2d305e305e405380f90b6e4d04974831f0e050b4e05382d31d360b5e1ab906c85a708141bd80a70e0a081416986af0d0a1bd48058167131d))))) (q (q (q (ReplayFast.packedGroup 6 0x4a14113886d0b0a4fac28d446180c2047409182e700fa0404230820d08f6504ca1286551246372a23dc04125d24b5a106c1290222048c6e9820d01fa0b9c1fa876f022201f423d420d8252044423e80fd041a3c2c1248ef888fb04a408881231ba51186030811105ce01f400c800d08c205cc1c39427207a195423dcf1326b63c32230c06100fa019403681db070e478a030c2e70202018222dcc730045116675c8ec701d63b121f9d4cd043d01f603e82e685c30b8417542e780160b9c0bd407d8202153c03e802f805e008203ec129023a044403e81d3207a19542a7810103a60fd4010876f03920fcc77889231e3d0fce93a8eb31d8e3a4403283f31d7e10dc2808eb91d9a04bc95243f3886253343988eca80fb04a4088812307e61dc403e8dc51ba61b7c1edd02b07f501f66e9807d07b50fce09481230caa248c73143db8202003c9988dc52046480c2d2867b27c50f1672786911cb90dee72d86911cd10dd677a82c0866716dc199927d257d0cce2db870325464af2151c31f05450cc6385870717fd0cb619682210652389a196d4c31c55022e0d58ff101160cb46ff408b83563fc40458fed0876001a045c00703563fc419483af1fd6022c7f9432d8442001a17bc1a500b50a8e4878366835706ac7f982a31bfe1e4c00342a383563fcc00384cd179a3fac7f69317063e3fdc3918ff883570a8c6ff81ab1fda001c3488cd71fd50a8e00381ab0f2a3fb2118c7cd046106ae0d58dff05ee001a0d5cccb054625ec03581ab07aa17347fd41ab854647f4035854f03550a8e00382a31bfe0bde02393631fd50a8e31985592616074c1988ff684df1f3c97f426d84f2008a10ccc1b1181071e73184771b95055601189cb1382269419689b6821b39fc05b80ab0fe902a60bd8023096e0f141ba9338814707f4551407d8ee24bfc34f895e80472d8c0aa89c301522c04173807d16c2028c5ae853303f21dc40aa89c300460f6a051c07d16c202a40518a3d02aa270c0fc810d1fde071a086c1f905a22c040aa89c303f22d44070941d0aba2c5203ec0a9160205544e182e7014628f403e8647249e025471740a982aa270c0fc810d16c20bb43238b6301522c541ef82751d36086455281e323fe47845a8859f0cce130c9be82371a4a4dba10cc1551386028c0fe8a3c815304345b08b63014628f40aa89c30152071e0fe8aa4815305544e181f924863fbc8f08b650152237c5a8410d83f21dc41e5815513864a2c5e9810d16ca0f7413640a382aa270c0fc80a316c21dc410c928b26ea071c5b2826d962a2cdc170826e843307e40518b61124605544e180810ee22c0410c8407281e0e1c59b83a706ee0ccc89a421996c605544e182e703f22c9c10c837b04da1f643f087ef046e4adc17b8b51015202b42d292291549028e0518b010c8e05544e182ed03f22d8c5c88669164e211c55282f90545028e323815513860bb435781f907960fcc3b78b6501462c5409387f3166d028e9e882370dfe028c87843f383f24dd40e38b15166e08bc0938b650b720f84a139455046e1bfc85343db922a2d420aac1df16c20f6c59383f302aa2c021f9c1f90872077c5b282b7162a2d84171868f07b608dc37f864721e23c3c87f43db87e60f6c0ef81f9090a200c3b784d70c6e08142038685081a08e458a8b37045e42921f9cb6307e62a945b283db1602077c5b088510f76228c58a878727a2029c51e8b370e12111c50e43f383be2d841ed8b0105d24fbc5a8866b16c61a749f243db87b60adc58a43db83be2d840fc843920162d940938b3683bf07e489f8b6503be2c0415b877117a62c541ee8b37045e1c2469790a90cae0da449190a083bf07e481e913f16ca077c1ed8205080e2c542b78b3687b71dc40fc41df83f21dc41b681f9040a2c542eb8527164e44fc5b1827116ca0f6c0fc86f508fa2d7416893cf16a2169c0ef8aa485b3248c39e42bb8c72328a122c79526c6194c8128635048a42120f5c3c7078a2a620e3c3cb1fa103f61c381d308b2195416194a901fa071c6398b26838f1bfc11b91b881fb0d8c22c8655058652a41c381cd03a61bfc8ff80fd154a1bdc63991b881fb116432a82c329520e1c0e686ff05b20e1c11b836308b2195407e82c329520e1c0e981c70dfe2b4c1c281eb1dae43c401c83f3239e1f7c32b822905750fce38283968587074c1b1838708b203f456985b50caa0e1449182c3092a195c39092e91e8e04641f942c383a64d9c1b140fd86c6074c97481d306c60b0c49180fc85872b4c5db40fd86c6200c22d84590caa071c1c281d301fa0b0c42191a51e8e0ca48b442c3908646ea07ec087087e03f487191bb121e49f43858707212a46dc16182b91761116e22c865506c6071c0e9802108b61dbc5db843f124603f4871890f29c2206222ed4a91391116e0e985d706c511661b181d32849115e4e089431385080e491820288ab115422b9157134e466222bc43b0d22458222ad18522960ca48be4453979a10dc8ab43a9a4fa0ea21f9d1a322ce0ca48dc43a981e648ca145c563062610ec14542f187520e741784363870a09ae0e9800b070e3d1413586ff0a92248c1b191b9041a0fca1b1cc73087e138a187d0cd2106090480e426b84d60804187831b06c64c62228c6ff0a9230d415dc2bb12b90fce81d9099048243a21b1c26b0402) (ReplayFast.packedGroup 6 0x1bfc96881c31c664374032811f25e63ab207dc5310152014c1e687c5010204040ab826700f21bd40d184b7097603ec17086ff21ba38cc3fc81131e0d032e04082e7070a152437f826b1c65014e065830302e20b9c0828081086a014c2a486ff07c238cc13594b4820b05c415e800b05ce032c18184af020a0a920b8c17100b6118c0eb85bb0596350c065830302ea1f1c91585a912521dfa065c15702e204040ed80cb0a060f7c16083d88197076c0b880cb0a52055c03c84af041202a415e40cb82e2076c02d81010195076e0ab8079095e002c1ba82bd031608240bd418b870e0caa0b8c4af03fa0af403c81712016055c1e082ed1722191c0bd8c69080905c60fe82bd00f204040b880210336152c25b85390e160de405481570a0a0f0437a855b042505c6257818b02e221820c5c19b095e04040ab843500f20f040c584b7175e1a2c1768b91268e05ec065821c831701e40ab8215004505ce2d284630b6e17a417e85f68297105c07f413d857e112c4e44117a01600b42a792e9022e062c1c281db02963134a0985a7002e0f342be4117805a153c0c5936725d20e5c9908461014e134408b80fd065a0574a688a05004a08841948e030482385a08bc5bb005a153c0c580a720160d1c60e81db029602240b9813d07ba100205dc31308f22bfa016c11701fa062c1ee80bb0402402c02982bd001601e40bd81570b4602c440488a70f1600b208bd00b0a921bfc1d2820105ce0e141ee818b1c6607542a486ff04020b9c00583ed03de045c75643a580160e141ea85bb03163cc462487f303aa1bfc2a483a5052e1444284813506624d2431143d583160e140ed4373a952046205dc087014e02ec3f94317844210ec1948e4285b3445c66b9106855f1284157427980b60b6418b89c902a60f1c1b9827914210dce21c8200862f27244e08b8d114e1e2c3338153078e16840f48201136e038434280b31db607b43b7890685b3054c89f89cc82a70c5c0c089c9040240f41c3836d05b227042d089bd1376054c011431785b20f1c02d89bd0e120f5216cc181139208043b881e9080e0c5c164c385207906061e389c10cce317c452878903020b2434789c1078e317c451878706e626e44de83df0e12484c1bb82d900b50dce4de89bb29521c2437a83730e710b2634789c10b4226e480589bb29520df402d8385110a0b244db437d86fa132a279ce5f230212843c9918f266213c60228134848b397c8c084a11b721e4c8c7860f0489054e0a9891089df1cec4d544eb941226cc05989da89b705ec059821c899308740bd86f5156d12ee0f984b687ff0ffc19480eb21ad0ffe85e83af2181005e423801687a31b645ab40bb873e100200ec5490aa6007425d80bb12490cbe379802285e71dbc6af423f89a208fa027c20123fe211c0a4805b009e270c4e586f305e6402c4de404f8402490c5088a0b108e016c2a2859904024d144e491ff0292013c37986670e96228c420894309e10b0610080a981520cbc00582c0865f02a41e8805b004601e480584b7065e1f1413386f305fe0674179432f895e05c6084817081533bd48f0832f0a620f443e28267201602a403c429f87fe0a7a131c4c909b506162d29028800b01ac09584a909321b641088b5709d6098c8aa83af22be0c7c002809105861cac0c24263825601ac26690d909322d5c04882c304c60612275d1650f6e467a272c4e509d64624348919e89d7133421b917a89cb45948a48bcd22a9112e17c844b16ad138e65384f2855f0abc8ad439d873a49c2208c6f50821105601b841489bb13748a88e45087a450a26ec4dd089a1e748bb44dd9ca6269c73044db89b6455203fc50d25ed01f603f807d1c55136e8bd879d1cc9133e7df81a51cc9132e22386f518f9132626486910f2a392a264d149008e3962187c44f0d220c3a263cfc1034a39b2262cdc708ee3962261cde9179a378a260c4c30982011c2668e3e8987442471d8953223d130671b8793221912f603d80ff0a26069425ccfbd008e3eba253c94322a508662d2821913ae1b240f0800d08621f4a250c4a10d221e5472844a19cbe011c8a74331866245f4734879d22ad127e26689531cd101d61f1890f00ea3caa24bd19f008e39d224ac4cd12a639920dcc5b50f5606e499043d782ba07c413f43a1808e08848af437b83763bb40ae43318662452c3ca8e4c8663011c1bd42778de60bca0d8c3310dd506161eb83a104ed04b60968a990cd606120b3c167036206746fc416782ce3cea180c14f02a22a72107c1b11e8e3ccc473819b041e112c09a8084841f3d1c20784170c3a001c7328301051a0cf41078a98838f071c73a4493a37a1e4c8ce447d90fe3d8a23dc47b22c646740238e7288f711ec8ad82211ca111ee194844d1cd911867998f4702690cb619694c085b3111c16c4321a23e442421b9112862b0c840ce831483471c2437a83c103450f5696e8022816302b405882bc85e71514179401d8dfe00740b78f7a855f39b43ce91808527149c9d4421b803e0044472420d80e20f520ebc1d70a610826056812283af0a4c02d41298d820aba091c27105be247a08ed2510f064a9409a407d822204a46e94061841a11840308129023a048c173807d020216dca1292e9043619544918ec719f60c1496b902304120384a3e8c5903ae06641ef83870796)) (q (ReplayFast.packedGroup 6 0x2a11ac235001502de05b800a865b108c005432b89ae002a18cd2bd00150c4e1e7800a860f112400542fd872e002a17dd3cf00150bd660e800a85d70e5400542e7875a002a171d36700150b861d5800a84f709ec00542db91ba002a165cad300150b1e46c800a858b490c00542c187de002a15ec5c300150a9e364800a854b509400542958fa6002a147d1c3001509c69e0800a84db4d1400541218242002a135c8030015099e48a800a84731f44005422f8872002a10ed1ff00150866a01800a842f1e840054215908e002a109d35f001506860d0800a84133f6c00542019fde002a0ffd34f001507e69c9800a83e7498c00541efa466002a0f6d287001507a6242800a83c7494c00541e18fea002a0edc5b50015070e2e5800a8347153c005418b8b6e002a0c1c76b001505fe2dc800a82f71dc400541758ede002a0b9c5d7001505c62ea800a82cb174400541638b9e002a0abc5cd001505462d3800a829b1694005414180164f040a0832901d604b48bc414188c2450c1d7812d228d04f61949106825b002c2eb925925bd04a61b7812917b6469a093c2212369041e08a806b020d048e005846302e603ea08ac00b020a494c083812b0229047600580090b6e169407c82f507f1045693e940281f7002c2d287f5093602a49da40df8016016c07d80df02690426974800a820f002c2d292510256470a07dc00b00b6169407d8173023903ee02d80fb020b002c2d292bb238604ac08e40fb8016016c2d280e90b6e4944231812b096613b438140e980b6002c2d2817324a1037e2d292870016016c0b9855481ab035406f8e6b099a39ea06fc953008e469206ad1691c9e1e4c8ac40d1979a111473540cf8016118c2d285b7043208d462d8c1b03c252e2064c0a901fd03164eb800a817f002c8ff8381010902be09681fd10e1005e4058016813b4e7c00540799f5a3ed421b8fbc80a722dc005401d889604f44e040178f7a002a00ac00b07a609d40f191ff1fde0f7c9ba80c501aa014c08a801729024ac400a84a5003a20341b582fb09c1005e005855d07a6478413a805311c23fbc06a8e9b2726005c06891ff03c63d0c1a98853046e318a029c00b1d364e4c00b8388803b002c9c980170b4e078c2da882300121632005c0cf00f20074257817b00a60af41e1826d0015014e00e805304024fbc29f809d0d0a05ec057855f21d902be00e82e9095d002e057805304024fbc02d801d0016484c0b283e106124dea005c053003a02bc10093ef00b6002c342853f079a027437f854921f24724a558392815f007406480bf003a1dcc057841d095e032423786f5013a037c175864705c64e4206fc0af00a6016c23f820081930324057805b00a60074257820120160dc4323847f08ca075c04e801d095e041c28140c9815e007425783df07c20f742818a47024e1192057c01d1156002c0bd80af07be014c10080a7057a002c04e801d095e032426a81ff02822144452878905d2191c1bb86c721da42cc34581e1058a0d8c0998c99058e100a064c2bd0016027400e8ea9095d02be15e80af05d6002c04e801d095e0b8c0648413090208bc323841120ae43c4380823881930bac005801d095e027406f836301923aa40ff40df803a037c25740af85d60af4005801d095e0e1417180af01bf191c02982eb0016007425782e304020274859817f0cd2032450f90ed03c208ea057c09d003a12bc0578480819f007408484ae8193007425780530402231c091409d803a1952016c09326ad007689f8079005a032404e821d003a12dc13380df00f2014c100889d114647943c38869097e03ec29880e9019d037e00e8079005a0f1c13384b702ae037ca2d40cf868e0ce40798670813b11b400e8079019e228c3c3809d001603ec02d409d819e229c3c5889d003a01e401685a3078e04144938149013a099c25b80df02ad041623684da813b00741e480cf11461e1c236802d03d201e4029820101f6016c1c39213074e0cfc31d81c9026604d404e94f081f7099c07d84b6819f01e401680c9865e117a016c01d00f2014c10082bd27de099c0168105065e0874064859f27ca1d2c0bd8665019e50a46874105803a12dc4518787005a099c03c80fb86f21c2464e8022819312dc0d18156805b0af4133801d00a608049f7807900b600b40ab84b70782037c44e833a805b002c2e2401da01644fc0298201014e0bac29e80c901f60af40ab801d020a01e40a6805b005a516425f414d829a1322082c53d06ba0d24314838c803b03ec082801d07ba014c10080a7070a0d1c1f6839f02a203cc33881830801054609886e10801041607d802d05b503ee0f980c9a27e402c133800b00a608043f6805b0a920f740649215014e0bac03c821d02ae197c2cf9221078212fc45187f110821e1c0ab802302a2192431f831909a6190c10b8c3d08a1032e36f813307b604d2013c4630b76009a058c8a1001a1e9a054c03f09e1014e05482bd03fa14c415380b100a6062c0ab807924121bd4451840b1149014e05482bd054e0f0c05881fd0a620b9c080827100a60f241ec838700f20e9c2d1828f029207b43df81f880a702a4153827100a644fc29e82bd0162099c3a181fd0a620b9c0ab80cb070a01e42d186f5060e1bfc0b140cb80f212dc2d18294815304041e68081015203ec17380cb0a92) (q (ReplayFast.packedGroup 6 0xb623984cd21d900160028325026601ac0e184b30262028401c801b1816000c01680e301ee016c0d181cf039210c40a394d317ba17841cf80d881ef0c94099806b026200e40cd8090805b0014192813300d60c7c98d81f6800b00b4002865508c2000c0a24005805a055c00480050962103402a40bd8326016a002c0bd005a03cc07b8157000600242c38821041a084c17282110bc22d5c0ec80110732106c0fb80e3026a00140e98f9b07ca2e0a0fbc1c302ae0c24a7481f683b3055c004858701ee0eea05ec0f70386055c00480bd0b06161c09f83b5095902f6776802d02ae000c00480bd09ce12c432a8145881a139205eceed01e603dc09a8041003607941ac402d81e603dc0ab800300121d9c05e801b019200b47768364805b000c07b80c9017a00b4079801b0ece055c004814503b205f41cc835683b307ec2aa41458006032405e87670386055c00481a303aa10640ec839d0caa084407f890f096220840a280d50ed20dac0d841d98caa04d4150829b02ae002407f84b1028a0fa41dc40c982560ab414191cb03a6485205ec011141900b607b876701e6055c004801b028612c49898655067a03fa001c00302f6076405e926f005a024c41c931301fd02f60bd8003005a070c0498655107202f493d80ff0c2a0fda05ec003005a05ec04988390caa1a140ff80c9056e00f44ef80bd061e06fa064c17b000600b404981d910720322001c17b0005090e1288243099a1a448c54243a2962f348b3423fa17a43045e690ba8407080c7b94229979a3eba088cdf31bde13346fb40f99cf2127c7264003881e000a05ec2c9057d000e49180bd02221a14001832502ea0adc6ac4003817a00b40e1883f022219fc30b81d901fe024c07c80030452016a001c111017a00b40ec80ff025603e407b8243038620fc342867f0c2e07e4140810102ea356412582a9047e3dfc7aa8e8d1eca000c7b6424ba63603fa121c0bd005a070c41f81110d0a19fc30b81d901fe3ef412580f70486016c0d3819d223e1ec47b94243805a073c121424b800e03fc098824b007228045c142c9979a133497a900c857f001c12c823ba19210dc85e422983a608ec45e4111817a0afc1929259003a0b241148f152952272408890bc8453008c4a1822885933c7c8a980231286270408890d6857f007405e802d0caa03fc0328095282631d477881a3005e074c003849d066a09441b9830d1ee6454c4e8834e84a3468c229917c84971dd486b4243a6a60764049802d03a60f2c15b921504760e9c65583b6817b024c05e8684845352a45ab421380e20d4205ec02d02ae199400480bd00aa08a41098132847f0e4415f88e6845303dc1a84213884201ac177806701220b7407740bd884202f41778067012902f600e8655005a02f40d1840f00b6248c25e8e62817b00740ba8655005a070c487843100e24ac434b84b30cba19fc30b86e4805b05ec05e8655081e05740168094817b084c0bd86550d0a05d420782b70d2e062c0f7815d005a03dc095815d05c6024405e803d0779084e0bd840f0caa03aa016c15d01d600b403580930861080e7b584371ec107fe054926e83b31b5432a41798daa486a0a0c6d502e5045e2ec81fe81d70504101408989ba0c5c26e80891c8e1a4472a40b7a3fa297c099408f8c5e0a52044c4dd0f2a011c8a2406983460422033c9230346019c17081d9005a02dc17181db01fa022408b808f037200f4034883306720072034c0fd03e5019e0ec80fd0346076c033806b00d20d7c08b857302c603ac0bc845b230503ae109822901d60944837422984a24202109d10701d644520ecc03f03b218749c141d983b6068c04481d919ae084c80e901b04e22b6c39790208427076c0d1808903b2102407e8213222a0b641388adb0e5e4462109ccd703b6068c04481d9007e084c04780690486420a109c73503b6068c04481d919ae460c1388adb0e6246120ecc03f1e8105e60bc8654839b1b0c36091b481770ab405d41798a4218c40ed818306b505060bc83af028105e60bc843b0652451a0bcc17922a50706884911f01d644720bcc9a722f105061018b7d01d6450a096ce4b049641da016c1a302e6084c0a6802d042604b40a081a302ba068c17181db025a070428e82fd0c7a0734109814d06720b2c08b865720221c6a096c12d034605cc109814d02f61272096c17901fa068c0ec8213029a26040b9802d045211540968733040508a628c821e82f3084c0a6840f034605cc109814d02ba00b636a802c8283012466d413d83160222096c2c9025a10ec09e412da212269c88940c18c7a0fca05ec90f10f208fa04fc3ff21c50226096827101fa0224043833907ea05d4171809f01261a142189215056e02f43af86970636534c0f7812b05e1027e17080fd07ea05d419c812d0112027c1449215056e0b54060839d09663c442b28228813f09c417a80fd03e60ce40968089010e050416a80e3065e027c08b81ef07ea05d40bc93251e22358c37d821e828311840988005095208445ab871318e611e2096c14104e2118409682028593445488e869122150506138814108762df44d38461025a454a005c2c9001506160c2800a837b06f400542f385e6002a0dcc1b900150436086800a8437086c005426f84de002a199c33300150ce681e800a865f0ea400542d185a2) (ReplayFast.packedGroup 6 0x4ba069c255202503368868bcd220d032e01a83390caa00d401687f307ba029c1cf80cd0196021c0e48400819b0fd40ba87f3034611840549383025e0a5c0e486e10269032e0d1808d81fe243c127405f826603fc06584a900061b6201ac03508c2074c09981a3070e0e14026817b02a60fea026c4610266068c32a80ff00e212a421881e9012618f401281b101a900d60e981350266034c0668387070a088c01a8491266221949c180250bc232540268119048d01360bd808c806b074c09a80cd01a60e1c11181a306562edc1c2802d006a010e0bd8266806b195407f80d5121e06c4a54844e805b102401a81bd00be068c01a802d099a1a44204804309ca03fc86681d3026d010e02f81a3006a00b40238691081204a40768135009a1b045ab813903a2378c06c840901ca010ca68895728ce194c0a28331070618bc274832d0765036609c81d10d2200d40d1802d00be03b4023840901b22bfc082815f24fd04e601a81a3005a017c07681290812013409bc6c106722d5a094c10b01db074c0f9405f834600d401684cd0d2211cc4a1918903be1952016c4cd081202dc4878347037a49f421886d9042217b42f08b570bbe00b42398943213a2ef48e34035899a011c2048009034604043328055025211b40a6819f026a04cc01a80b7121e01c493e8431096238bc70f85f71cee188431e82b902861aec06a811107e20d0402f8231106900d60cf8135025211b402386910812066c076833102f2378c01a860709d2204491c8137039637c409c815b06060c441158e04826f378c099813508da066c0ea8e3900da0f9c09b85f682f3067c20480ed066204a4023869103a238e420480ff0c16099c0bc8727028903b60cf840901fe04a409a80d301da099a0cfc1290812041e0d181068253000c26680470812068c0948e7d02a702dc25041298006068c094815305de0a440494153899a1a448c741298006068c05b889b060d04160998025021611cc08280ff095206f41e841058d22068c08280b709e5048e0a88170820b05ec32a404d809a1a440238e28809b389c3ca90ba804b1abc02680250caa042c35e86c1042238bc3ca933f21990096026924f042204cc25480ff1b72493c108804d02663b8c012404d820a048c026924f09ca0844035927d0252055c004897e8247054c082cf47024604120b3c1230aa9054e927821102a61b0435e8d2d218204a4695869102ae067c86641538dfe493c00481670d7e08dc0a9419f80d625fc93e4167842203dc691806b24fa04a40ab897e82a743c436091a2825b06dc89d410b825a042c0e08262825b042c0968e591cca2f3473a412d825a1e4c3ca9188825b467c222917a824f27344e581531349044e20f81ba8217042c0938495092d042e0938113021604b473283291ce2055c740412d824e044c085844d008e46540ab91ae822731740238d868217049c0f68409037a0134106810b1cca375c089812c821701340f6820d024e011c7908409037a042c096c13308ad049e026816703b2067c09680c5037a01140da9331024d06d60de8463029a33640e6419f9b4e3584307839a825b07640b3819f22aa45941d08781036a243c09690c2836b068c0da805a833f07c40ec8167085607dc41c8eed038621fc7be819f1f8d07de43f8127824e467a0ecc1671c9639d40e0c60f082e183c53080c482cf070472581671ce20ebc732416783b2144c0fb8eed02ce070a0fbc1d90a0e3174026831283b3317402681cd03e107063c981c103fe07dc0f8804d03b107de0fb87930a26133a0ffc793006646520fbc03303ee36e412f903683ef1e4c02681c31b0e07dc0fdc507062507de02681c303b3361c0e6c0c5062601149c185e50bc222e426f41c380b6068c0f841c18f2645520dacfb1034a392a0d7c11f1381045603581148327064c5e684cd1ebd064e7b686911ec9051e2618de481a3034472e879322fd05161e280470f2a453207bc23b21ad03be37f81190485039e2228bcd1bc903966dc861101fd03667148e59050e381204fd18f0f26397a029c18b00a609c4230405980b2027c72f843b1cd9027e110843d230101668ce8e730f2a461a029c2a50caa014c0ae813d088e037a029c0eb02ba014c152809f21aa3c748c9812b095205cc175919700061ae402c409f82ba014c152809f01b204ac0b982eb01c9036679384cd1e2d014e06c805281cb000c0e6805881b30e3c06c80eb00d604f48e5405380a608b406c83bc80b311e45ab405381ce016407780f7027a037c0a28329087641bc02980e5036a3d3a072c03b1446039483081af1f3d051607b813d01be41c44d3907f00a605147a8803b1446039483181af1f4105160da80de81ef03dc838844d1c3503de19482211c2d03be099813d01de12d202cc0e701c603dc8438133054a19548a8813d1766001c01b820b0c8201dc4878101028a3a743498f710122277c7dd8039056a04e402c8458828b07040a28fbb0a323cb20a2c13d034e037a07bc0e301ce040407b84cd026604f406c9095013e2ecc81a80371aca2ecc81a820b0c8201ac74e86931ef202444ef8fc300720ad409c80591da103de07180e720e604cc03b90bf027a03dc8ae8bb3251103de09e84b524d200e443c40e381d603661528654813f027c26690be81433ecc3488fc080f701ec61587930881)))) (q (q (ReplayFast.packedGroup 6 0xc400e806707963a6c9e8888504ea238443980fd176e195406a92a901320bb40d8406181c604f4030806701fa0fd40ba802f0212049a030c10900c203aa077c68505ae1034764406180ce038c09e80fd07ea00840ba802f28fa03841e587f30e3a018447a829f23fa49ca075c06701c604f407e83f5004200c4001828901d610fc2068ed281d7019c071813d01fa0fd40108175005e02b40c481eb032e0e2c3d9823281c701a413f80e30212019c0f840e380d2057206bcdc50ac626da034c0310ca9019e018865501ae01a406b80670842068c075406980d23d1a06bc0ef01ae0e1c07180b5070a068c17186ff037204144f88246820b068c02940ef81ae0e1c1c2806101de248c9c840ef81ae0e1c11b40e38346057206bc1a30212068c1bd40cd8dea0f0418a40ad89d6033464f80ad15cd03362758c9f1739030e26c85548183155402940bb8bde382a05bc66f10ea1c62047c59f0b32283a02fc25301ad00c6047805f01861abc0b980b70586022413f86d5024237140be8030816f017c04780cd0d5e02ec16180b6817705cc52f925903dd02de066805f02ba04240f8403180a60a2c018408f80be014c04780c3019a02dc010843f0176057406082ee8177078c8fe863308f6194c0018611017502de071808f81de023c02f80cd016e20ec08940b784fe00fc20d8619016e087a047c0ef00be023c029803f1b6e0a3a047c05f01de09fc047934281df017c08480cd03e1038e02f80e281b305ec36e40c380be036406180eb02123cca061c0c300724cc4077814d02822f7c0b240ef818600e40668053005e037418283328187033406c80ef04fe030c0b940ef81120d0c13f40d9819a014c017810900a6037421888a10bc211ac0ae830500720cca066c1a3054902de09782db1911017e077817b05ce03340d180b714be017c01780431142037408180d9024d03be0d180cd02f6243c05b848281b3062c7cb869b0c7a337a066c04302f602dc066887f055d033605b805f01fe105c20783fd1dda3ccc08580d901de2f343c980cd098a2702077c10b01de071c0d78dca81df04943ca89c108ee3b0206cc0b701fe36e40d1805f005e001c06c8e632346274476392c7051a27c41588a9881b302dc0d180ef088a39a439180d9013d03be05b81a322fa1c8c12280d981b20312061d2590185017e02f80b783a60ce202fc0430346118402f80b702f60aba073d181231e13348a740d78af23812006c14d039a0d2c9da8107002200341da40d18f2a094a064ce510f2645aa061c4630316259c14a4079834e1302039cfc1099a3f32028c07900e601447d540a181423ee2039c4cd0d223eda028c22900f1012614a828f00563b8c1b0403d80123362015c03d00e603440ed818f031a0124015815100120b1c0288d0e8057035c01e886701a201cc0768513031e063402480e7034636e406480ef0186144c6dc82f905a60e44107817b0dbe053463384870056143a077cdb901860be4521817b0dbe4ed481586dd0196040a06bc0d1034603b404180811321030e169808480933bb42178427009217c406b80c28193398c00386e504ba0d5406440e7828e039c7b687951ee503462aa800b801600f403980ef01da219c0e580d1057636e419c82d31b8a0412068c00900e6061c01e848f1e66062c028400b807a034414a800a80a30114244938300a217942c540c3a76a0612005c0ed0aaa072c039803d01a2219c799840f07fa3cbc49180c30016044408c801d258e1ac208ac18b095903be0e2855481cf051c07387931ed503464ca901903e209a410c8fdf029a189a062c0d1234a39ec3ca918c80e701cc01e80ef01890446076803d10ce36e41008105085e0cd2077c0ef03464c0a083c487081d041637f89f108ba030a077c073007a0664062c419276a0312039c0ed007a219c6dc848f008a3ccc4328489270617840048073032a072c2388dfc80e74e0c6dc81a30a1e0ec41d1868300a20cdc0398389118503b601e8867026a01149c185e51fbe3ccc099800900da0144189403d807a03b2046c08d037d00f60e48107262200f407780390f520774289850b01ee024c02d8879036604140468c3d0069041e0e493110072078a082c1bf12722e0a046c08d061e13345e6900c81ef064c10140efa4f603b607f85130f2203fc289890f1c25034e08884b912a61e4c7d640cd979a047c6e340cb8d3e003a04fc0cd013e032c3ca8e7c819b469c8c084451cd9032e5e6809e819338ec71c8bcd1c7d00d601a83208153453c5e6916a8127024c07b409b826604c40358ad0812708fc34884cd2199023612c830e810f19743434035819a1a442669116805b00d419c8655019600d40468087005a36e495285e1266e22f2016c035067202340e48035005a068c049809b02561264054823f09ca1b045ab84771d7a2f3475b40a9834600b401a808d0392024c04d8087121e0bbc2f080c91f3622f204dc1a3005a00d4065808d0392024c0438107013649f4002826e8137040411f84e50d82026c50180ee81371c740d88f1922d211a48a64093815204c4055809b012604540b5823e8127000c04982e705de0c62054c12b0152000c491916a815304540f0823f019a160c233831b29a6518449180d2811b00d401681a3011a00d406581330152178464a8e12815302a49c140d98306) (q (ReplayFast.packedGroup 6 0x13347c2402d802600ec035802d026100ee00280c1000a004c00081db024600ec026823900b501360298005033a01347b7403b83b600140258013000208e402d819d034e00ea026c9af263500ee029805700ca01643488f770076013202cd31b1ed1015e8ee82fa809b076c0918053000a3ddc89389af0f31012e0098027006f00dc0ed82391e8d00de0068052804f001404a8013802600140138643013e00dc73684cd1ca2012c02d8eed0865012e6328643009a027a01bc0050c8600244a9879322b636540258005006d01360028009009707ec2aa4027804e39b473e804b0c66002c026404b804e39f430180271cfa012c73680571cbe21fc728810b08e60164254810f0266270202cc0271cfa1b6c32a40578842013643f84a08097009c73e801318ca39b4004804b0942183c02b404b80260534002804a8067002c02d40278066469c0138047801621fa013c013055e1954002807f1b2a009c263805a8067004c0008033009a0014157807f0caa011c6b582f7004f18cc0a681bd08c61b3c0138966809b1e5400980090c1e21fc0268d7b00af001414a83130caa030c2c4404d800a21fc0a6804b80fe05c2019c047000a0324019803780b63bb403d4033802600142aa8daf013e00240fd401380b211ec00980370066469c1108e7c806700cc1d78e6c806f016423d8013092639ca009c01303b6058c0a6887e8027085c05840019f82099c0b980011bf61e4c0238fcd10fe3eca000c00500b60134035831f1e8e3ecc039804b11421e8c7d48f9d00ae0404000802d1d2500063048037031611d414283f1106e48d43cd8415000202e40a7809700263cfa02bc005012901367dc80a1179a20ec7e6404b9f521abc36086bb1fa61f5c7ea404983c60c4c2f481e50bed01164d5827913f500fe1b683f4807327340fe8aae805f327c2774025801a0222010c0310181007e37a880923ae07d2008c2ed05d226da006c0050aa9002e006801126c60014004800d0022002c231818b029a059400f85551b72176c66c401f80d600ba008c00d029a4944008806b0059004600881bd0cca01540068463029a0574002803d0aa900460de8c77001b0a540028011037a226c0064011851e001400f8267004240ac09a82950da24964008800b08c6384c6e289c9004a02d4086829d07d20c8a012c6e51fae17bc361811a8043099c14a9259029a23040229383051e001400f800b01ca1b9402f80d1179a02ec7eb401f829a1ddc1a288c08023001414781e503ce015433281bd029a2304022801b00ca01b4270829504ce1a0c61b817503ae0b447889382801b0a3c0a692510eee03fa005c02500ee002c0f280290bee015a005c14d031605940128077002200bc3208039001a1344231814d007e33640054011804a190401087ab069a13441f1818b029a06f4332805502ca0044414817102f6089c1f588f904f900460de867d0bca199402a814d24a200943208021007213443d5834d001a0f8c024801f0022313c01f8313027e087405380da809300140de866500aa053492880250c8200e4006807708c617dc6bb803f05320c4a01fc31d00de06ac13289d28073081c9a1860b03790086012802126c6008401286410c0606f2010c00d004205340128077005e4944016c039005900be01f802d800a0242006c02500960032010c02104c2022c12d825d1c5d00860108e01011609948024025851e3b8c14a4021804238fc12c8e248043095ca3140198316001436e81170db60c9408a860b0b06021c2aa836904e60b04052400d837a02ac0f1400b921e0a3c1678294800b00340028031001605fc0ba8a0305e61bfc11b83cb02e2053400e8685081a46aa005c00500ce0084006801900c200c40168025005e1954491800b11b60d9c37f823709a23f24280918a804b0014012801900ce00c402480cf00920184033812f00621954016800d016e103420b810b03920a8c2724049910e00b2017c02d07ba0034002801900ce00c44418655124636b46d591a5003a00bc007804c805b248c033871d000a00b400c80310092517c00780691b5a36ac026801d234901360c5831308c6031c153404980621954033871d005a36b46d591a5005f001400c806100620074147827b036900b60d68842801b0e1400c802d1a5e0032016c0fd070a0e1c002802500ce00c45db871f191206841178681044a053400e80e101ad0036018865501fa0e14002806704d6003404c81b101020be4126400d80c20024018865501fa019c0cd80d5018a248c0e18dab03160032002c01900c200c40168005070e0e1407e804d0caa04cc9d594b3281a1b92002c00507ea05d4030802d00ce00c432a80ed005e4dcc38e8049036252a463d4049a24a424412490de805f075400c91011ab60c2a002c3f50032018401881cf0266195470984d11dc60a54002402580c2019c018802f042a08741e693ef039e1fcc026401980c2006410e81d10be900660248009003200940a683df00ce00c4133921300ea0fac0718235037a09d46dc82aa81c7199402a83130b22089c10d88e280eb053474d8c49043608d4471831280931fcc030806700d20e1401283df073e01d40244019804a03d400c811c804b0184033803101c600b4053820527a205d400186ff0e3a00940d881192361038e018801d057a038c07080ee81c7) (ReplayFast.packedGroup 5 0x11d476d80dd02da35dc7c48e81017e04b2015c00b1e8e05f40238e812096097c8e64013800e00241358705058a05d4005800500b6272411789b710e21a1407082bd0026279c05682df1d55004e003800b01c227049f28edb1146004c059878706f232744d84029800e27144e580cd1375009e0038005010a001c00289f10dfe05bc7c040258702138a010c0090351006e0048654803302747ca82088027001c017400980120b04009400f800e0252004c00b0026003c00c869b001218b40bd86530c220562004c007002605ec36f867900321a6c1368009004203fc815841b0196040c00d4021803212a40bd869b04da0024087801b800e049a00cc007003203640078013031605cc32980030c220ab4170848c803303640078031002600343298679003210b4003801302f60f2c6c686ac8033001c0bd8018801f00242f08699001e052c215800d07ad003e003818b0c6218cc2568325014a160c00782730f4e0092009c0430012001c13680e10062016c6e281548013001c0188094800f009c32a800902f6001a004c009004e1954009801b0da60aba00dc0270caa00240bd83068013002402980270caa00340098021000a18cc04d85070ca601c4254860b009203cc25186db02ae25f4106801b0052139c02080bc804f014c0068013000a03a40298027000e055c004802b001a004c002802d006a0142016c053000e055c004800d000a00b401ac09b0a0e139c258402d833a069c029800702ae00141df8013012603dc01a928d1d3a07e4078808c804f014c0158013000a034c09980ff0952009c06f81a500f206744918e631bd238bc73b92490d7603e408c900b064e1eac05d4027802603fc09984a9026a014c00683fb0db2055c332800300aa122c01e401380261182010c00503b60302009c053000a059a003c173000200fc0098409000e1a4401380e68027001c000803f002600dc0544013806e000401f8007002600ec080914f1e36017492783f1106a4a6432a802109ea1454214862b22e9004e000879f000e00fc236883b218e405c0168255002500b6000846d10761e7c80b802d218d001e003803722b5001e0008007007f001428980c0800f46048708001086e469c3cf8007007e449c1668241212500fe000879f000e0954870403b80761334348918f004f00fc013403b8002109417380fb1e8e431c01f8001229e2f348b5879f202e004c016c2cd048241f2013c40902e6000400986910f3e0b34869908504824092009d11b0d224442000c027007600b425480010dba31dc36d4001800a004c01682e700a604ac07d805b007601ac02580010caa067498d8f691eee))) (q (ReplayFast.packedGroup 4 0x1c0c840299b9a0002013c00728bd009600392f0803f00249738000803b0024342401383fa0002006c0091555000e17680018012001c00089c50016001402d8013138227240478003141e060400f802c8007002400389c900022714a54800d0016001402d84430026270498a8943000601148058027010a05bc23e4003800e002c002805b0026013c01440018012001c00589c92952000400186550012001c005801d138227248cf866710e2283c01584a68003001c01280050016000428a802f043a0f34027813b003100be0048007139252a432a80070026001400591d3004e1c248058044804b001c004800b000a016c4e48025088e1954a5491bc804b002400380130016001402d89c113920094507808f295206041be802d9362013c4f54025800e00240058003000a016c4e089c906fe250c012887129521ba4015c00b058e21fc2558026804b001c00589c11286001402d837f02163d1c8af4013800e004c50c80050016009402782791369009600380090026286400589c11392199c50886f32536228c3c3800500b6151447d89f28027001c4e58009031605d4009857f00160b1466e8745005613fc11e86170012001c00589c11392199c3238055004a009a015c009000e272400589c10cce05d4009800500b60b148d7802b22e2) (q (ReplayFast.packedGroup 3 0x874001819b001e24ac084802b0011000e8058023002a004c008821d001e003404180031bbd0056008821d0601004600880232016005401981750292004c0038aad04ee2a7a00ac00f0016005401a8030802b002c008816902c208040078025002e01c4649801b01fd004600883cb001e066c37f823702de006400a802700590046007819b0dfe08dc0b78037079a52ac7078e3300220082004c01d001e002401440338106003c00d89231cf9003e0cd800e800b0014019400181460002003c007007100460038010806f02040004009800e002405740358012112c000403180fa0002017c2f9000100b603180008057) (ReplayFast.packedGroup 2 0x50012149c0018011043a066c009801f153e0de40118083005e52a400680070e120a4c44988270566250c0058000801b52a4041800f02ea006c73e40098022003c4958177001208bc0018011043a004c0038a9f155a0bfc01140098022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35584 : (runProg 6 (evenMask 217) (s35584,get4 s35584 0) p35584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h96 h100 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7514 u104 104),(R u1 Z4 1)⟩,⟨(R u16 Z792 16),(R Z4862 u100 100),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5754 u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6795,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u20 Z160 20),Z3826,Z7598,(R u20 Z160 20)⟩,⟨Z1095,(R Z5036 u106 106),Z1095,Z1095⟩,⟨Z1948,(R Z6072 u104 104),Z1948,Z1948⟩,⟨(R Z2782 u126 126),(R Z6877 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z353,(R (R Z4196 u15 15) u79 79),(R (R Z7684 u64 64) u88 88),Z353⟩,⟨Z1304,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1304,Z1304⟩,⟨Z2209,(R Z6420 u104 104),Z2209,Z2209⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7110 u88 88) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z536,(R Z4687 u126 126),(R (R Z7775 u64 64) u104 104),Z536⟩,⟨(R u96 Z1440 96),(R Z5429 u126 126),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2321 109),(R Z6606 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,Z7280,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7536,(R u65 Z29 65)⟩,⟨Z929,Z4908,Z929,Z929⟩,⟨Z1765,(R Z5838 u106 106),Z1765,Z1765⟩,⟨Z2575,Z6815,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R Z7622 u64 64),(R u65 Z227 65)⟩,⟨Z1138,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1138,Z1138⟩,⟨(R u103 Z2015 103),(R Z6188 u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z6961,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z369,(R (R Z4231 u15 15) u79 79),(R Z7707 u104 104),Z369⟩,⟨Z1342,(R (R Z5235 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2239,(R Z6460 u88 88),Z2239,Z2239⟩,⟨(R Z3050 u124 124),(R Z7147 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z568,(R Z4749 u126 126),(R Z7804 u104 104),Z568⟩,⟨(R u93 Z1486 93),(R Z5489 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6648,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3384,(R Z7324 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7553,(R u65 Z66 65)⟩,⟨(R u20 Z990 20),(R (R Z4932 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z6834,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,(R Z4009 u100 100),(R Z7646 u88 88),Z276⟩,⟨Z1169,Z5118,Z1169,Z1169⟩,⟨Z2045,Z6284,Z2045,Z2045⟩,⟨Z2856,Z7003,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R Z7732 u64 64),(R u65 Z446 65)⟩,⟨Z1380,(R (R Z5257 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u60 Z2256 60),Z6494,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7203 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z593,(R (R Z4775 u15 15) u79 79),Z7825,Z593⟩,⟨(R u29 Z1507 29),Z5572,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R Z6712 u64 64),Z2435,Z2435⟩,⟨Z3469,(R (R Z7376 u64 64) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7578,(R u1 Z103 1)⟩,⟨(R u20 Z1006 20),(R Z4984 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1844,Z6016,Z1844,Z1844⟩,⟨(R u113 Z2720 113),(R Z6856 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z297,(R Z4095 u106 106),(R (R (R Z7666 u64 64) u88 88) u104 104),Z297⟩,⟨(R u20 Z1207 20),Z5159,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2150,Z6376,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z7054,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,(R Z4572 u100 100),Z7751,Z491⟩,⟨Z1407,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6552,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,(R Z7249 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4817,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5633 u106 106),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2506 113),Z6753,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,Z7519,(R u1 Z15 1)⟩,⟨(R (R u16 Z803 16) u32 32),(R Z4874 u126 126),(R (R u16 Z803 16) u32 32),(R (R u16 Z803 16) u32 32)⟩,⟨Z1712,(R (R Z5773 u100 100) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6799,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z3854,(R Z7606 u104 104),Z178⟩,⟨Z1109,(R Z5041 u106 106),Z1109,Z1109⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨(R Z2786 u126 126),(R Z6893 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z357,(R (R Z4203 u15 15) u79 79),(R Z7689 u104 104),Z357⟩,⟨Z1315,(R (R (R Z5220 u15 15) u79 79) u126 126),Z1315,Z1315⟩,⟨Z2218,Z6428,Z2218,Z2218⟩,⟨(R u60 Z3006 60),(R (R Z7117 u64 64) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z547,(R Z4715 u126 126),Z7782,Z547⟩,⟨(R (R Z1463 u84 84) u124 124),Z5439,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R Z6614 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,(R Z7286 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3658,(R Z7540 u104 104),Z35⟩,⟨(R Z933 u84 84),Z4916,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5848 u106 106) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6820 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3879,(R Z7632 u64 64),Z247⟩,⟨(R Z1142 u88 88),(R (R Z5068 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),Z6210,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),(R Z6976 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4239 u15 15) u79 79),Z7712,(R u16 Z373 16)⟩,⟨Z1348,(R (R Z5241 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2243,(R Z6468 u88 88),Z2243,Z2243⟩,⟨(R u60 Z3060 60),Z7154,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4755,(R Z7808 u104 104),(R u16 Z572 16)⟩,⟨(R u93 Z1490 93),Z5499,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6658,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,(R (R Z7342 u64 64) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7559,(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z4952,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1830,Z5990,Z1830,Z1830⟩,⟨(R u20 Z2647 20),Z6842,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z284,Z4025,(R (R Z7652 u88 88) u104 104),Z284⟩,⟨Z1187,Z5123,Z1187,Z1187⟩,⟨Z2049,(R Z6353 u88 88),Z2049,Z2049⟩,⟨(R Z2864 u64 64),(R Z7011 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z459,(R Z4363 u126 126),Z7736,Z459⟩,⟨Z1384,(R (R (R Z5272 u15 15) u79 79) u100 100),Z1384,Z1384⟩,⟨Z2260,Z6510,Z2260,Z2260⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7208,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z600,(R (R Z4780 u15 15) u79 79),Z7834,Z600⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5582 u126 126),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R Z2456 u64 64),(R Z6723 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3495,Z7385,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7585,(R u65 Z117 65)⟩,⟨(R u20 Z1013 20),Z4996,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6030,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,(R Z6860 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4123 u15 15) u79 79),(R Z7670 u88 88),(R Z321 u15 15)⟩,⟨(R u20 Z1214 20),Z5164,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2156,Z6384,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7085,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R Z4595 u106 106),Z7757,Z502⟩,⟨Z1411,(R (R Z5299 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6564,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R Z7256 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z671,Z4826,Z671,Z671⟩,⟨(R u96 Z1639 96),(R Z5648 u126 126),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2510 113),Z6758,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,(R Z7501 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7524,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4888 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5782 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6805 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3861,(R Z7610 u104 104),(R (R Z191 u84 84) u100 100)⟩,⟨Z1117,(R Z5049 u126 126),Z1117,Z1117⟩,⟨Z1969,(R Z6122 u88 88),Z1969,Z1969⟩,⟨(R Z2810 u39 39),(R Z6924 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z361 16),(R (R (R Z4214 u15 15) u79 79) u100 100),(R Z7696 u64 64),(R u16 Z361 16)⟩,⟨Z1327,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1327,Z1327⟩,⟨Z2223,Z6436,Z2223,Z2223⟩,⟨Z3038,Z7125,Z3038,Z3038⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4734 u15 15) u79 79),Z7789,(R Z559 u79 79)⟩,⟨(R u29 Z1471 29),(R Z5464 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),(R Z6622 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z7309,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R Z7544 u104 104),(R u1 Z40 1)⟩,⟨Z962,(R (R Z4922 u15 15) u79 79),Z962,Z962⟩,⟨(R Z1815 u100 100),(R Z5868 u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),(R Z6824 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3883,(R Z7636 u88 88),Z263⟩,⟨Z1146,Z5093,Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),Z6224,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2841,Z6982,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4250 u15 15) u79 79),Z7720,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1355,(R (R Z5246 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u60 Z2248 60),(R Z6476 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3067 60),Z7161,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4761 u106 106),(R Z7815 u104 104),(R u16 Z576 16)⟩,⟨(R u93 Z1494 93),Z5531,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6672 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3425,Z7357,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7568 u88 88),(R u1 Z89 1)⟩,⟨(R u20 Z998 20),Z4962,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1834,(R Z5998 u104 104),Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z6847 u64 64),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z288,(R Z4044 u126 126),(R Z7658 u88 88),Z288⟩,⟨(R Z1195 u88 88),(R Z5148 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2055 u39 39),Z6358,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2868,Z7016,Z2868,Z2868⟩⟩,⟨⟨Z475,(R Z4462 u126 126),(R Z7741 u104 104),Z475⟩,⟨Z1390,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1390,Z1390⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6536,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R Z3182 u64 64),(R Z7219 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z607,(R Z4803 u100 100),(R Z7841 u64 64),Z607⟩,⟨(R u93 Z1532 93),(R Z5608 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6736 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7589 u104 104),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R (R Z5014 u100 100) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,Z6050,Z1930,Z1930⟩,⟨Z2763,Z6864,Z2763,Z2763⟩⟩,⟨⟨Z329,(R Z4163 u106 106),(R Z7675 u88 88),Z329⟩,⟨Z1254,Z5179,Z1254,Z1254⟩,⟨Z2160,Z6396,Z2160,Z2160⟩,⟨Z2946,Z7089,Z2946,Z2946⟩⟩,⟨⟨(R Z509 u106 106),Z4608,(R Z7762 u64 64),(R Z509 u106 106)⟩,⟨Z1416,(R (R (R Z5305 u15 15) u79 79) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z6572 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u96 Z3310 96),(R Z7265 u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z715,(R Z4836 u126 126),Z715,Z715⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5688 u106 106),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2514 113),Z6770,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z7505 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7531 u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z894 20),(R Z4903 u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5801 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2556 113),Z6809,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,Z7615,(R u1 Z195 1)⟩,⟨Z1121,(R (R Z5058 u15 15) u79 79),Z1121,Z1121⟩,⟨(R Z1973 u104 104),Z6170,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2819 103),Z6950,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z365,(R (R Z4220 u15 15) u79 79),Z7702,Z365⟩,⟨Z1333,(R (R Z5230 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2235,(R Z6450 u88 88),Z2235,Z2235⟩,⟨(R Z3046 u124 124),Z7135,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4742,(R Z7800 u104 104),(R Z564 u79 79)⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6630,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,Z7313,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,Z7548,(R u65 Z62 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4927 u15 15) u79 79) u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,Z5966,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6830,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z3979,(R Z7641 u88 88),Z270⟩,⟨Z1155,Z5103,Z1155,Z1155⟩,⟨Z2041,(R Z6246 u88 88),Z2041,Z2041⟩,⟨Z2847,(R Z6993 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z408 1),Z4316,Z7725,(R u1 Z408 1)⟩,⟨Z1359,(R (R Z5252 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u60 Z2252 60),(R Z6486 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7181,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z580,(R (R Z4770 u15 15) u79 79),Z7820,Z580⟩,⟨(R u93 Z1499 93),Z5554,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6682,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3454,(R Z7369 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R Z7573 u88 88),(R u1 Z99 1)⟩,⟨(R u20 Z1002 20),Z4974,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1838,Z6008,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z6851,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,(R (R Z4055 u15 15) u79 79),(R (R Z7662 u88 88) u104 104),Z293⟩,⟨(R Z1199 u88 88),(R Z5153 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z6368,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7029,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z481,(R (R Z4562 u100 100) u106 106),(R Z7746 u104 104),Z481⟩,⟨Z1396,(R (R (R Z5283 u15 15) u79 79) u126 126),Z1396,Z1396⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z6544,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7240 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4809,(R Z7847 u64 64),(R Z614 u80 80)⟩,⟨(R u29 Z1566 29),Z5621,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6745,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3509,Z7490,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z139,Z3821,Z7594,Z139⟩,⟨(R u93 Z1077 93),(R Z5022 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨Z2773,Z6871,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z336 103),(R Z4183 u126 126),(R Z7679 u88 88),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨Z2965,(R Z7099 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z516,(R Z4659 u106 106),(R Z7770 u104 104),Z516⟩,⟨(R u60 Z1423 60),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),Z6580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7272,Z3319,Z3319⟩⟩,⟨⟨(R Z721 u80 80),Z4844,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5698,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6774,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,(R Z7510 u88 88),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,Z7515,(R u1 Z8 1)⟩,⟨(R u16 Z795 16),(R Z4863 u100 100),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5757 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6796,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3827,Z7599,(R u20 Z161 20)⟩,⟨Z1098,(R Z5037 u106 106),Z1098,Z1098⟩,⟨Z1949,Z6078,Z1949,Z1949⟩,⟨Z2783,Z6881,Z2783,Z2783⟩⟩,⟨⟨Z354,(R (R Z4198 u15 15) u79 79),(R Z7685 u88 88),Z354⟩,⟨Z1307,(R (R Z5216 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2210,Z6422,Z2210,Z2210⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7111 u88 88),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z541,Z4691,Z7776,Z541⟩,⟨Z1442,Z5434,Z1442,Z1442⟩,⟨(R u109 Z2322 109),(R Z6608 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7281,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,Z7537,(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R Z4911 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5843 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6817 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,Z7625,(R u65 Z232 65)⟩,⟨Z1139,(R (R Z5064 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u103 Z2016 103),Z6190,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),(R Z6973 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4234 u15 15) u79 79),(R Z7709 u104 104),(R u16 Z370 16)⟩,⟨Z1344,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1344,Z1344⟩,⟨Z2240,(R (R Z6462 u88 88) u104 104),Z2240,Z2240⟩,⟨(R u60 Z3054 60),(R Z7148 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z569,Z4750,(R Z7805 u104 104),Z569⟩,⟨(R u93 Z1487 93),(R Z5490 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R Z6652 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3385,(R Z7334 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,Z7554,(R u65 Z67 65)⟩,⟨(R u20 Z991 20),(R (R Z4933 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1827,(R Z5982 u88 88),Z1827,Z1827⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨Z277,(R Z4011 u100 100),(R Z7647 u88 88),Z277⟩,⟨Z1170,(R Z5120 u106 106),Z1170,Z1170⟩,⟨Z2046,(R Z6292 u64 64),Z2046,Z2046⟩,⟨Z2859,Z7004,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z4351,(R Z7733 u104 104),(R u65 Z447 65)⟩,⟨Z1381,(R (R (R Z5268 u15 15) u79 79) u100 100),Z1381,Z1381⟩,⟨Z2257,Z6496,Z2257,Z2257⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7205,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z594,(R (R (R Z4777 u15 15) u79 79) u106 106),Z7830,Z594⟩,⟨(R u29 Z1508 29),Z5577,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u16 Z2442 16),Z6713,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3470,Z7377,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7580 u104 104),(R u1 Z104 1)⟩,⟨(R u20 Z1007 20),Z4986,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6020,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,(R Z6857 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z298,Z4099,(R Z7667 u88 88),Z298⟩,⟨(R u20 Z1208 20),Z5160,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2151,Z6378,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,(R Z4575 u100 100),(R Z7753 u64 64),Z496⟩,⟨Z1408,(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z6554,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3259,Z7250,Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4821,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5637 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6755,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7495,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7520,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4875,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5774 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6800,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3858,(R Z7607 u104 104),(R Z188 u84 84)⟩,⟨Z1111,Z5042,Z1111,Z1111⟩,⟨Z1960,Z6090,Z1960,Z1960⟩,⟨Z2787,Z6903,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4204 u15 15) u79 79),Z7690,(R u16 Z358 16)⟩,⟨Z1321,(R (R Z5221 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2219,Z6430,Z2219,Z2219⟩,⟨(R u60 Z3009 60),(R Z7120 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z548,Z4719,Z7784,Z548⟩,⟨(R u29 Z1468 29),(R Z5441 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R Z6616 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z7291 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,(R Z7541 u104 104),(R u1 Z36 1)⟩,⟨Z934,Z4917,Z934,Z934⟩,⟨(R u103 Z1808 103),Z5856,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z255,Z3880,(R Z7633 u88 88),Z255⟩,⟨(R Z1143 u88 88),(R (R Z5069 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),Z6214,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),(R Z6977 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z380,(R (R Z4240 u15 15) u79 79),Z7715,Z380⟩,⟨Z1349,(R (R Z5242 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2244,(R Z6470 u88 88),Z2244,Z2244⟩,⟨(R u60 Z3061 60),Z7155,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z573,Z4756,(R Z7809 u104 104),Z573⟩,⟨(R u93 Z1491 93),(R Z5501 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6666,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3417,Z7353,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R Z7560 u64 64),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),Z4957,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6843,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z285,Z4035,(R Z7653 u88 88),Z285⟩,⟨Z1190,(R Z5125 u126 126),Z1190,Z1190⟩,⟨Z2050,(R Z6354 u88 88),Z2050,Z2050⟩,⟨(R Z2865 u64 64),(R Z7013 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z466,(R Z4442 u106 106),Z7738,Z466⟩,⟨Z1385,(R (R (R Z5273 u15 15) u79 79) u100 100),Z1385,Z1385⟩,⟨(R u60 Z2261 60),Z6514,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3179 u64 64),Z7209,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z601,(R (R (R Z4782 u15 15) u79 79) u126 126),Z7835,Z601⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5589,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2467,Z6725,Z2467,Z2467⟩,⟨Z3496,Z7386,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7586,(R u65 Z118 65)⟩,⟨(R u20 Z1014 20),Z4997,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6034,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R Z6861 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4124 u15 15) u79 79),(R Z7671 u88 88),(R (R Z322 u15 15) u39 39)⟩,⟨Z1217,(R Z5173 u106 106),Z1217,Z1217⟩,⟨Z2157,Z6386,Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z7086,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z506,(R Z4596 u106 106),(R Z7758 u64 64),Z506⟩,⟨Z1412,(R (R (R Z5301 u15 15) u79 79) u126 126),Z1412,Z1412⟩,⟨(R u45 Z2308 45),(R Z6566 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3298,(R Z7257 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u16 Z682 16),(R Z4831 u106 106),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u96 Z1645 96),(R Z5667 u100 100),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2511 113),Z6759,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,(R Z7502 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7525,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4896 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5796 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R Z6806 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3862,(R (R Z7611 u64 64) u104 104),(R (R Z192 u84 84) u100 100)⟩,⟨Z1118,(R Z5052 u126 126),Z1118,Z1118⟩,⟨Z1970,Z6130,Z1970,Z1970⟩,⟨(R Z2811 u39 39),(R Z6931 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4215 u15 15) u79 79) u100 100),(R Z7697 u104 104),(R u16 Z362 16)⟩,⟨Z1329,(R (R Z5226 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2224,Z6438,Z2224,Z2224⟩,⟨Z3042,Z7126,Z3042,Z3042⟩⟩,⟨⟨(R Z560 u79 79),Z4736,(R Z7797 u104 104),(R Z560 u79 79)⟩,⟨(R u29 Z1473 29),(R Z5468 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z6624 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z7310,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R (R Z7545 u64 64) u104 104),(R u1 Z42 1)⟩,⟨Z979,(R (R Z4923 u15 15) u79 79),Z979,Z979⟩,⟨Z1819,Z5954,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z6826 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3884,(R Z7637 u88 88),Z267⟩,⟨(R Z1147 u88 88),Z5096,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6226,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2843,(R Z6984 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4251 u15 15) u79 79),Z7721,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1356,(R (R (R Z5248 u15 15) u79 79) u100 100),Z1356,Z1356⟩,⟨Z2249,(R Z6480 u88 88),Z2249,Z2249⟩,⟨(R u60 Z3068 60),Z7165,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4766 u126 126),(R (R Z7816 u64 64) u104 104),(R u16 Z577 16)⟩,⟨(R u93 Z1495 93),(R (R Z5544 u100 100) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6674,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3427,(R Z7361 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R (R Z7570 u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z999 20),(R Z4964 u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1835,(R Z6000 u104 104),Z1835,Z1835⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6848 u104 104),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z289,Z4047,(R (R Z7659 u64 64) u88 88),Z289⟩,⟨(R Z1196 u88 88),(R (R Z5150 u100 100) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨Z2871,Z7017,Z2871,Z2871⟩⟩,⟨⟨Z478,(R Z4553 u100 100),(R Z7742 u104 104),Z478⟩,⟨Z1391,(R (R Z5279 u15 15) u79 79),Z1391,Z1391⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6538 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3183,(R (R Z7230 u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z611,Z4804,(R Z7842 u64 64),Z611⟩,⟨(R u93 Z1534 93),(R (R Z5610 u100 100) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2484 u80 80),(R Z6740 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3505,(R Z7391 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z7590,(R u65 Z128 65)⟩,⟨(R u29 Z1051 29),(R Z5015 u100 100),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1936,Z6052,Z1936,Z1936⟩,⟨Z2764,(R Z6868 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z330 103),(R Z4164 u106 106),(R Z7676 u88 88),(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),Z5183,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,(R Z6400 u64 64),Z2162,Z2162⟩,⟨(R u60 Z2958 60),Z7090,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4615 u126 126),(R Z7767 u64 64),(R Z510 u106 106)⟩,⟨(R u60 Z1417 60),(R (R Z5306 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z6574,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7266 u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4837,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R Z5692 u106 106),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2515 113),(R Z6771 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,(R Z7506 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,Z7532,(R u65 Z26 65)⟩,⟨Z908,(R (R Z4904 u15 15) u79 79),Z908,Z908⟩,⟨(R Z1761 u100 100),Z5807,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2557 113),(R Z6810 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,Z7616,(R u1 Z207 1)⟩,⟨Z1127,(R (R Z5059 u15 15) u79 79),Z1127,Z1127⟩,⟨(R Z1974 u104 104),Z6178,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2821 103),(R Z6951 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z366,(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z7704 u64 64),Z366⟩,⟨Z1335,(R (R Z5231 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2236,(R Z6454 u88 88),Z2236,Z2236⟩,⟨(R Z3047 u124 124),(R Z7136 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z565,(R Z4744 u106 106),(R Z7801 u104 104),Z565⟩,⟨(R u29 Z1483 29),Z5477,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6632,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7549,(R u65 Z63 65)⟩,⟨(R Z985 u84 84),(R (R Z4928 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1823,Z5974,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z6831 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z271,(R (R Z3983 u15 15) u79 79),(R Z7643 u88 88),Z271⟩,⟨Z1158,(R Z5105 u100 100),Z1158,Z1158⟩,⟨Z2042,(R Z6248 u88 88),Z2042,Z2042⟩,⟨Z2850,Z6994,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z434 65),(R Z4330 u100 100),(R Z7726 u64 64),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5253 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2253,(R Z6488 u88 88),Z2253,Z2253⟩,⟨(R (R u60 Z3075 60) u64 64),Z7183,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4771 u15 15) u79 79),Z7821,(R u16 Z582 16)⟩,⟨Z1500,Z5555,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6683,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3455,(R Z7370 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7575 u88 88),(R u1 Z100 1)⟩,⟨(R u20 Z1003 20),(R Z4977 u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1839,Z6010,Z1839,Z1839⟩,⟨(R u113 Z2708 113),Z6853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z294,(R (R Z4056 u15 15) u79 79),(R (R Z7663 u88 88) u104 104),Z294⟩,⟨(R u20 Z1202 20),(R (R Z5155 u100 100) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2122 109),(R Z6370 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7030 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z483,(R (R Z4563 u100 100) u106 106),(R (R Z7747 u64 64) u104 104),Z483⟩,⟨Z1401,(R (R Z5284 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3235 u64 64),Z7241,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4811 u126 126),(R Z7848 u64 64),(R Z616 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5623 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z6747 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3510,Z7491,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3822,Z7595,Z141⟩,⟨(R u93 Z1082 93),Z5025,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z6064,Z1945,Z1945⟩,⟨Z2776,Z6872,Z2776,Z2776⟩⟩,⟨⟨(R u103 Z342 103),Z4187,(R Z7680 u88 88),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6410,Z2199,Z2199⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7100,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z522,(R (R Z4666 u106 106) u126 126),(R Z7771 u104 104),Z522⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5421 u100 100),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2318 109),(R Z6598 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z7275,Z3320,Z3320⟩⟩,⟨⟨Z722,(R Z4847 u126 126),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5700 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6778 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R (R Z7511 u64 64) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7516,(R u1 Z12 1)⟩,⟨(R (R u16 (R Z798 u15 15) 16) u32 32),Z4870,(R (R u16 (R Z798 u15 15) 16) u32 32),(R (R u16 (R Z798 u15 15) 16) u32 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5768 u100 100) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6797,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z163,Z3829,(R Z7604 u64 64),Z163⟩,⟨Z1107,(R Z5038 u106 106),Z1107,Z1107⟩,⟨Z1950,Z6080,Z1950,Z1950⟩,⟨(R Z2784 u126 126),Z6887,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4200 u15 15) u79 79),(R (R Z7687 u64 64) u88 88),(R u16 Z355 16)⟩,⟨Z1309,(R (R Z5217 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2212,Z6424,Z2212,Z2212⟩,⟨Z2999,(R Z7112 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z542,Z4695,Z7779,Z542⟩,⟨(R u96 Z1445 96),(R Z5436 u106 106),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2323 109),(R Z6610 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3331,(R Z7282 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R Z7538 u64 64),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z4912,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1788 u39 39),(R (R Z5845 u106 106) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6818 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R Z7626 u64 64),(R u65 Z233 65)⟩,⟨Z1140,(R (R (R Z5066 u15 15) u79 79) u106 106),Z1140,Z1140⟩,⟨(R u103 Z2019 103),Z6194,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),(R (R Z6974 u88 88) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4235 u15 15) u79 79),(R Z7710 u104 104),(R u16 Z371 16)⟩,⟨Z1345,(R (R Z5238 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2241,(R (R Z6464 u88 88) u104 104),Z2241,Z2241⟩,⟨(R u60 Z3055 60),(R (R Z7151 u64 64) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4751 u15 15) u79 79),(R Z7806 u104 104),(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),(R (R Z5492 u106 106) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6654,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3386,(R Z7336 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R Z7556 u64 64),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1828,(R Z5984 u88 88),Z1828,Z1828⟩,⟨(R u60 Z2645 60),(R Z6840 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z281,Z4016,(R Z7649 u88 88),Z281⟩,⟨Z1172,Z5121,Z1172,Z1172⟩,⟨Z2047,Z6350,Z2047,Z2047⟩,⟨(R Z2861 u64 64),(R Z7009 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4355,Z7734,(R u65 Z452 65)⟩,⟨Z1382,(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106),Z1382,Z1382⟩,⟨(R u60 Z2258 60),(R Z6502 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7206,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z595,(R (R Z4778 u15 15) u79 79),(R Z7831 u64 64),Z595⟩,⟨(R u29 Z1509 29),(R Z5579 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2444 16),(R Z6719 u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3471,Z7381,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7582,(R u65 Z115 65)⟩,⟨(R u20 Z1008 20),(R Z4989 u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z1905 109),(R Z6026 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6858 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z299,(R Z4115 u126 126),(R Z7668 u88 88),Z299⟩,⟨Z1211,Z5161,Z1211,Z1211⟩,⟨Z2152,Z6380,Z2152,Z2152⟩,⟨(R u113 Z2927 113),(R Z7083 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,(R (R Z4583 u100 100) u126 126),Z7754,Z497⟩,⟨Z1409,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z6560,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3260,Z7251,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4822,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z5643,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R Z6756 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7498,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7522,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,(R Z5779 u100 100),Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6801,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3859,(R Z7608 u104 104),(R Z189 u100 100)⟩,⟨Z1114,(R Z5045 u126 126),Z1114,Z1114⟩,⟨Z1967,(R Z6098 u64 64),Z1967,Z1967⟩,⟨Z2792,Z6911,Z2792,Z2792⟩⟩,⟨⟨Z359,(R (R Z4206 u15 15) u79 79),Z7691,Z359⟩,⟨Z1322,(R (R Z5222 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2220,Z6432,Z2220,Z2220⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨Z554,(R Z4731 u126 126),Z7785,Z554⟩,⟨(R u29 Z1469 29),Z5445,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R Z6618 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7307,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R Z7542 u104 104),(R u1 Z37 1)⟩,⟨Z936,(R Z4919 u126 126),Z936,Z936⟩,⟨(R u103 Z1809 103),Z5859,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R Z6822 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3881,(R Z7634 u88 88),Z261⟩,⟨(R Z1144 u88 88),(R (R (R Z5071 u15 15) u79 79) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6218,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2835,(R Z6979 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4247 u15 15) u79 79) u126 126),Z7716,(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,(R (R Z5243 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u60 Z2245 60),(R Z6472 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3062 60),Z7156,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z574,(R Z4758 u100 100),(R Z7810 u104 104),Z574⟩,⟨(R u93 Z1492 93),Z5502,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6668,Z2382,Z2382⟩,⟨Z3422,(R Z7354 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R Z7565 u64 64),Z87⟩,⟨(R u20 Z996 20),(R Z4959 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨(R (R Z2675 u100 100) u124 124),Z6845,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z286,Z4036,(R Z7654 u88 88),Z286⟩,⟨Z1191,(R Z5128 u100 100),Z1191,Z1191⟩,⟨(R Z2053 u39 39),(R Z6355 u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2866 u64 64),(R Z7014 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z471,Z4447,Z7739,Z471⟩,⟨Z1388,(R (R (R (R Z5275 u15 15) u79 79) u100 100) u126 126),Z1388,Z1388⟩,⟨(R u60 Z2262 60),(R Z6532 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3180 u64 64),(R Z7214 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z605,(R (R Z4783 u15 15) u79 79),(R Z7836 u64 64),Z605⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5591 u106 106),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨Z2473,Z6726,Z2473,Z2473⟩,⟨Z3498,(R Z7387 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R Z7587 u64 64),(R u65 Z125 65)⟩,⟨(R u20 Z1015 20),(R Z5000 u126 126),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨Z2754,(R (R Z6862 u64 64) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z323 u39 39),(R Z4151 u100 100),(R Z7673 u88 88),(R Z323 u39 39)⟩,⟨(R u20 Z1220 20),(R Z5174 u106 106),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2158,Z6388,Z2158,Z2158⟩,⟨(R u113 Z2939 113),(R Z7087 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4603,Z7759,(R Z507 u106 106)⟩,⟨Z1413,(R (R Z5302 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u45 Z2310 45),(R Z6568 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u96 Z3299 96),Z7259,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z696,Z4833,Z696,Z696⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R Z5673 u106 106),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u113 Z2512 113),(R Z6763 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,(R Z7503 u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7528,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4897,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5798 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6807,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3863,Z7612,(R (R Z193 u84 84) u100 100)⟩,⟨Z1119,Z5053,Z1119,Z1119⟩,⟨(R Z1971 u104 104),Z6146,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6947 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z363,(R (R (R Z4216 u15 15) u79 79) u100 100),Z7698,Z363⟩,⟨Z1330,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨Z2225,Z6444,Z2225,Z2225⟩,⟨Z3043,(R Z7129 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z561 u79 79),Z4738,(R Z7798 u104 104),(R Z561 u79 79)⟩,⟨(R u29 Z1474 29),(R Z5474 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,Z7311,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,Z7546,(R u1 Z44 1)⟩,⟨Z980,(R (R Z4924 u15 15) u79 79),Z980,Z980⟩,⟨Z1820,Z5958,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z268,Z3885,(R Z7638 u88 88),Z268⟩,⟨Z1148,Z5098,Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6232 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2844,Z6987,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4252 u15 15) u79 79),(R Z7722 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1357,(R (R Z5249 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u60 Z2250 60),(R Z6482 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3072 60),Z7170,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4767,Z7818,(R u16 Z578 16)⟩,⟨(R u93 Z1496 93),(R Z5546 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6677,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,(R Z7362 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7571 u88 88),(R u1 Z91 1)⟩,⟨(R u20 Z1000 20),Z4965,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1836,Z6004,Z1836,Z1836⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6849,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z290,Z4051,(R (R Z7660 u88 88) u104 104),Z290⟩,⟨(R Z1197 u88 88),(R Z5151 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6364,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,Z7022,Z2877,Z2877⟩⟩,⟨⟨Z479,(R Z4555 u100 100),(R Z7743 u104 104),Z479⟩,⟨Z1394,(R (R Z5280 u15 15) u79 79),Z1394,Z1394⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R Z6540 u104 104),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3211,(R Z7232 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z612 u80 80),(R Z4806 u106 106),Z7844,(R Z612 u80 80)⟩,⟨Z1553,(R (R Z5615 u100 100) u126 126),Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u104 104),Z6742,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3506,(R Z7394 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,Z7591,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R Z5016 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R Z6054 u88 88),Z1937,Z1937⟩,⟨Z2770,Z6869,Z2770,Z2770⟩⟩,⟨⟨Z332,Z4167,(R (R Z7677 u64 64) u88 88),Z332⟩,⟨(R u93 Z1281 93),(R Z5188 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z6402 u88 88),Z2189,Z2189⟩,⟨(R u60 Z2959 60),Z7092,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4619,(R Z7768 u64 64),(R Z511 u106 106)⟩,⟨(R u20 Z1421 20),(R (R (R Z5308 u15 15) u79 79) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2315 109),Z6576,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R Z7269 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z719 u80 80),Z4840,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z5693,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2516 113),Z6772,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3570,(R Z7507 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,Z7533,(R u65 Z27 65)⟩,⟨Z926,Z4906,Z926,Z926⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5809 u126 126),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2558 113),Z6811,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,Z7618,(R u65 Z221 65)⟩,⟨Z1128,(R (R Z5060 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨Z2822,Z6952,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z367 16),(R (R (R Z4228 u15 15) u79 79) u106 106),(R Z7705 u104 104),(R u16 Z367 16)⟩,⟨Z1336,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1336,Z1336⟩,⟨Z2237,(R Z6456 u88 88),Z2237,Z2237⟩,⟨(R Z3048 u124 124),(R Z7145 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4745,(R (R Z7802 u64 64) u104 104),(R u16 Z566 16)⟩,⟨(R u93 Z1484 93),(R Z5479 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6633,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,(R Z7319 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7550,(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4930 u15 15) u79 79) u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1824,Z5976,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6832,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z273,(R (R Z3984 u15 15) u79 79),(R (R Z7644 u88 88) u104 104),Z273⟩,⟨Z1161,(R Z5113 u126 126),Z1161,Z1161⟩,⟨Z2043,Z6254,Z2043,Z2043⟩,⟨Z2852,Z6995,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),(R Z4331 u100 100),(R Z7729 u64 64),(R u65 Z440 65)⟩,⟨Z1363,(R (R Z5254 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u60 Z2254 60),(R (R Z6490 u64 64) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7185,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4772 u15 15) u79 79),(R Z7822 u64 64),(R u16 Z583 16)⟩,⟨(R u29 Z1505 29),(R Z5568 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6684,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3456,(R Z7371 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R Z7576 u88 88),(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),Z4978,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1840,Z6012,Z1840,Z1840⟩,⟨(R u113 Z2713 113),Z6854,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z295,(R Z4083 u100 100),(R (R Z7664 u88 88) u104 104),Z295⟩,⟨Z1204,(R Z5156 u100 100),Z1204,Z1204⟩,⟨(R u109 Z2128 109),(R Z6372 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7034,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z486,(R Z4566 u100 100),Z7748,Z486⟩,⟨Z1404,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,Z7242,Z3242,Z3242⟩⟩,⟨⟨(R Z617 u80 80),Z4812,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5624,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2498 49),Z6748,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3514,Z7492,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3823,(R Z7596 u64 64),(R u20 Z158 20)⟩,⟨(R u93 Z1083 93),(R Z5027 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z6066,Z1946,Z1946⟩,⟨Z2779,(R Z6873 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4194 u15 15) u79 79),(R (R Z7681 u64 64) u88 88),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R (R (R Z5212 u15 15) u79 79) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z6412,Z2204,Z2204⟩,⟨(R (R Z2994 u124 124) u126 126),Z7101,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4667 u106 106) u126 126),(R Z7773 u104 104),(R Z533 u15 15)⟩,⟨(R u60 Z1429 60),Z5422,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),(R Z6600 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z788 16),Z4848,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5701,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6793,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3579,Z7512,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7517,(R u1 Z13 1)⟩,⟨(R u16 (R Z799 u15 15) 16),Z4872,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5769 u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6798 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,Z3830,(R Z7605 u104 104),Z172⟩,⟨Z1108,(R (R Z5040 u106 106) u126 126),Z1108,Z1108⟩,⟨Z1956,Z6082,Z1956,Z1956⟩,⟨(R Z2785 u126 126),(R Z6889 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z356,(R (R Z4202 u15 15) u79 79),Z7688,Z356⟩,⟨Z1310,(R (R Z5218 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R u60 Z3005 60),(R Z7115 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z546,Z4707,(R Z7781 u64 64),Z546⟩,⟨(R u96 Z1451 96),Z5438,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2324 109),(R Z6612 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z7285,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R Z7539 u104 104),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),(R Z4914 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,(R Z5846 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6819 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3878,(R Z7631 u64 64),Z244⟩,⟨Z1141,(R (R Z5067 u15 15) u79 79),Z1141,Z1141⟩,⟨(R u103 Z2021 103),(R Z6202 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2831,(R Z6975 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z372,(R (R Z4236 u15 15) u79 79),(R (R Z7711 u64 64) u104 104),Z372⟩,⟨Z1347,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨Z2242,(R Z6466 u88 88),Z2242,Z2242⟩,⟨(R u60 Z3056 60),Z7152,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4753,(R (R Z7807 u64 64) u104 104),(R u16 Z571 16)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6656,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3390,(R Z7341 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z7558,(R u65 Z69 65)⟩,⟨(R u20 Z993 20),(R (R Z4936 u15 15) u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1829,Z5986,Z1829,Z1829⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6841,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z282,(R Z4023 u106 106),(R (R Z7651 u64 64) u88 88),Z282⟩,⟨Z1186,Z5122,Z1186,Z1186⟩,⟨Z2048,Z6352,Z2048,Z2048⟩,⟨(R Z2862 u64 64),(R Z7010 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z455,(R Z4362 u126 126),Z7735,Z455⟩,⟨Z1383,(R (R (R Z5271 u15 15) u79 79) u100 100),Z1383,Z1383⟩,⟨(R u60 Z2259 60),(R Z6504 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7207 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,(R (R Z4779 u15 15) u79 79),Z7833,Z599⟩,⟨(R u29 Z1510 29),Z5580,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2453 16),Z6722,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3472,Z7383,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,Z7583,(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),Z4990,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1906 109),(R Z6028 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,(R Z6859 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z300,(R (R Z4122 u15 15) u79 79),(R Z7669 u88 88),Z300⟩,⟨(R u20 Z1213 20),(R Z5163 u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2153,Z6382,Z2153,Z2153⟩,⟨(R u113 Z2928 113),Z7084,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R Z4587 u100 100),Z7756,Z499⟩,⟨Z1410,(R (R Z5298 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u45 Z2305 45),Z6562,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3261,Z7254,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4824 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5645 u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z6757,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R Z7500 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7523 u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4887 u106 106) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R (R Z5781 u100 100) u126 126),Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z6803,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3860,(R Z7609 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1116,Z5046,Z1116,Z1116⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨Z2796,Z6918,Z2796,Z2796⟩⟩,⟨⟨Z360,(R (R (R Z4213 u15 15) u79 79) u100 100),Z7692,Z360⟩,⟨Z1323,(R (R Z5223 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨Z3037,Z7122,Z3037,Z3037⟩⟩,⟨⟨Z558,Z4733,(R Z7786 u64 64),Z558⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z6620 u104 104),Z2329,Z2329⟩,⟨Z3341,(R Z7308 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,(R Z7543 u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z941 20),Z4920,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u103 Z1810 103),(R Z5864 u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R Z6823 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3882,(R (R Z7635 u88 88) u104 104),Z262⟩,⟨(R Z1145 u88 88),(R (R Z5072 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6222,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2840,(R (R Z6981 u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4248 u15 15) u79 79) u126 126),Z7718,(R (R Z402 u88 88) u104 104)⟩,⟨Z1354,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1354,Z1354⟩,⟨Z2246,(R Z6474 u88 88),Z2246,Z2246⟩,⟨(R u60 Z3066 60),Z7160,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z575,Z4759,(R (R Z7811 u64 64) u104 104),Z575⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z6670 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3424,Z7356,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z7567 u88 88),Z88⟩,⟨(R u20 Z997 20),Z4961,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1833,Z5996,Z1833,Z1833⟩,⟨(R (R Z2676 u84 84) u124 124),Z6846,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z287,(R Z4043 u126 126),(R Z7655 u88 88),Z287⟩,⟨Z1193,(R Z5136 u126 126),Z1193,Z1193⟩,⟨(R Z2054 u39 39),(R Z6356 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2867,(R (R Z7015 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z472,Z4454,(R Z7740 u64 64),Z472⟩,⟨Z1389,(R (R (R Z5276 u15 15) u79 79) u100 100),Z1389,Z1389⟩,⟨Z2275,Z6534,Z2275,Z2275⟩,⟨(R Z3181 u64 64),Z7217,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z606,Z4801,Z7840,Z606⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u104 104),Z6735,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3500,Z7389,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z7588,(R u65 Z126 65)⟩,⟨Z1042,Z5001,Z1042,Z1042⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,⟨Z2757,Z6863,Z2757,Z2757⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4155,(R Z7674 u88 88),(R (R Z325 u15 15) u39 39)⟩,⟨(R Z1225 u32 32),(R (R Z5176 u106 106) u126 126),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨Z2942,Z7088,Z2942,Z2942⟩⟩,⟨⟨(R Z508 u106 106),Z4607,Z7761,(R Z508 u106 106)⟩,⟨(R u20 Z1415 20),(R (R Z5303 u15 15) u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2312 45),(R Z6570 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u96 Z3300 96),(R Z7264 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z714,Z4834,Z714,Z714⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z5678 u126 126),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2513 113),Z6769,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R (R Z7504 u88 88) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7530 u64 64),(R u65 Z24 65)⟩,⟨Z883,(R Z4899 u126 126),Z883,Z883⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5800 u106 106) u126 126),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2555 113),Z6808,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3864,Z7614,Z194⟩,⟨Z1120,(R Z5056 u126 126),Z1120,Z1120⟩,⟨(R Z1972 u104 104),Z6150,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2817,Z6949,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4219 u15 15) u79 79),Z7699,(R u16 Z364 16)⟩,⟨Z1332,(R (R Z5229 u15 15) u79 79),Z1332,Z1332⟩,⟨Z2229,(R Z6448 u64 64),Z2229,Z2229⟩,⟨Z3044,Z7130,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u79 79),Z4739,(R Z7799 u104 104),(R Z563 u79 79)⟩,⟨(R u29 Z1475 29),Z5475,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R (R Z6628 u64 64) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,(R Z7312 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,Z7547,(R u1 Z45 1)⟩,⟨(R Z983 u84 84),(R (R Z4925 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,Z5962,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6829,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z269,Z3886,(R Z7640 u88 88),Z269⟩,⟨Z1154,Z5101,Z1154,Z1154⟩,⟨(R u103 Z2029 103),Z6240,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,Z6992,Z2846,Z2846⟩⟩,⟨⟨Z406,Z4314,Z7724,Z406⟩,⟨Z1358,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1358,Z1358⟩,⟨Z2251,(R Z6484 u88 88),Z2251,Z2251⟩,⟨(R (R u60 Z3073 60) u64 64),Z7174,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4769 u15 15) u79 79),Z7819,Z579⟩,⟨(R u93 Z1497 93),(R Z5552 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6681,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3452,Z7364,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7572 u88 88),(R u1 Z92 1)⟩,⟨(R u20 Z1001 20),(R Z4972 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6850,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z291,(R (R Z4054 u15 15) u79 79),(R (R Z7661 u88 88) u104 104),Z291⟩,⟨(R Z1198 u88 88),(R Z5152 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2089 45),Z6366,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2888 u88 88),Z7024,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z480,(R Z4556 u100 100),(R Z7745 u104 104),Z480⟩,⟨Z1395,(R (R Z5281 u15 15) u79 79),Z1395,Z1395⟩,⟨(R (R Z2293 u100 100) u124 124),Z6542,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R Z3233 u64 64),(R Z7235 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4807,Z7846,(R Z613 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5618 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6743,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3508,(R Z7489 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,Z7592,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z5020 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6058,Z1940,Z1940⟩,⟨Z2772,Z6870,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z333 103),Z4175,(R Z7678 u88 88),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R Z6404 u88 88),Z2197,Z2197⟩,⟨(R u60 Z2962 60),(R Z7095 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,(R Z4655 u106 106),(R Z7769 u104 104),Z512⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5309 u15 15) u79 79),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2316 109),Z6578,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R (R Z7271 u64 64) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u80 80),(R Z4842 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z5694,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2517 113),Z6773,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R Z7509 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,Z7534,(R u65 Z28 65)⟩,⟨Z927,Z4907,Z927,Z927⟩,⟨(R Z1763 u106 106),Z5810,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2574,Z6812,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7620,(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5061 u15 15) u79 79),Z1131,Z1131⟩,⟨(R Z1976 u104 104),(R Z6186 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2823 103),Z6953,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4229 u15 15) u79 79),(R Z7706 u104 104),(R u16 Z368 16)⟩,⟨Z1337,(R (R Z5234 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2238,(R Z6458 u88 88),Z2238,Z2238⟩,⟨(R Z3049 u124 124),(R Z7146 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z567,Z4747,(R Z7803 u104 104),Z567⟩,⟨(R u93 Z1485 93),Z5480,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6636,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3382,Z7322,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z7552,(R u65 Z65 65)⟩,⟨Z988,(R (R Z4931 u15 15) u79 79),Z988,Z988⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,Z3991,(R Z7645 u88 88),Z275⟩,⟨Z1167,(R Z5117 u100 100),Z1167,Z1167⟩,⟨Z2044,Z6270,Z2044,Z2044⟩,⟨Z2853,(R Z7001 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z441 65),Z4334,Z7730,(R u65 Z441 65)⟩,⟨Z1368,(R (R (R Z5256 u15 15) u79 79) u126 126),Z1368,Z1368⟩,⟨Z2255,(R (R Z6492 u64 64) u88 88),Z2255,Z2255⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7187 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R (R (R Z4774 u15 15) u79 79) u100 100),Z7823,(R u16 Z584 16)⟩,⟨(R u29 Z1506 29),(R (R Z5570 u106 106) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3458,(R Z7372 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R (R Z7577 u64 64) u88 88),(R u1 Z102 1)⟩,⟨(R u20 Z1005 20),(R Z4981 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1843,Z6014,Z1843,Z1843⟩,⟨(R u113 Z2714 113),(R Z6855 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z4087,(R (R Z7665 u88 88) u104 104),Z296⟩,⟨Z1205,(R Z5158 u106 106),Z1205,Z1205⟩,⟨(R Z2133 u106 106),Z6374,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7039,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z488,(R Z4567 u100 100),Z7749,Z488⟩,⟨Z1406,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6550,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3245,Z7248,Z3245,Z3245⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4816 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5632 u106 106),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2505 49),(R Z6752 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3515,(R Z7493 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z159,Z3825,(R Z7597 u104 104),Z159⟩,⟨Z1091,Z5028,Z1091,Z1091⟩,⟨Z1947,(R Z6070 u104 104),Z1947,Z1947⟩,⟨(R Z2781 u126 126),Z6876,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4195 u15 15) u79 79),(R Z7682 u88 88),(R Z347 u79 79)⟩,⟨(R u93 Z1299 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2207,(R Z6418 u104 104),Z2207,Z2207⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7107 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z534 u15 15),Z4679,(R Z7774 u104 104),(R Z534 u15 15)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5426,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2320 109),(R Z6604 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,Z7279,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4861 u100 100) u106 106),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5704,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6794 u88 88),Z2522,Z2522⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35584 ok35584)
