import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25934 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 86871887822876) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 963869283820683316) (lf 44535120453701) (lf 44535120453701)) (node (lf 110016824881924623630630988) (lf 8707691955289546227748) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 109961364447366) (lf 819754099167117364) (lf 109961364447366) (lf 109961364447366)) (node (lf 16040583343) (lf 86868935114782) (lf 16040583343) (lf 16040583343)) (node (lf 61028331806735) (lf 1008923970718318670) (lf 61028331806735) (lf 61028331806735)) (node (lf 134706416615604) (lf 9003074085033454960744) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013723795) (lf 810734797835190288) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 900818886352863272) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 8560181037701221892104) (lf 778323) (lf 778323)) (lf 3490065)) (node (node (lf 10330428896601853558792) (lf 14362001424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 918828887621337132) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 9076626829067826954262) (lf 1990819) (lf 1990819)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 7516741648) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 774704905331245084) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 12214452278) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 107763280150566) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 24740957921293) (lf 112163272949836) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1008923971792142422) (lf 53331750395977) (lf 53331750395977)) (lf 135805122822326)) (node (node (lf 86321931657349) (lf 783720896249823248) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655833) (lf 12885426216) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 130851279847436) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 1279055281468375052) (lf 810731499300388888) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12819292319) (lf 11543642156) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 1359910) (lf 16443547813) (lf 16443547813)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 918820090991370268) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 12885590080) (lf 13758980235) (lf 13758980235)) (node (lf 62129722695761) (lf 8781587028970692018232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828892453707908) (lf 123158389325908) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573461) (lf 918821191039942686) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718215763) (lf 82472499068936) (lf 7718215763) (lf 7718215763)) (lf 14020088509751603462204)) (node (node (lf 47830836371475) (lf 11677319184) (lf 47830836371475) (lf 47830836371475)) (node (lf 864792845495992472) (lf 138546787287080) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054863) (lf 135249460641806) (lf 6376054863) (lf 6376054863)) (lf 3457325)) (node (node (lf 10551960982613777367054) (lf 8264952076524132401176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 963865983540903982) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1605700) (lf 16040911047) (lf 16040911047)) (lf 3539297))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (node (lf 15906218125) (lf 1134992876326518812) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871693) (lf 13690847308) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566579) (lf 114362497499206) (lf 8389566579) (lf 8389566579))) (node (node (lf 95667109314694) (lf 774702701744422928) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508503) (lf 1008893185466564638) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 6789149491433807593480) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326211)) (node (node (lf 118209782145171) (lf 918844280247222288) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466222563498) (lf 95669054717996) (lf 104466222563498) (lf 104466222563498)) (node (lf 123709958095056) (lf 82473304375316) (lf 123709958095056) (lf 123709958095056)) (lf 3350935)) (node (node (lf 55528894341157) (lf 83570400542744) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 8265006135112823734324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249672) (lf 1998964) (lf 15638249672) (lf 15638249672)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 864776894657396764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 123157382692916) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639757) (lf 127554355527716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (node (lf 12953444525) (lf 7527046288075924013086) (lf 12953444525) (lf 12953444525)) (node (lf 100949364644900102929465358) (lf 1135030259721961550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986896983)) (node (node (lf 46730922074131) (lf 918821190502694928) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 98963563118632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 134149546344456) (lf 1827037) (lf 1827037)) (lf 3408153)) (node (node (lf 1261038683667202056) (lf 138546787516432) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16980091037) (lf 11543363628) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 8560226081394077073430) (lf 7315693605) (lf 7315693605)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 1335312) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378424328) (lf 783712102706954268) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107132035209) (lf 1008906379606097974) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856897103) (lf 8707908129171172032550) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000834017446539126980612) (lf 13691543628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 8264952079822667284510) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418129) (lf 1135030259722092640) (lf 62127843418129) (lf 62127843418129)) (lf 7986815033)) (node (node (lf 702645114753925252) (lf 94563637493776) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825639465) (lf 13422362664) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 6789077437138304417806) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 121506572181645) (lf 1008889885857480728) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047702584) (lf 819750795330633774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 135251071254566) (lf 7047274567) (lf 7047274567)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 107212853329948) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 105563585773596) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162629) (lf 138551351017536) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657386792527921232) (lf 135252279214136) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 25839664226311) (lf 1597524) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702591025301) (lf 86867056377886) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771729391762) (lf 101164197019656) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980385985)) (node (node (lf 84023517546404981246148614) (lf 1135006070465789968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499763) (lf 14362001448) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 9002839848374808018958) (lf 15101321375) (lf 15101321375)) (lf 3277107)) (node (node (lf 122058542669966) (lf 8264961083723387158552) (lf 122058542669966) (lf 122058542669966)) (node (lf 1630403) (lf 11677581358) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1622086) (lf 15503777959) (lf 15503777959)) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 107214061027368) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 1008892085954936860) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1135019264605585484) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389566565) (lf 9003074066341757288518) (lf 8389566565) (lf 8389566565))) (node (node (lf 44531361898509) (lf 1008889885857349648) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957927) (lf 138549069316126) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 8707610875103090622472) (lf 118211661586583) (lf 118211661586583)) (lf 3482023)) (node (node (lf 118209782145159) (lf 112155823800336) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 810742498443296812) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 99517413499013) (lf 963853890657894424) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834057990151) (lf 8265060178308352278580) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 134155988795496) (lf 15906726091) (lf 15906726091)) (lf 3162487)))) (node (node (node (node (lf 1335431) (lf 107214061027344) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 1008892084880736284) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 864791189248278582) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 7305739406784581795878) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (node (lf 1573036) (lf 8264916051025648255006) (lf 1573036) (lf 1573036)) (node (lf 62127843434573) (lf 117655261069396) (lf 62127843434573) (lf 62127843434573)) (lf 65427854778423)) (node (node (lf 29139004497941) (lf 86868935032848) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 918834384642424872) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 6789068428839538032652) (lf 1827019) (lf 1827019)) (lf 3440925)) (node (node (lf 101715094446217) (lf 6420169582758764707864) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 1135001672419541036) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 114360215797796) (lf 15906709733) (lf 15906709733)) (lf 3457359))) (node (node (node (lf 13221568645) (lf 1008913529116033048) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 7379508363183486566428) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 109964048269376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503516619794991923246) (lf 7305793459875714990136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 13086916686) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 819741998834958366) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 5460866824533992112136) (lf 62128917192721) (lf 62128917192721)) (lf 206716105818168)) (node (node (lf 810733705035423876) (lf 11543085072) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4362543129) (lf 1135019264605519912) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 91268994875406) (lf 15101304989) (lf 15101304989)) (lf 3211559)) (node (node (lf 120958896808076) (lf 8264916047727113371672) (lf 120958896808076) (lf 120958896808076)) (node (lf 175926223028280) (lf 864786791604420654) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798663) (lf 1507384) (lf 7986798663) (lf 7986798663)) (lf 3539291))) (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 8265060165114212745244) (lf 11611234469) (lf 11611234469)) (node (lf 100344237589254090412032012) (lf 13422461000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577896691) (lf 9076870042139403075640) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789794827) (lf 15033983072) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759972) (lf 1134993975838097438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 127552476479496) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1835200)) (node (node (lf 87421443301511) (lf 100061195714576) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 138546787516456) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 8781587005880947834894) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522869)) (node (node (lf 417827) (lf 900803495874592792) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 117659421818926) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161893) (lf 1704016) (lf 7584161893) (lf 7584161893)) (lf 3162479))) (node (node (node (lf 40134926016521) (lf 1335336) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594819598) (lf 10469900316) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852433461) (lf 8707908152260916215888) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035389073414974177288) (lf 774704900767711248) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802505339063) (lf 918828887084204072) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 8560117987306438590472) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 13690830864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 819749695416352812) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 9003056024455457079316) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 1026915284114751620) (lf 10201464856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 963869282075787316) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930667) (lf 135256305746036) (lf 68727060930667) (lf 68727060930667)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 13086867472) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 7527046286976412385308) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 109963377180726) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598572) (lf 8781478932684030279718) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944059559947) (lf 13423370312) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 7895990176750040891422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523123217) (lf 15033172052) (lf 44535523123217) (lf 44535523123217)) (lf 135805928259798)) (node (node (lf 46732801187861) (lf 5234819088) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 100063074762792) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 101164465455116) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 828746454143238280) (lf 7895918115857467949080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 117659287601196) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 135250937036836) (lf 16443613413) (lf 16443613413)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 734173611149213724) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 98966515908636) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 105558754050112) (lf 5302231115) (lf 5302231115)) (node (lf 16040902830) (lf 8707755016679445807160) (lf 16040902830) (lf 16040902830))) (node (node (lf 774704907278172292) (lf 639011) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 9298023791147809767454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027423944) (lf 78074452492296) (lf 14027423944) (lf 14027423944)) (lf 1711436585663037532)) (node (node (lf 17044108140551) (lf 95663149137936) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107974297) (lf 7516831784) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 1163278) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 1288063580368977934) (lf 95667712540696) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581245) (lf 918829987132964910) (lf 1581245) (lf 1581245)) (node (lf 16577798375) (lf 134152767569976) (lf 16577798375) (lf 16577798375)) (lf 3440993))) (node (node (node (lf 10134610055) (lf 878297595452440606) (lf 10134610055) (lf 10134610055)) (node (lf 11611185293) (lf 85767544750108) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 123158724870216) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880243) (lf 114362363281476) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911371) (lf 1597552) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 1134993975838146590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509764628) (lf 6125057697579801018376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3219847)) (node (node (lf 118207768879239) (lf 105558753935376) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 783720898397323308) (lf 1548459) (lf 1548459)) (node (lf 193520556818512) (lf 135249460641806) (lf 193520556818512) (lf 193520556818512)) (lf 3178809)) (node (node (lf 1466531) (lf 918817894384107544) (lf 1466531) (lf 1466531)) (node (lf 1026932878649893058) (lf 138550143057966) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108541542600) (lf 134154378182736) (lf 128108541542600) (lf 128108541542600)) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 11677319203) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819226791) (lf 918821190502776862) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 13691125836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664461493) (lf 135255500439656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 1134992876326060048) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 1135001672419213352) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 107761266884616) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244303)) (node (node (lf 13745439023113) (lf 138546787237904) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 864785691690139692) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 114359276273686) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 30239724216359) (lf 7084261378811794538524) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 1008905279020630068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930637) (lf 8707610890496253411364) (lf 68727060930637) (lf 68727060930637)) (lf 3219847))))) (node (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 774704900767809564) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 117659824472116) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630434348) (lf 8781478931584518651940) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 109961364447364) (lf 1008913530995081268) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040452239) (lf 10603528222) (lf 16040452239) (lf 16040452239)) (node (lf 61028197523471) (lf 117655261069390) (lf 61028197523471) (lf 61028197523471)) (lf 1135041812513980596)) (node (node (lf 14161207443) (lf 819741997224149008) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 98961281417256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 114358336749576) (lf 778315) (lf 778315)) (lf 3522833)) (node (node (lf 1261021641035644936) (lf 123152819290128) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16980091061) (lf 8265060173910305767468) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 107762206408726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 13087146000) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 94568469331996) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 12214501430) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 8560226090190170095654) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 112157702848579) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 7379508364282998194206) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 123159664394326) (lf 62127843418185) (lf 62127843418185)) (lf 1112522164304265398)) (node (node (lf 99516339658901) (lf 819749693805658128) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542185) (lf 1008916274136809512) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 8707800028486463782924) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 1279072873654419468) (lf 819738698689347608) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819226783) (lf 138550008840236) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 127554489745446) (lf 15369543845) (lf 15369543845)) (lf 3359063))) (node (node (node (lf 1543577607) (lf 918841536836894748) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964965) (lf 7527136358968959959068) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 117660629778496) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1657386792662171752) (lf 127555697705016) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171471) (lf 13087146068) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 7896125284738862252062) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 8707538817509052563464) (lf 5704933395) (lf 5704933395)) (lf 16980549869)) (node (node (lf 47830836371463) (lf 900818886352863248) (lf 47830836371463) (lf 47830836371463)) (node (lf 105565532897432) (lf 688168) (lf 105565532897432) (lf 105565532897432)) (node (lf 6376054815) (lf 7674674275065304383502) (lf 6376054815) (lf 6376054815)) (lf 3359023)) (node (node (lf 104464276177038) (lf 98966247473176) (lf 104464276177038) (lf 104464276177038)) (node (lf 614467) (lf 1008901980485697582) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 127556503011396) (lf 16040911015) (lf 16040911015)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 10469670940) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 963882476215369804) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679221) (lf 127556637229126) (lf 7852679221) (lf 7852679221))) (node (node (lf 95668115988618) (lf 783709901133381648) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 7674593206973476683784) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3350935)) (node (node (lf 100615985488007) (lf 109956397858832) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 7527082324569524437036) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 101165002326036) (lf 876645) (lf 876645)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 10201186328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 15638233288) (lf 2015350) (lf 15638233288) (lf 15638233288)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 13086916643) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 900805692213231644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 1135006070466281524) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 8707908128071660404772) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 1425580) (lf 774706002561171486) (lf 1425580) (lf 1425580)) (node (lf 100949364644900102929432590) (lf 15033172046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7986896951)) (node (node (lf 29139004465171) (lf 86866653331472) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 1135006070465789992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 135249057988616) (lf 1810643) (lf 1810643)) (lf 3424537)) (node (node (lf 84122774184073) (lf 917520) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 963864884029325356) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 127553416003606) (lf 7852564549) (lf 7852564549)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 548880) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 7895990175650529263644) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 123157516910646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856897071) (lf 8781695105466144456742) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293049483) (lf 13690830915) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 810734801861902366) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192777) (lf 15033303136) (lf 62128917192777) (lf 62128917192777)) (lf 7852597305)) (node (node (lf 810733705035423890) (lf 1008900880973791248) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825639449) (lf 112155421147176) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 82472901722126) (lf 8389369885) (lf 8389369885)) (lf 3309861)) (node (node (lf 103364630315148) (lf 83570400231448) (lf 103364630315148) (lf 103364630315148)) (node (lf 1441187619047702584) (lf 8264961095818015064110) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 107764488110136) (lf 7986864231) (lf 7986864231)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 107212853379100) (lf 2617368583) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 900805694897848348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986896947) (lf 8707908139066776682552) (lf 7986896947) (lf 7986896947))) (node (node (lf 25840603766799) (lf 14362001443) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460757) (lf 963857187447881758) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 108860778528776) (lf 46734814781461) (lf 46734814781461)) (lf 2064608)) (node (node (lf 87421443301523) (lf 12080021520) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 123152819290152) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 107761669537806) (lf 14967038111) (lf 14967038111)) (lf 3375413)) (node (node (lf 303139) (lf 100065759117336) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 95665028497454) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 127556637229126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195245))) (node (node (node (lf 13745036271621) (lf 123158389325864) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049777679) (lf 9298167905236374257692) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 13690896460) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566549) (lf 127557308317776) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361898505) (lf 83570400100368) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957911) (lf 819749693805658152) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 7305739390291907379208) (lf 135804116164759) (lf 135804116164759)) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 1008918473160097808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 9297969755648862617644) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 9002839851673342902292) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 918833287546896436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772246187) (lf 135255500439656) (lf 15772246187) (lf 15772246187)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 100059182293008) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 85769423487004) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 864791189650931766) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307497500845) (lf 7674674288259443916838) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 14362001492) (lf 44535523155985) (lf 44535523155985)) (lf 13798700558169410289718)) (node (node (lf 46731190542357) (lf 1134993975837704208) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 100060793061416) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 8559955859918876213260) (lf 1728715) (lf 1728715)) (lf 3473693)) (node (node (lf 828746454143238280) (lf 702645109988229144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 11543412780) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 1343524) (lf 16443580645) (lf 16443580645)) (lf 3539279))) (node (node (node (lf 10000375941) (lf 10200834072) (lf 10000375941) (lf 10000375941)) (node (lf 7181033515) (lf 8264952078723155656732) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249747592) (lf 918839882737614912) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040935654) (lf 7674737348549831868472) (lf 16040935654) (lf 16040935654))) (node (node (lf 112710479093893) (lf 117660831105102) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 101553901350691461298487368) (lf 76974940848136) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 206716105719864)) (node (node (lf 1237015) (lf 819750793317302288) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 13690830888) (lf 3825541145) (lf 3825541145)) (node (lf 16980353229) (lf 101164599672846) (lf 16980353229) (lf 16980353229)) (lf 3309863)) (node (node (lf 990895282651824268) (lf 94568200896536) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 175926223011896) (lf 9298023799943902789678) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798631) (lf 127555697705016) (lf 7986798631) (lf 7986798631)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 11611234445) (lf 918820093407363100) (lf 11611234445) (lf 11611234445)) (node (lf 100344827885064449117683724) (lf 117661166649416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662547) (lf 108864805060676) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794823) (lf 138551552344176) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857885867424759956) (lf 10603839518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 129751499767816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3162371)) (node (node (lf 100615985504407) (lf 1135007169977434128) (lf 100615985504407) (lf 100615985504407)) (node (lf 1414164371881738282) (lf 917544) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1585320401457348688) (lf 127552879132686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359031)) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 123156980039726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 127557308317776) (lf 7584161865) (lf 7584161865)) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 1597480) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452199) (lf 138548935098396) (lf 11745452199) (lf 11745452199)) (node (lf 8707800064226900869260) (lf 1008918474234003532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329300565) (lf 129757942218856) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1225023080250851340) (lf 864776894657298448) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107859607) (lf 963864884028997672) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 8707691939896383438856) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211529)) (node (node (lf 7896026205551489900678) (lf 5637783568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107757) (lf 819749695819005996) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 91269531746326) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 1026919682161262724) (lf 138548666662936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118210990497927) (lf 1008905279020580916) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722712141) (lf 6789149506826970382372) (lf 62129722712141) (lf 62129722712141)) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 5637693456) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 774704903452196892) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 918834387058524214) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 9002839861568947552294) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 24740152582155) (lf 112155421147203) (lf 24740152582155) (lf 24740152582155)) (node (lf 12282405043) (lf 8264925058224903012382) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 138546787516500) (lf 62128917192783) (lf 62128917192783)) (lf 135805928259766)) (node (node (lf 86321931657363) (lf 123151745089552) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 1135007169977434152) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 114358605185036) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 101165338640520) (lf 8264852997332330070040) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575599) (lf 1008900882047959084) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 101166210285606) (lf 15906676933) (lf 15906676933)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 878288799225069596) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 7084369465202851627036) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 1135012667535769664) (lf 7181295691) (lf 7181295691)) (node (lf 62129856946281) (lf 8781541992974418231352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918820095354028164) (lf 1335374) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097868) (lf 81372987424776) (lf 15034097868) (lf 15034097868)) (lf 1711436585663037500)) (node (node (lf 30238650343447) (lf 1008901980485435408) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 639016) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 127552879132686) (lf 6510338135) (lf 6510338135)) (lf 3326251)) (node (node (lf 1288081172555022350) (lf 6715425574329711493144) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581241) (lf 918829989012013102) (lf 1581241) (lf 1581241)) (node (lf 15638257863) (lf 135252279214136) (lf 15638257863) (lf 15638257863)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 107212987547678) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 963856087936253980) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082829) (lf 13422690376) (lf 114912724082829) (lf 114912724082829)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 10603888670) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 6789140484234552836104) (lf 1761367) (lf 1761367)) (lf 3227907)) (node (node (lf 118209782161559) (lf 105560632983568) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 783720898799976492) (lf 1564851) (lf 1564851)) (node (lf 193520556802128) (lf 8781695092272004923406) (lf 193520556802128) (lf 193520556802128)) (lf 3359035)) (node (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 7084369478396991160372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638249700) (lf 1900648) (lf 15638249700) (lf 15638249700)) (lf 3375473))) (node (node (node (lf 83572078723204) (lf 11678277678) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745419407) (lf 86866653413406) (lf 11745419407) (lf 11745419407)) (node (lf 61028331806791) (lf 138552156323916) (lf 61028331806791) (lf 61028331806791)) (node (lf 138554908754148) (lf 134156257230956) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 10469212176) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 11543085096) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 8560172030501967134728) (lf 778333) (lf 778333)) (lf 3375377)) (node (node (lf 31337759301653) (lf 638992) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 1228822) (lf 1925315) (lf 1925315)) (lf 3293511)) (node (node (lf 88859811084653856798556166) (lf 7526983236581629083676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1135006070466052148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 9002758795676143108132) (lf 68727060930605) (lf 68727060930605)) (lf 3375485))))) (node (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 810733698323644444) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 1008905280094470196) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824868412175078228012) (lf 9002839860469435924516) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1006739467) (lf 12080930868) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 7084324430306089467934) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 14362001486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 138554908639412)) (node (node (lf 945853788350218387) (lf 864777994168942608) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925158) (lf 98961684070440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (lf 3277079)) (node (node (lf 1261038683667218452) (lf 1135030259721961488) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12684992669) (lf 112161729380396) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 108861718052886) (lf 7315726437) (lf 7315726437)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 138551552344080) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 6715398554930970476572) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455598217) (lf 8265105215404137693238) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929871) (lf 127554489745446) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 42334217707533) (lf 112163273179212) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 810734799580200990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 14362214486) (lf 62128917192781) (lf 62128917192781)) (lf 7986913385)) (node (node (lf 99516071190661) (lf 864785690750451728) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 109958679560232) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820701) (lf 8781695091172493295628) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 1279072875734867988) (lf 864774695634141208) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 864796144030826654) (lf 98967723868206) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074085041038983332) (lf 130853024677926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 89620667285532) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 864776895999770652) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171728) (lf 129754720993336) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 17043571204107) (lf 1335380) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 9298077834343338311710) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 90169080578056) (lf 16309215443) (lf 16309215443)) (lf 16980549821)) (node (node (lf 47832447049751) (lf 98961281417232) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532881048) (lf 1008923970718318632) (lf 105565532881048) (lf 105565532881048)) (node (lf 6375989279) (lf 101164599672846) (lf 6375989279) (lf 6375989279)) (lf 3506479)) (node (node (lf 122056462221454) (lf 7084369463003828371480) (lf 122056462221454) (lf 122056462221454)) (node (lf 680003) (lf 95665028448302) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 134153572876356) (lf 16577781959) (lf 16577781959)) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 963856089681149980) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 1008918473160163404) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329415253) (lf 130855172161606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95668115988614) (lf 900803493189845008) (lf 95668115988614) (lf 95668115988614)) (node (lf 93694038668630720082395158) (lf 1134993975838375966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 91268592222216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3416479)) (node (node (lf 118208171532423) (lf 109958679560208) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 810742496564248620) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1212436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 88255274414891845003001860) (lf 10201235480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 900818889037381684) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 129757942218856) (lf 7449976939) (lf 7449976939)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 107212987154448) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 918820090991149084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 12080513076) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 8781695104366632828964) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 105564055650368) (lf 13624254603) (lf 13624254603)) (node (lf 12886327468) (lf 774706002963824670) (lf 12886327468) (lf 12886327468)) (node (lf 1712209) (lf 917582) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 46731190509587) (lf 86867055984656) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 12080021544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 8707908112678497615880) (lf 1810635) (lf 1810635)) (lf 3375389)) (node (node (lf 101715094462613) (lf 16912449552) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 1008900880974118956) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 91270471270436) (lf 7852564517) (lf 7852564517)) (lf 3359055))) (node (node (node (lf 10000343173) (lf 1597456) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 783712104586002460) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 12214730806) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856700463) (lf 9003056034351061729318) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112710479093899) (lf 13691805772) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 138553498501216) (lf 53331750363153) (lf 53331750363153)) (lf 206716105818216)) (node (node (lf 810731505810817156) (lf 94565516541968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953443865) (lf 963882476215304232) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 8559964868217642598414) (lf 15101305037) (lf 15101305037)) (lf 3326245)) (node (node (lf 120956816359564) (lf 10200875032) (lf 120956816359564) (lf 120956816359564)) (node (lf 1441187619047702584) (lf 100067235512366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 108863999754296) (lf 7449927751) (lf 7449927751)) (lf 3440987))) (node (node (node (lf 4764852231) (lf 89620667564060) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 109961632350236) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 109958679609416) (lf 59928551661581) (lf 59928551661581)) (node (lf 7718199347) (lf 8781695115361749106744) (lf 7718199347) (lf 7718199347))) (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322458773) (lf 1008893184392675358) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 114358336749576) (lf 64327135043605) (lf 64327135043605)) (lf 2064576)) (node (node (lf 100615582834835) (lf 864791188308672528) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 1135030259721961512) (lf 516147) (lf 516147)) (node (lf 123160269340830) (lf 108861181181966) (lf 123160269340830) (lf 123160269340830)) (lf 3391797)) (node (node (lf 319523) (lf 864774696573861912) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 11677630510) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 134153707094086) (lf 1908841) (lf 1908841)) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 13087146024) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328842320922066958) (lf 123155772080156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566517) (lf 134154378182736) (lf 8389566517) (lf 8389566517))) (node (node (lf 1224988445433233416) (lf 10200743952) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 864785690750451752) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 7674674271766769500168) (lf 135804653068487) (lf 135804653068487)) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 112157702848528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 98967589650476) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 108861583835156) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 810742502000967812) (lf 1008889886931681304) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458493610) (lf 135255768875116) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 112155286855696) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 10469310492) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532530700077006856) (lf 9298023804341949300790) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127393965) (lf 8560118003799113007142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 909820592747806859) (lf 1135017068199903304) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 123152819290196) (lf 53331750412361) (lf 53331750412361)) (lf 135805995245751)) (node (node (lf 46732801155093) (lf 10603446288) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 963870381587218472) (lf 3825655861) (lf 3825655861)) (node (lf 122060556353738) (lf 90169349013516) (lf 122060556353738) (lf 122060556353738)) (lf 3490077)) (node (node (lf 84122707067016) (lf 8264843990133075312664) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 127554355527716) (lf 15638241477) (lf 15638241477)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 810733702350274588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 9298077853035035983936) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 108863999754296) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552835717) (lf 7516831811) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 100066161770526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553310987325458780586000) (lf 5534662808028219293704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 206715971502136)) (node (node (lf 17044108140563) (lf 864786790262095888) (lf 17044108140563) (lf 17044108140563)) (node (lf 94298575369917379513745432) (lf 117653516173352) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14832738461) (lf 108861181181966) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 105564793733166) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 129754720993336) (lf 6912794663) (lf 6912794663)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (node (lf 15906218155) (lf 9298077833243826683932) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 1008916275210747976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662515) (lf 8560181070686570725444) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863667727) (lf 917539) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 1008893184392724510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 134149546344456) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3187075)) (node (node (lf 118208171548823) (lf 12214255632) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 16912449576) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 130851414065166) (lf 193520556818524) (lf 193520556818524)) (lf 3424567)) (node (node (lf 1368227) (lf 918817892505059352) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 1135002771931398190) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161833) (lf 129756331606096) (lf 7584161833) (lf 7584161833)) (lf 3244399))) (node (node (node (lf 79791760605869319544422404) (lf 1135014320024813612) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452175) (lf 783713199668396062) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 130857453863016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023080250851336) (lf 85767141687312) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802102669479) (lf 1008900880973791272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 8781478916191355863048) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391755)) (node (node (lf 7896026205551422750854) (lf 123151745400848) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 819749697698054188) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 101165136543766) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 6346391615862070296604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 1135006070466002996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129722712109) (lf 91270471270436) (lf 62129722712109) (lf 62129722712109)) (lf 3539321)))) (node (node (node (node (lf 7158066364012550996100) (lf 13086916624) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 7895981168451274506268) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 112162400469046) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930401964) (lf 9076626837863919976486) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 42332338626571) (lf 112163272900684) (lf 42332338626571) (lf 42332338626571)) (node (lf 12148170899) (lf 783713204097630238) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412305) (lf 917588) (lf 53331750412305) (lf 53331750412305)) (lf 135805928128694)) (node (node (lf 99516071190675) (lf 7516520464) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772715033) (lf 12214255656) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389402717) (lf 1146892) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 101165338624136) (lf 86871619387416) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575583) (lf 9298167914032467279916) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 108862791794726) (lf 15906676901) (lf 15906676901)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 878296495806578716) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 819740899323330588) (lf 11745452171) (lf 11745452171)) (node (lf 99740291179273090748661770) (lf 12885540928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946257) (lf 114361557975096) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828891447050372) (lf 639043) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 900806792530427934) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097864) (lf 9002677715489687502856) (lf 15034097864) (lf 15034097864)) (lf 1711436585662906428)) (node (node (lf 47830836387863) (lf 95665028186128) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288703129) (lf 117653516222504) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338127) (lf 129751902421006) (lf 6510338127) (lf 6510338127)) (lf 3391789)) (node (node (lf 1288081174635470870) (lf 7084360455804573614104) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1597507) (lf 112161863598126) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 108864805060676) (lf 15638257831) (lf 15638257831)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 107212987826206) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 10469621788) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 138551887888456) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108019665060905138) (lf 130855037943876) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 783713206178758790) (lf 16913031292) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 963857189192777758) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 90169080578056) (lf 47834326425623) (lf 47834326425623)) (lf 3260675)) (node (node (lf 100615985488019) (lf 1135012667535654928) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 783720900679024684) (lf 1564843) (lf 1564843)) (node (lf 15101321425) (lf 9003074035555431710734) (lf 15101321425) (lf 15101321425)) (lf 3391803)) (node (node (lf 29140078370853) (lf 963853888912998424) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 1933420) (lf 128108541542600) (lf 128108541542600)) (lf 3408241))) (node (node (node (lf 900803497552822404) (lf 11677491246) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452263) (lf 963857187447570462) (lf 16040452263) (lf 16040452263)) (node (lf 44535523106831) (lf 138546787287118) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135041812513980596) (lf 135255903092846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013707411) (lf 86864103194640) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 95662746484776) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 7674737322161552801800) (lf 761939) (lf 761939)) (lf 3408145)) (node (node (lf 31337759301641) (lf 138546787287056) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980123837) (lf 9298059827641410191404) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 134150485868566) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 88859811120682653817520134) (lf 711654508668895260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 12080283700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722466349) (lf 7305739405685070168100) (lf 62129722466349) (lf 62129722466349)) (lf 3391869))))) (node (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 819740897712603164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 9298167918430513791028) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016824881924623227781164) (lf 7305793448880598712356) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9814001136676590682123) (lf 107214598438966) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 8781505959233624260750) (lf 7379472335485979164702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 123152819290190) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2023543)) (node (node (lf 1220629) (lf 900806791724777488) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 963869282075574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154291384394) (lf 130851011411976) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3375385)) (node (node (lf 1261038683667218440) (lf 15033171984) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16980091053) (lf 963864884029276204) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 114359276273686) (lf 7315693637) (lf 7315693637)) (lf 3440973))) (node (node (node (lf 2483200005) (lf 286736) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 7084333436405832597532) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856929839) (lf 135251071254566) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42334217805837) (lf 13690830883) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 810734799982854174) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 138552827412566) (lf 53331750395921) (lf 53331750395921)) (lf 7986913337)) (node (node (lf 99516339626117) (lf 918828887084204048) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 1135017065582231592) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 82472901722126) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 1279072875734867980) (lf 963853888912687128) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1581121) (lf 7527091332868290822190) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 134151559610406) (lf 1892455) (lf 1892455)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 85767142006812) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 8265006121918684200988) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551710789) (lf 12885819456) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662138960) (lf 134152767569976) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 17043571204103) (lf 688195) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025317) (lf 112160789856286) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 91268592222216) (lf 14430134419) (lf 14430134419)) (lf 1139544861982818492)) (node (node (lf 47832446984199) (lf 98961684070416) (lf 47832446984199) (lf 47832446984199)) (node (lf 516157) (lf 117655261069352) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 8781478919489890746382) (lf 15101321431) (lf 15101321431)) (lf 3522863)) (node (node (lf 122058542669974) (lf 819738700300075032) (lf 122058542669974) (lf 122058542669974)) (node (lf 1614019) (lf 1135002771931119662) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 114362497499206) (lf 16577781927) (lf 16577781927)) (lf 3309923))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 117658213859356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 112157702914124) (lf 130306155323533) (lf 130306155323533)) (node (lf 64329148440629) (lf 134153707094086) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9346855575561) (lf 83568118398992) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 10604118046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 8560036922513145774088) (lf 135804116164807) (lf 135804116164807)) (lf 3449251)) (node (node (lf 118209782210711) (lf 13422362640) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 8264952087519248678956) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 129752305074196) (lf 1892581) (lf 1892581)) (lf 3440961)) (node (node (lf 88255274414894044026257412) (lf 8265105198911463276568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687948871) (lf 109963242962996) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 130857453863016) (lf 16040960235) (lf 16040960235)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 94560953065488) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 85767544438812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 138550545711156) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 9003056033251550101540) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 105560633008192) (lf 11476787339) (lf 11476787339)) (node (lf 1573038) (lf 7895981169550786134046) (lf 1573038) (lf 1573038)) (node (lf 53331750412365) (lf 16912449614) (lf 53331750412365) (lf 53331750412365)) (lf 7986667575)) (node (node (lf 46732801122323) (lf 1008893184392282128) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 864791188308672552) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 78074720927756) (lf 1827027) (lf 1827027)) (lf 3391773)) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 94565516869676) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 101166076067876) (lf 6778560549) (lf 6778560549)) (lf 3408207))) (node (node (node (lf 11074084997) (lf 819744752580083736) (lf 11074084997) (lf 11074084997)) (node (lf 3020251147) (lf 95667980976156) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 138550679928886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503521126143666995246) (lf 9003074048749571244070) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552835723) (lf 5637783619) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 16912449648) (lf 62127843385361) (lf 62127843385361)) (lf 1693418338862825528)) (node (node (lf 810733704834072708) (lf 1135001672419213328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543145) (lf 1008918473160097832) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 90169483231246) (lf 16980386013) (lf 16980386013)) (lf 3162407)) (node (node (lf 120958896808084) (lf 7895981166252251250712) (lf 120958896808084) (lf 120958896808084)) (node (lf 175926223028284) (lf 7527136368864564609070) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927719) (lf 114361557975096) (lf 7449927719) (lf 7449927719)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 107212853608476) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 918820091528314908) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 13422411848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13651122103080490516530) (lf 9003056044246666379320) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 43433863553039) (lf 15033172035) (lf 43433863553039) (lf 43433863553039)) (node (lf 6936804533563976614036) (lf 86868935426078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 1114120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16913268928)) (node (node (lf 118207768879251) (lf 100060793061392) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 15033172008) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 114358739402766) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 352291) (lf 105563317338136) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 963865985285799982) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 135253218738246) (lf 7584161895) (lf 7584161895)) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 327715) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 1134992876326748188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132676) (lf 963882477960216652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564533) (lf 135253889826896) (lf 7852564533) (lf 7852564533))) (node (node (lf 10035389073414974177288) (lf 711654505045000208) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015777091735) (lf 900814488306286632) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 101164197019656) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 7896026205551489900690) (lf 1135019264605519888) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107765) (lf 7084369473998944649260) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 134150351650836) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 1026919682631049378) (lf 123155503644696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 135255903092846) (lf 1941613) (lf 1941613)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 5235040272) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 6715389547731715719196) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 105565330604086) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598604) (lf 8707691956389057855526) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (node (lf 7717937171) (lf 7084333437505344225310) (lf 7717937171) (lf 7717937171)) (node (lf 62127843434569) (lf 1135030259721961556) (lf 62127843434569) (lf 62127843434569)) (lf 135805189939383)) (node (node (lf 46731190509573) (lf 100059182333968) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558569) (lf 1008906378532012072) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 91268860657676) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 101165338640532) (lf 85772107743256) (lf 101165338640532) (lf 101165338640532)) (node (lf 4228243487) (lf 963864885774172204) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 134151425392676) (lf 15638241445) (lf 15638241445)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 9297969746852769595420) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 112163071557696) (lf 1663051) (lf 1663051)) (node (lf 16040935598) (lf 8560181064089500958776) (lf 16040935598) (lf 16040935598))) (node (node (lf 112711552966797) (lf 13087146062) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 7527136360068471586846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 6789041405042750504968) (lf 123709085556937) (lf 123709085556937)) (lf 2072701)) (node (node (lf 47830433718291) (lf 900815587817930768) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288719541) (lf 123151745400872) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353181) (lf 114358739402766) (lf 16980353181) (lf 16980353181)) (lf 3457321)) (node (node (lf 34636696838159) (lf 8264925054926368129048) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559225) (lf 109962840309806) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 130854232637496) (lf 16040927463) (lf 16040927463)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 12684992677) (lf 112160655638556) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114897932) (lf 9298167929425630068808) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880275) (lf 9002902928456405270596) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370723237347941498886) (lf 917571) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857884217955877012) (lf 86868935475230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 135249057988616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195139)) (node (node (lf 100615582834823) (lf 105558351282192) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 7084333445201925619756) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 134149948997646) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522871)) (node (node (lf 1400995) (lf 7896125281440327368728) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 11677859886) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047028777) (lf 130855843250256) (lf 7047028777) (lf 7047028777)) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 107214061568046) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452267) (lf 900806791724859422) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 123158993305676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576181) (lf 134155988795496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080250834952) (lf 85767544340496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 100617327796375) (lf 94565516541992) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 7305793433487435923464) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178765)) (node (node (lf 1253401) (lf 7516831760) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 100067101294636) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 108861718052886) (lf 1892515) (lf 1892515)) (lf 3211591)) (node (node (lf 1368103) (lf 6641539521041959993372) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 12080234548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129722662989) (lf 8560036937906308562980) (lf 62129722662989) (lf 62129722662989)) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 123158389325840) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 8264916049926136627228) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 963870381587415094) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298226494919463764140) (lf 7305793449980110340134) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944059559941) (lf 112155823800387) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308936883) (lf 9297942726354516951070) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434513) (lf 16912449620) (lf 62127843434513) (lf 62127843434513)) (lf 1112522164304265398)) (node (node (lf 99516339626131) (lf 327696) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655849) (lf 918839882200645672) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 129751768203276) (lf 6510321693) (lf 6510321693)) (lf 3473695)) (node (node (lf 1286173) (lf 774702701744554008) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 114360350015526) (lf 16443547845) (lf 16443547845)) (lf 3490133))) (node (node (node (lf 1105927) (lf 783715955829489692) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 819740899725983772) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1135012667535818816) (lf 15772262603) (lf 15772262603)) (node (lf 62129856913489) (lf 8560226100085774745656) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828892453707914) (lf 1597518) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573477) (lf 109961766567966) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 82472499068936) (lf 5839167571) (lf 5839167571)) (lf 1711436585126035516)) (node (node (lf 47832447000599) (lf 1135002771930857488) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532897460) (lf 7516880936) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338079) (lf 130851414065166) (lf 6510338079) (lf 6510338079)) (lf 3440941)) (node (node (lf 1288081174635470862) (lf 7896017195049270280216) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 95663149400110) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 114362363281476) (lf 16577847527) (lf 16577847527)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 1135014319085289502) (lf 11208417415) (lf 11208417415)) (node (lf 15906349229) (lf 85769423847452) (lf 15906349229) (lf 15906349229)) (node (lf 112713566560397) (lf 1008918473160114252) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 135253084520516) (lf 2007157) (lf 2007157))) (node (node (lf 86871016292486) (lf 83565568262160) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508519) (lf 117658348077086) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 8560027915313891016712) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 118208171532435) (lf 12885426192) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 9297942734051098345516) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 9003083042754686468110) (lf 15101305041) (lf 15101305041)) (lf 3506491)) (node (node (lf 29140078338053) (lf 1008889885857792024) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026930679425286276) (lf 100067638165556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542600) (lf 1949806) (lf 128108541542600) (lf 128108541542600)) (lf 3457393))) (node (node (node (lf 109960357789828) (lf 13087653934) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226767) (lf 1008893184392364062) (lf 12819226767) (lf 12819226767)) (node (lf 61029271347279) (lf 688206) (lf 61029271347279) (lf 61029271347279)) (node (lf 138554908754100) (lf 135256305746036) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14161191059) (lf 774706000279355408) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 11677319208) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 108860778528776) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 31337759285257) (lf 688144) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 109962706092076) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 101165136543766) (lf 1990851) (lf 1990851)) (lf 3457353)) (node (node (lf 88859811120685952352403462) (lf 9297870667660967264284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 8560118002699601379364) (lf 68726792233005) (lf 68726792233005)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p25934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e404482669ecb0f1c29683e08eab1fc43aa4f638d1e272a7b0c3c70b3e0f827afc5490ac13d7604480ba9eb7022406f4f5983ae08e400e4f5785be07f27aac0110b053d4e2da83ed87820fb273fce7f0d5639227a8c3c1009e0fba7a7c29b06c13d363538e42928f00ec09447958f2a252433589468f2b19b4338897c8eeb1dd43ca46f18fee1bc27a5c00f002a037a7a4c49b096224627a3c4cf1e8b20043cec7f10f393d0e2db85da9e830e3c1d54f3f86ce0eb23f7c8010d621b9e37387ee9e7b147435c43d3877e0f4a3bac7f70ee9078e0e581e28eb3194c28a472f8e5e1fdc3ac4f3b846e023c06e4f3781f604a279ac1c7074618da060c4390a36114205fc0bf000a030275cc3a11d7134d669a85549e570e5409d81bc9b9f0e5c06a81be9b3b0e3c7954d7786e617fc35f4d738aae34d61d784578f7a1efc3b5445388a613fc22b4d278a4e17e4754413189ca04ae3d2871c810704ac00381308103020c00180808db300ec1ed46d78de6000436c86d68e17023422d80bc85e7018417943fd8fe21c2a179c3c909de17141fe40e5808601140238041007e039469a8d771b3a09ec0ea8f311b96349c2e38dcf0d5236b417982069a4f3cc46e581d51e6a083c6d683010d52373a072c043008a010401f83c91e6e349c6b9827b0b9203941fe8f070a963ce61d081c69e6f0114020803f1b423ce479b8d389e7309ec69c4f3583aa3cd279bcf070b920f24072816707f93cd6179820c9e6710742f04f3183aa16f41054285811e0a1406e4f2f85460d82713ce250d52389a796c29b06093cae1b483ae9cdf38f473586a91cdd3ca66ac8f279aa61aa46a24f25878e074c01e801c9e47166c23483d89e43166c23483e087bb168c01e83dc8e4f1fe4393472d81fa0d82371c6e30e593c7e13c827306c13c6604880de87ef0f241fb4f0f87920fe2391c3c91e311a0e15f85a10caa1a0a376c7230aae1bb43e047199e1e1c6278ec4851e371ba438f45e78bce18ca78cc5c907f13c5e2e3820c9e2b03ec0b54f13896e1582788c5311d291e363c68f0f90121ed2786c3c907f93c2e74b85569e130f242e483fc9e0f07542e4820e9e0b14b425b84709e0720243c647cd8fd61f32780c6510cf53b1e29684708ea31bb43a84ec38b9208323d1c8090f451e4638787b68dd31ba43c8473d8ffe1cf274bcea50f6d1e9e3df87a68f4b1b9c3d24b7d8a6a1dce1bd81b08e571dcc3d9872a964f14cc23b4b258a6a3a5a577c74f0fe21c42525c5371495178e25b85e30c6e316c5db8c4f0c5a377a525c3890361282e336836f0d7927463a787f1100118e62b3869a8bc73b1c31c86c9096e14b41dd83b9051217842f18ddb1b62282c2ea833314963b0c4e84a0b94162c945938aef036217ec2338ddc912b376c3558db08bc722546ef85e31bc22f9c3368c5c8bc7178433f867d0af2160430c81ef1bb6178c6d8467f8ad619fa2f1cddd1b2618ec10f8b248bc317842b385e2912b3bec77e867d1bc22f9c3368895164e2df40f78eff865207746c74efd8ae615e43194efb8ace15a43194ef58e2a2012772c5bf0d353b1e31c84b70d923b1c62d47df8dd21f7a766c3711d993b1e2468c5d0a560dd41448b2916fe17542fd8ea70d7d1b961b68ee48c731b3431c84b70aba14b43728c31091a3b5c5268e97071206c40d78ef30e9a025c22d80ad0a2a03fc00e89671d8e030c02c805101e61bfc374876907620c3c198819b13a53b1e0e48c4f1dea2dfc7638abe9df30c3477bc35f050d3bce05981b08e9b075c0ec83608dcb12dc618852d0aba12dc31c86cd1de6378436286c3091a3bcc6f08291046e316c1b38c4f12ce2ca477a832f0baa0ec43b287690dca1ba43a686ff01e6025c13381db0b42178c6d98361058e0a4c15a8be69deb030c06681c9157d3bce32f8eed05213bc63538db09ddf110428a4eed870e18543634eeb8baa191a774c6a51bb53b9e028807f000a037a772c52b0cda1af2771c6e90dfe03ca770c7650e1f1ffc3874edf8fb60eaa380c76b01e61bae37587009dbb036c0e44edb8eca3b663ff874c9daf0f2c1e685149dab12fc2694ed3897e1392768c0b503d2099a753cea70c913b1e1b28ec69d9f17ec1264ecd8a5617ec35f4ecb85363a62764c0cd1d8f15147514e99846e0dfc1b047fd8a5606923edcea50ec91bbe1b985fb0c8a1f6c3ee86ef0dca1e343fe86bf09f63a62762c3811d87048c0d74ec192c603544834ebf836206b41c0812c9d7b0a541734ebb8a561af275cc153038d3ade2c985d89d6b167c1ef47258e4a3ac63fb872e8c7312dc31c89668f87035475a46398f8618e41d183a7051d18e62968abf189e03342a28ea306ca0d9c75846378c6e15c431c4eb58c5a34fa3e1c3b51861038e071800d01c91db6376876c8e8f1bb43a346d58daa1f0c2b24eb387460a32758ca4d1d2e2dfa757c39b0d993ab613787db0e8720243a14eab81f60072754c6450d7e3a9e3ee8ea58ffe1ff2751c3911d430ebc74fc1bf1d3b1d8c74dc8090e311c863df87209d3313fc2444e97816e3a561c281b09d270d9c1d780a10ed6069c38ac6eb0e293a4605081a71d1f03cc746c70f0ffe1bf2745c49b076714f42ab43b187660d1c1d84e898a3e0d9c0d24e878a7e0e440de4e858c5a191a2adc43f08dd15662ad84fb0ab13a0e18c838d0761) (q (ReplayFast.packedGroup 6 0x40a62cb9027805e07c2812c50b0eb106a6019812f03521452755c0591d551e662da81fa89af1d243cc84d6a04703f415250218dd21d72805c03503e1168e2d1900aa03f152c0e4501d8caa0a9280dc0390b420b340f95019806e0f6a80bc5a3007a0f8280ac7650759404e0108074a02303fc1e6500f8af215a4340500d84f60a2a805c03d07bd402601d830aa00f11543c4875ca00b163c1e95003887e17b2397c29b060d1bde2e4820a8da709441b040a98da61bdc05443358e5e0cd23afc79d0ebd40062d081f29fff0a6c1cf83069ffb142427a4ffb8ace07c27fcc59703e13fde28785609feb168c0f94ff38062109403f4ff18b4607c27f7c25903e13fb6029818f00f53fae01781ec9fd3015c210807e9f77015c7dd447982460e0429a81ae88e711cc28684789fcf155439d87b69fcb0a6c1674fe38b8e082a7cdc23f0b053e5e362867e9efb15c430b4f4d9df63d0a2dbc5b70f593bf6134828a983f2b2c09d8c1e9df30bac0b846f98a5a11ba06bc6f901ad3bce1bd81ae9dbb0e740e14ecf8742070a75ac05500fd3a462dc8f9e9a5f00ac03f46f98df21b6a44ac5110ac1170e02a85c2901315240e247ff80ae0fda3fbc44101291fc61cf8ef88fd734bc0748d148deb3e5c37a47e79dfa16fa3f0c3a11eed1f5e29881ac8b8709f42e1820a87f717241fd47599dae1d623e4c3711d211f1e2d68f9a8f7f0dcc7be47bd86e63b3a3d9c8951bc11ec6015807a8f5f014403d47ad8b22176a3d5c3c71d691ea63528f4c8183123c06041ff8a6a3bca0f3c1cb03cd07960e581e4839b07340ff43ef87820fba0fdc1cd03f51dbe1d18edc87d70f041f547578ede1d5a38bc76f0e2d1c0e3b787028f3f1efc3de478b8f7e1e7a3b0c7bf0f151b763b086dc8dc31d8437046df8f661b7a3bdc7b30ef51e263f087888eff1f843bf47378fc21cda37fc7e10dfd1d3e3f8874e8e771ffc39d47398ffe1ce2043c7ff010d1e163ff87848e9320243a4475390121d4a14cc7d7053110f63f5843c8f2f1fac3cb46d38fee1b4a327c7e70c9d15963e485648f031f1c2b245078f62141a3afc7ad0a0d1d763d785068e931ea4283473b8f56141a21ec78108790d4e3af83528e731d741a942998e920a6211ac73904691b7639d823480031b7400046db8db60002369c6d300011b7e36f80008dc31b840004f938d8616647c94fe18af218627efc5c107e93d4e2988f5e8deb013c37a42d987920b62791c04f1ea5373e2a28dce8db30f1c36c4f21878e3c8a264c3c71e410a1602d828484170754105420983aa0822221c3cb088507d60e981f483e7074c0f941ef83a607ba0f8c1d303e1081e0ea820687b70f1c1ed43e1878e0f821fdc3c907f50a960ec82a4879b0f3426441ed83a607b275dc3751d750f661e383d88603017c18047f98b8a1fe2783c0631e0d0f761e383dc9ddb14cc7764fdd86be0d741824fdb803a15d41054fd9829600727ebc2c106c13f5602b8f0c9fa7015403d4fd1851e3a641484ecb873e3b2a7d4c0551f511cd63b087349f9f0eec1a24fcd888211d2174c2e906c13c5e0288f168b7f16fc34c4fc980a63f227e5c171002a03827e4c171000e01ea78bc07b000a0382180c1d506023c5a17ac1d505ea171c10446218a6a18827d4c1d51f513f1e3db879b8ffe1e6a7e2cee107511d663ac851502061322784c0631e113efe07f851483fb07340fe4f9b839a3efc1358f9a841f017c0ea8301041d3e962cc8fa49f8701747864fa98b8e3ea23fcc3c900c213bc1fd43f98792015c1fc47cb8ff21f2a3eac7eb0fa91d6e404875b06a5177e2dc85df0ad61a6a7e0c37f05ad3efe2d6848307d93ef6328869a9f770f242dd842107f13b0e0ea8ec287bf0f1c1ef4fb98b263eb27dbc5131f6b14442784fb384ea0d82161c2c305760d82132c2650c313d5e0e68f569f2f3e5c3bd47d1802a001c05c446b88d6117c28a46f18de21f427d8c15b03353ebe36186cc85ff0be417f83608f8b1fe43e285649f5b16e42ed420d83aa08323f4c7f70fd13eae2dd84190b2a177a7abc5b31ead3ea617a820c9f4f13e430b4fa58ca21b0c33d4fa38e1e1c6a7d0c23f06c13e7e32886989f3b16f42ed46f5839a16d40fe40878dea021a7cdc77b1f2e07ea7ccc25d04a60d827cbc7b30e653e56288846e9f27186427cc5790cf513de27b850f09f11c8e03187229d6b19442cf858286170f1c75a430986120d6c1854f9180561a827c7c67b053e19fa37cc7eb0df13e36003800302d53e2e001816c87eb0f241fa47058fae1c1216cc05d07f10b5616c835705a93e262a385609d87018c7614f87805601ec00680bc9f0b36c40b9c17f1ac905be0b9800f02dd3e0e7c18f851b2a08746d94f858442088c6c74f8399a2332410f8cc49f03074c01a81ec9d7f0ccc19789bc8d0b35946d8817b1af519fe33f86848c4300540568ebe8c3b18842b4861c9eff12dc29684789efb149c0528d770bfe09347bdc8030e831f843a04f79845a09ba377c49f0ddd3dde2a481c89eeb14bc3664f7385e20bb41b04f6f873e0c0a6a2cf6f1a893dc607d816c9aa3127c6a84f6f9aa61aac6ab4d51819e18b46a84c5f893e12c42548c5e94a302945284e6d9cd639b43558e3c9edb03ec0964f6b81120382350c08901791a7634e85730d413da630a86ca841f171c1074f6781c2) (ReplayFast.packedGroup 6 0x36c8d24761a1361d848bb4127824e43628dfc31d237d470e065839722dd470669990b71b3546fe0fc8d9aa37b3bd475d47138e821c4a8ddd0af237307240449188a36f19ec16951b5823e049c00e51b39d3a06e28d8cee1075d46be74e83aea2ef149c2ff9176a35b006406f51ab888246228d4c49f01e9469e1af835905a1469606c801ca3470b4416991a1807207c28cfc5fb1705467624f906ea3370a7400e47219b9e0e5c39051998a6a06ca3b7c535070207fc0d7876f0c42465e08f801c8dd71bac3b55193835e464c0d84f9b8e9a3e6c1b051958eca3a9489c5193806602f28c8c1b1035e00cc350518f9dc20ec28c6c29f06c1462e06580cf1599446e88d8f2aa313071c0e4805901c1461e01b83e0a30b00540b851838cae160a8c0c09701ed3f5621a8fd5085545fe02a8206a2fb03342a281bea2f709ac11351798c46191a8bbc0a522eb124c84c5173814a03ca8b8c23b200545be2a181bea2db0e440df516b819a3a8a3dfc36921361efc403834f22d31db41d7516787420d827f7c0351fdd45960a285430379458e2fc84a91d4e42aa8b0c76d228142ae2fc90aaa2bf14ac869515d9d9a14ac77a90d2a2b70d7c133515984ce08dc147515782460e040d95155870206ba8a9c0a5220140962899024a1cb14f4872504786e2411a8a8c51909a518860028620a1b7167c86d5105891e4412888c543222142a619490a8a0db0e04836505986da416277cc1011df10a660e88298846b073c11a46dd839e1b7221ec3c3087944de1b8910ea0570dd489b4d2f80ae34ba802c02920091e6602787989cff014c8154e47873a3dda352ce7f0d4a1aa472342638b3a098a80ec2c120393e9e2cf8fa69fe300f47f843fb80c60fea8a7c39d21e5453628d84a50aad443e294910ea29714a41d68ee1221d45260d8910b017941ae1ba852b0e1e3a940d2906b1d75451e291811306ea069286dc3d90a6a436a8a2c52521a511a62948468a0f70e1483d51438a76147c2aa514186620ec2098c13103790c5e18b83b0a27f06fc81680f4a27b150c09e81bca277054c1d08302a2730da482a51378a56069a234c0a3034d098e01a826303e9117622e84690a2918be2f2862ea03b03f480e4d2f883e34ba7d3c03b07c13b062cc8fa6926f3b0449b47c7809e1f1a7aac0131ea944d678586bea25300d489451338d860eec3665131807a1c92897c15b032d44b60c5807aa25716dc14351298b3a098c0f851278b7a1eb2892c41b00fd42b6017872584b642b20f1c72503c5448e01980b8a24300ac05d511f8506038a88ec52b06ea1afa88dce9d07591bde03186f6a2331d043b451098072442288bc3c7079210c288ac53f21a9444e1c883aca22304f40dd510f814e069a823c48f0a36029c0d390472209443628f9058a217292c01990c082cb057c0b2801ca2130b348665107878e0f2c23751058a364262881c6770cf2160a880c06d01ed43fe1d0854b02ce071a87ec5730ace1a0287dc435085a16ec78650f98a3e434a87bc3a102a6070a87ac54b02aa0712879c54b02aa071a878c3a102c6070a877c51f21a643b63c88554a1d7127429e90e98a3e434c873c7910aad4396066849d037e438e38c8558a1c3156407990df8e061f0286ec07101ed436e2cf900907be436605981b2a1af144c28884f4a1ab06fc127c7190aa9092e127834b0495434e1b880a1034d434629f8aba8fd30e7436846938ee21fa4349509d8a4e40f484e50c18a6e43027c7cf8f059d433e1b2909e93a3274415c474f90021d3c85850cd8b4207d2861c537218542be1c090ae9aef146c7858d76a19712fc3a450c982b2066a863cea520a143162988ec4a187048c860c389035d42a633683730bf61aec40088030e9e1d04854474b8ea61d2a85fc5c7041142f628e8a0aa17708b43df50b9898e04124b1c49b12c542de02d8206a16b19ac25f9095a12a2002859c7510d6942c61b581dd06520ae2857c123035542b62ce81f0a09309bc8248488a0d7041c83550ab8a4e1afa07fc0ff0cae0f32853c097214d1c86390826e8e8b16740f747218e421d12854c1dd04920d4415a50a7820e06aa852c74304dd428e28c8550a14316842ce86c6a13f08b4126509d8bfe149c360509b8a4e35da84bc73d1db2425a84cc43908a9425e1268351056d1d463a887f4a12b1e74269509384023dba848c6df0f01423e4039050a11b0a6c169508b8b360f7a844c2b71db24052843c1330611421633a9070a1071f6c35f50818a2611d283fc761089d41f62ea86b2a0f714c478881af006602ac08d801ca0e30dbc83847558eaa1c7283cc531035d41de76f9060a0eb134c3c587f28f431c5c3d050738eda1fd2838c2b70e9e200435e506f8baa1922836c12305a541ae32f82d2a0d310e42445067912a11d2832c3290ce2175472750638f3e1542830c5231415417e78d8488a0bb152475c505b8b8a0fd282cc1110349415e7528a0aa0ab148c33586bca0a7140c22a50518cd63aea537c5ff14dd413e2988ef2a09b411c228504b8b7a0822824c7470f25411e3c48712a08b17141fc47618ec22012821c5a103dd4106400903f8dce1ad281ec8030f12115281dc70f0e1140e601c81eca06f1ba424250358b2e07ba819c5310ee540c629881b0a05f01841fb502d8dfe1c7a174c39f05d20a1a815c18b1ee1))) (q (q (ReplayFast.packedGroup 6 0x477c8054c29a522484c05e49c986ca09324cdc9c913be49d44cd806d14fd06060c08c28a52f000c094486b87061674363483190620ccc43552959e6e49da949c3830016440c891c2d300720b42805d123201547ee62f91fb18e54a460068003017949ee57189ef169e322c036927aa51f006400580b8a5130e8c944528d814229b2945c03108e54a2691580db00a6070a943c18b250b49dc01782cea5070ffc802528183d60a4293fc0bf14a2346293ec5930cf627b62b985da830327b40dc8180a41317fc63949dfa412277a93cc23d015a1fda8e0c38d07511aee12186ba837327b40368b4a83032d2c5708c87072a04ec9378545019a1c748e081b907fa124c04b818124f231ca93dc545019a127c8e052798a6a041c0d941b981da40b40dc47f587fa1c72360c5fb0d811d5e3ab87f49ef7171c34f4b1786e617ec3de8f7b0d7526a61048b17064226a293bc2cf24b207c27adc0511eb549d6066849f1dc649ba939c5710c3149c60b1815d003949be1ca917c9707000c0704a5194a2287c0518b82a4db001403d526b8f6200ac00680b8939327240368b16a4d3014c3d850cfa19e497a528c0a114a1049e29a8381024d499e38790d2a4cb29b44f781131931498e32886390cf549862638514a4bf0d941d74183820e060a92ec71d232f0ff40c24621870214d423c81ff0c42465a377c62d019e1bba8cbd19722a9496e1998188a017496480582cea4b30b3c2d082d2a4af1e143cd84510a0a133a360c373049a3dec36051678536459a390c22d0e4145ce2499172a4ab0ff40c29253820e43022cec2d10b3a468a928c37320a9493e04b8b7ca49b1444279524ba05a03b2924c02d025105ae02c816aa48f0ccc036818883030c740368180a48b3b848a05243875e3b8479d52418fb60eba91fc39d0391423e089908ea47b0ccc0c3523b83d60a2a390c62d0e4148ce34784bf028a139236bc6d700e946f68de915e97572eac1834ce794da02845cf4cd999c2336410f8ce6a44b33446648d9b043636ca911c0cf01e5488622a850509a5485e347920d897e04c62a18130a4170dfc86082c923913a3674680f6a07740ec0c44f3b8a4a3cea8f2c36723c9480e3d8802b241547ae29b90c105921b1a8e4c5371496098436351c1872a44fa8bfc2131b3542fe29283671e77044c0d24da5842a366a694c0950a1a1b1a0f5c1eb0da126de0ab909283d70eec0f546d382263b520f5c28903d50b862ba857b0c650a1618f8c2a83d72d3c14286cb06fe07ac1ce82e10da60a6c4db83612442366c1288cb5a44a3322369c20924663322170cd292406014c1af87b100f607a401691ea84130c7c19989c883d70a141bf83b504120a6c0f59217196a1b4a0f5c29b06fe0c14918920303d63cec6648f9901ce34620f5ccc503d63342104d22303ee082485f90b7040e45fc2de805f05c10a16142839d169e3694615829b136e44ea6d2c2db17a607e46558da52382175418f8db29b4b159c1048da4a38307e47ce920c850b47041da8c2b169e2b8c14d837f17a6234465580cb0baa472465a82851a75472614d923102ae05348e44cb58b7a32d28e0cae305b62d3c5e980cb03f20c7c8e0521d8b72487434d52398146068a91bc5110156025291ac37508d148be917871c8ffb0dd43fe51a9819a46a2919c06d13dd33f62018cfca4630a6c181522f87fa061a8eac3750a564752916c1c700b20722915c07b0f6200b40d54f6b9ed6070a65ac5db06fe32d28c5c05302d507ae0f58fac996b07ac2c982d0936f0a6c4db830703862eae2e3805b041526de14d837f02a6058c9018f310da71b4c7c142e185c226dc5d5806d063a3322170cc2b231632d48e082e11a81423e1ba87fd0e2e423a911cc2b244626dc54d806d063a04ec6ba8cc924533e34029807aa447488c6cd831d13dd489e1e68514a44b084c6c7522383f230aa910c6d3198b331410e82171b1933166638211198933469108219042e3342910cda30446331a90fc7a11da918ee6ee8ddf0c76376a90ec56b0bb5369631b8da5243718b46454d2d853a0d82694cf17038532d665a8d29044634b2901c37f00a6480c03d5219843e363290bc37f1fa6480e0f49202a42b07e418e8ce08fcb014c0b847038e061f92142c28506c147261bf8361239204947ac4f3b9a660d8402c8f3aa427001c0b8521180aa3f8a907c0550419483618f8d9aa417003405d520980da2cda903c06f03113c1e85f8f07040e017c27b5205871a0c641d65203805a0b3a303c3690d79180e3b183b08ac7181c2b18602a40305540cb51ff867244ba8fec5ef049947e624f91f8a3f7124c6434c6d895231b28fcd17d019a3b8a867d119219d47de1b3838f23eb46c423451f39f4611a28f8c4bb1b5d47ae1bf91eaa3df028c74742338466189c13751ed893e03ca8f5c2670d860b528f4c35d04cd479e1b38468a3cb14940d351e383f2089a8f0c39122f9477e11e8360a3bb05648edc3f309ed4766285851308ed475e19783b0a33707648cd51d58d7e3bd481545178a2e3b128e9c23b06c13f6637580f482a305447ec51d18cbe0b528cac369232a0eba8e7c05100fd466605b9198a39b019c0c951cba3621ff28e4c37f06c20b3c0f48f589d43150c7504ee39dc61c7a8e3ce9d037947160ce819700a601fa8d2c397037d45de14e8e98a1b3) (ReplayFast.packedGroup 6 0x30ca4b4c51b0a3225a21eec15b24610f661ee83d90db2167c16a51498a6e292c04491488c3f3c0416844f98b3213e430f52d38b26165c16851eb870647aa61fc51d0a3230fa968ce9d24bd4b3e5248c370146257a966d0ef16f51e2e3c5876aa597147c28d8519149d4b2628f8519141d452e1b8914aa58f43fc1a152c5a11e31aa961c38322061b1a960c53308dd0a7e14e829f244d4afe099824ea57b0e3469a52bb814627d295cc53f0dda06ea8c3c391075d07960f28d8e9f1f147428f851914c13a7e6ed8da1043236c270ace611cd6102c6814dff9f4e0b426fbc59b230d37ce1bf8f8e99e300b416b4cdf9a6636bc0748d1899b7015c017807e849f14fc12781bc93f7029405089fa96df0e4474f49a596de25348778a3a9347268c18d89a499b3337c6788cdb042a088466c4cf199be088c10c8cd899b7336c10d8df299bf337c6788211043a3362678ce15042633c266fcdff1bee085c66f4df5a57237d410a822119c937d666e821b1be94ae67048d0504263892301ce9b0c054ade0aa84f2a56b016402d9230a56715cc2b3867aa4830da492086069dbf44e41b48edea56314fc1c887198aae1c640df52af872e445292cc0a521c1435629f839121a946de169865124b246da956c79f0ab13f667ec83b0a55714ec2704b5796ae0dcc5d95185801a461284ec5ff06e64272954c00f000604ba0e0c543028a0702770d1371dc2497a953c57f0ada1a02528c0a70bfa29423a5c74b056d07ae33881eaa54b04f492e913ca547055c1008308a5433e0481c81aaa45f0be478f5165827a48ba838c3691d452fe65fc9071180d2fe63368bf881bb459406e8582a53f01640b65299816204840d542fb85f64a6265ec675023232f2936c05124da037a7aec02b1eb92e0e0028b82a53b001400180dea53700bc03d51839dae460c28a4f558422364206ecf550032037294cc101252719641524d238976348a182c3950609486e860811b243643da91dc535024248ea946c73d0f794a261b4831120c21f6c7a05181a302292a8ccc38523314a1e2ea9162a503028c7468468a27f032c89f527f969607745cd4bf98cd62fe293dc097149549d689d926984f643da932c363056d08be117809b049948ee05981aca437442c86c521386c60eba904c3690d7d46ae28891aaa3f7045476a51f59db20ada8f9c54d0a29467e860910b025931d68cf8c75173a17f4654519fa3e617e48cf51f3a4122e6a82cc325231e41628efd1f322f9465e1c38360a2ff167c34041eb86da07ac3aa5165802e004406e510f8c5644262e78646a10b1a3c3584015802a003c07047cf8e6a1f3a838c671192d18061ba86008cb7196c26382a4a0170a5415a4ff58aee15f43194fa1802a02ea748c6750a4604548384dab86ce0eba6d2c36723e934863aa8ef520c1343e21c849309112cde59b8bd283d704640f54ce785420c1a0c0c52b03011c0638083b099a312ec68d4cb3819a4442337c5ef0cbe1b1a331c6630cde15925d5c671056d2cde90d8caa95df18b42444a51a13e1c4c88749df8ca243f434d49a9a32e1c424cdc32707590aa61a882a9048d20c625e8dd88dcb43dc0a98bab227507ce2cb81f284e309cc7ee426d84e20d3c136467d8b26176c2b9867c83030604372475586da149408c81a48e6314ac08c90848c0348d477a90aa8b5f0e548b243358ace19f201ec03d1fe90c160a2854305ce1d540de41eb95de0ada0c0c8050e2a416208fc007001e01ea025c18100960cdc368404b83d61b2c025923b023e06020f2cda51b65047e860829b0a6e21ac8848383073e0d8411e9149023e3e843a6910b1496430c78f9231060a07946c78d9b042649a46644305a4620a6c1828831220600742dc805319a22d3a025c18103d6012c142c3370521012e02581eb24761b2c0c0829b050a14cc43586c3053614cc1c1839f20161d347d083611e3e09d41829231252a001c00192930d2e05b40e4851108ea11dc1eb84bc850b1b2c1c1923b03020e7c0f5829b20161802025c04b0d9607ac0c0829b0a6621ac91d8383073e3c7c18292311956056c9438e91169e17546688db2809706040f5923b0d960e0c14d839f20164a041d3817705b609a41538a5124fe0d8478f827704ea48c468b8d211a1e4a1c02585af1966073410b8334837300d401982ce83031b441dd86cb247606041d182850706430c4d48a4b218214dc0f58b37251233240dc89df093e36bc23386c7058244240f28f1f22fe363a142c2850da118060f58a510c010a161dd828513521cc40f5899a850b1cc40f5833d173e0a149468d188e631b441dd923b0d960e0c0c083a30e6226a40f580bf0a6649ac8058cc90372277c24f8daf08ce1b1c16092651ac51cc691d8181074643cc19e869d050a36ec61587278d1e328a142c285169d180625d91fb1a3506060c086d083cb11141c186b704d20a9c16091090d863c7c1b08d8f1b6a366c13a82770b1234cc6db804b0bca16bc0fd87310f961c9c30081e50c7a00a46d784651b552cde25d91fb1b5d06061dd86cb0302292c59b81eb1352266e6738d1883030eec3658b37070626a44cd818124f630aa4cdc097166e07ac9358cc9133606e259bc6d103d61b2c19e91df218630ac6558ce71a322cdc18f8a7e966f346493a831f166d477e04b8c2b1956322c93a8ae2a017)) (q (ReplayFast.packedGroup 6 0x7c42ba80130afe17740618edd21ee0834351888b10e636646d48211042636ec7f68cd68bbb00948a7800b0ada07c420585750afe209434c883b107a222c6cc8da910e6084c10a8cd70bba37aa41ec33b02a60c2241dc575002649a41064825a29e15d4009857f0032038487b86a311163502012c40b035a20941dd85750ada176c468848d004a4a3c1e583c70f661b0c59384ba904b06b441286ca804b20ec427853f004a20f2412c37b0816002c00c8a4b0a6e430c05e8467254e1b1a012c51f004a439c41248998a7e43ba42cc18f09ed102e460840b113106b636481ac9023101c2098cf6901b203440880cd10b1203606a80cf10194c2629e88bea22f230c88648d38722497a427c84f004a234a823c38f075d233698485589117222c34788cc8deb1bd43be48ad905a22b442b88c9106e40ee08992389d3b176c88b4a5186e2294246ec8dd004a215a42ec5fd208d208e42e88229b570e446d54d6182fe35826bcc369215521469778e9d222520f641e932110a122ce09e8d78903322cc24d84b11031212e28f8519109521d679d81132075217e22b83ac904b209487c88749077217c41d50578aa2415c3db532f8a3e1f22996c2131b214c7e3c8910c90bf009442f513f872e44fa98bc52525b319c476a52b78eaa1e84269509989224262902c3d11b7d38763478e1ca35b41cc35a41b3871206ca884c68f1b013bd61bb8ef4a20f0e0c1694305852a0c543478304a0ef0dbc83b501f8a964ada77ac29b066e0b4a76bc369240937be14d833707320c0a67ec48f1aed283e89b88c38f22156245bccc524fd22ce411849d116d22c63db8ea520c122960899316910f1edc2a8488383f2221a1e4c8a50791219e2a384f08793102c1e48898835b06b446e43c9878e0f2476b842a90bb217406588769093219c065887e8e630a5439848438a8e13ca40ec39d203d185e1d190f28bb314240d7440b8016004c1ff807f078e0f242ec881d081517661e383c907fe15d42b692d90bb23412132cdc11b92101466741ad804a1adc2bd856d1dae06b429685310c2e210c42785f91baa124442441ad9dae1adc01288b11ba215ec2ba85611ebe18cc2a3932f110606b44618dee835b0f241e3842d0af615b450788b7109222cc26f8ddf1af618f473f8ddd035a09940d74a0f88fa11ec69f80132359230e23d88be9163226476b83c9103a4cb2450c55f0a2900961e38dc1004a207444184031bb5220e1e48dc8903f044c6b2481d87fe15d42b685d89017104467e46d59dea1ff21eec33907b9162e1cb931e804b00942c5881e8997132c3a4458b8daa2264441858b11411b562bf86b70ada19ec3358de08b17207430088c2877b0e8c0e34025941e15649988a0f0f6e1eec3878ea5220e1f7c8158ebb223a00942c58771118617c446188b110160ef433086d50c524422826c0a320994cc65079331266b1adc36553338c5a3baa998d3311daf15742af8ed6a6630f1c6df532f8aea15fc34c4883896e220a8eac7110f3a1342507c899091a23061e383c9085622962ba856d0bb5207e40f8d211181220e2968a0e903f207c0258882913b229444e84a5116d2296247849b11493bd677a911ca20f1c3c75287fd099a3aea507c3cb078e441c23885ef012e4752502c5670ae2186a4d0c1150222283a35fcb05140a044c4d0458786e617ec28e86be804b161c012532d9bb637442038dc892c312944b04c5598aa2d2c2e98b2298ab17542eb8c54a25b17143d543d380a644b2012c02507a51d7e25f875f1da94cae08f812ca653313c3168c5a9ea310a42f046f58e6a0732226c6f51ea10f4e22683d2a027104480951358ace1a624c4c5a3096e405a4b7c4a50bf244d24b6c96f131217fc4b6496f8bfa17ec4b7532786f606aa15ec2bd20454c9608989a91e754c8e1a5826ea63f12c4065931e8e430354390532186e617ec89a531f8a7e147438c531d819a127495851c1863647022c6c549073a071a013c0270b1a079a98dc43f08e901f6028807ca63309647f845dd885217727a8c5b51ea149fe6c78d9b04263322671c02903cd301693f8c0498cf08446714b8f971e17fc63349618962258294bc00f252d2be62fe8af8a62f439c0d153158a3214ec76a93139f8e154a988c13b072a093a987c52b0aa23a5c75d530d8baa0c7c35a47ef8fde181a223c66b0a4e12fc29d90a30f6a1edc3cd8ea5099e1ae42238748a6170da42fd908324bd4c2632293078fbe1eea982c51f11f51fce18883aa8f4f1e9c3f953038b760fd2801c6092005417e06a905ea603153c36850958a7615520f7d0610cea42520f6c1ed03de000c2b3820ca3930e1c8e452338a8648ca91cc529247107061ca81c0a21b0db488652ff803e364284bc36b212d44d628e9134a5eb0d9c97a52fd871e0e345d652fb99f2103468252f985a2402416746bd86e61af297bc53f15053f6e0ea8fdaa5eb3f140d352f38a7e14ec56f52af81964aba978c53f12294bbe1c8913ca5db017c7b84f3f87223cfa8d2c0cb234937de29b90c1059a4b9a236c46d1bed4bae18084f0a5af102c67c92d71a094ba61b881a4a5cf0e0c36352e586b60d5416852e38ab2115c1d852e18a6e1b1a96fc4111cb14b768da81aea5b70d9c0d3440b8816396c2028e62a5b3102c67c92d7880633fa205c40b0822394a96ac51b0a32) (ReplayFast.packedGroup 6 0x1d9466a8d7d05c6425c00f41a18ade1604862868081bf0e0c8b34017895247bc8f3401186ce0682004cff50022005c00480df03aa075c132828707160e6c448886310a5099600482650f871b2444842659fea004400b80df19be218c3e140098012075c0ec8d6304ca21141b0838b07460a344488eed0fd6214a422cd63070e0a423f5c367075e1d9438791e7115109960eb81d903a61b0c36282671d660d82004c52f0012005c05c80bb070e1b243f588450bc612dc2bb80111e1e002403f8264908b002400b80bb0172185429786c9070e1fac4228560911b36fc4058dd2908b14442ae92c08fd7075c0ec88450a920d84448838b0022005c06f8d390fd6218e1b383af109b1d8c74d8862908b002400b80bb08ca158241fc54910e20e7429b82690afa005c45d828d164a47242218515204a377c1348011002e038487a8871073a0e842b78581051a4724340920b1a720754067826b111a20bc6cd48399c8a032c77147c3909a20fc41c87c3108943660c784f4a12314bc7af482f86620c6c417501583d61c3c1a6901491030c9c18d8880a10712fc5f647ef8a4619ac3f746078a3a181c748ce9721291f6e3ed834d1d2141a614a8e90a0cf14fc79546078a3a181a73dc145242d31361b38c4c836714dc0d94e458a7e46926b1c39d1a630df43a648bb8a92004400b8809038e0e8c07048639176218a68bc52d20cd345606691ec99bf0e4443147dba0c21f6c0124cc58a8604f46b148bb905245f445d487187121d3222bc45707610a164388e45050a002400b8cc503aa074c68a8d1704223462662c0b90522075c0ec839906f60d82142c28510e12dbe5b783b08fd720e40668844850b1fac2bb81d50b02076466f90ff074234c466282849a630754004801103b2074c6984cdf99be3916142833b052136361228d94876f4cb46cf4285850a0d141cc83b70e9934c693f913b00f533160a9869906191fae0ea8009002207640e9830f198a01ec89d80090022074c0ea8cc500fe025c00b87eb001200440e981d5198a01fc00b8211043e368c2148d9f01d2037c69847eb9b1a08646ca84291b22037c3f54cdf812e0754004801103a6005c0f2927f00fe10a406f8cde92cb124483449639c8a258c4b24e45895a12ae255849512ed25b605280a3144524b672286a71cf5249e4b68927125a17e4497507b897612f4211847693c32784258849b11cd2786475849d13c1417e258849d159d400e07a90df0aad3ffe0068003017526a64d487fc9d7b051418a868f072a3af27f6c52901464bd27edc5230e753f16228850509a13e6e1c891af23493e2e1d18f769eb30f94245423f847e400a793c13d049d002e1d1800a9daf164c7804ed5a1be03d26ddc37b0a6240c46dd81ae9d5714ec4684e9d820e37ae33884d288af115c2aa4dbb8b1a2d8c7234da986d2420c1d741e39daa078c89e4d999f8e134a375c6eb01ed002e2a48f770016071a6b1c3911aab49740de485186620da44284d419d36373a67bd05f1b9d335e1b39242989b3f1479d4bed8a4a046495b4beb827a48320f1c79d0e39007e00f8213008a078c0fe4b6b8b7219642c14b6980f201dc00e4b63811200cc00549a1a31e434a4b0c52f0a920e240d7903122163ddc0e38089001506860888325231e068246ec05d07ed23661b4918691a314642aa459f86d241543ed8ed6806f00dc23683e10b3e1b1a2f4c5e9011a110a005c00b1d55232600592dc9183002c96148bf8016466a456c00b23692296005927082a3002c0a8489d8016486a310c00b0c411dbe005876e9117002c86c488380163e6a43fc00b20f50596005816490ef002c881487380163d622c1c00b0b050076005801c90db21b46aa847d1cc921b623d84811a9921a625f81ef8a4607ba42dc03107b50c1e7f18307040d215e82284f2909f213c42b8b630bf22da242bc5ff0bf62faa427cbed16d617f460546198b221862425cac506e62a22424cc8517a218b4652483d88922c421d9c49d076520ee8d881a6906f0c94428482d8226068a412c4b11ae5208e1af8359059d20660ee824a901b35d466481791ac51afe4d086be8f0f11b48bf86c68aff001c7c5457b888a12842478961189915d619c8ffe8adb137c6e440298396163c014909088170d9c8e043c98742054c19c872e80170f2400543cb8f3a1e1a1e3c4b125c50b861c890e484173a6c97741ad89621562012c363064a0eb2005c6d1105a002c01281ad11a22c9444e80dd8976374200dc06d01e9002e00588dd035a234442581ad11a24c2440c802507960f1c2ab87b70e1e20dc42b88ad0c2a14cc23b8097114a232200cc3990815004e19b8f2c80170094144800b0aea004c1058019077615d42bd857f0ada03742ed88491e4d0066343914f107a222a005c2e1004a0a2400d8013001600647ed42e190462034012828905c221fa406c5750afe453c34c42e1804a0a242bd85750ada15fc06e880d11b20b844128d3e901b2034065885a904b18b445f4823804a15d42b682890bb6208c43488770baa37aa411c5750ada176c4118deb0baa21ca411c86d104620f44418da890470094144857b0aea15b42bf80dd104635023e3c3711e75102e19b872e804b06b420584bd004a15d42b68013001601ec74e46a39bbe372469c87c71b41177693387b6804b00948a7800b0ada)))) (q (q (ReplayFast.packedGroup 6 0x3d1e14d86e49e3b42dc103805f1db93c6e2ea90b1065242ca789c01925da004a770c3a31f16071c0a5888a9db714c481881af00663a461d08dbb01123dda67ed0c10012292a671c5450c5a03546e78f1b12c91c4e77085fd014e44dc1a787131391236e956880491af0cc497140f9820203e2467d0c10236292c8858821015a0542463d0551d2e234207cc05f02e102a63878ea5077e0dd429587fd034e42ac07c8023015122f60998018916b0f5c87d48af8a6611d2455c65f1ded228e1c892f4908f0e742a588471039227e76d81d2912f0d8c8e0488f8b7211b643e85da87870e2423690db078606ca444c077149602ce05680b3003921f62c98591107d11b601d9009211620fa1e1c46d107d0efe1df88cf0786146446348658a9620741ce8a4b2182211e00481c68787211c1e148558a7a33f2423c53d117920ae29e848490430e8c44581c28e8f14747488a0a878b197c77643c3878a0f0c7f34451871214dc01b81b300763e9c1f0859b107d113e1ce8ce31de50f2e08a8820878311441e584d0877f235c22788970ba60efc1e08746904319c426a481b8a5a178c2b048178a8605142d7812b8256138a005c3851e2202ac0d780b100151e4e34e8de28e8f37046ed8fab1b91141e7ba8f88890f0c64626444f91ae20ac45e844f108e205c40d8507091a0f041e188550b1e0e2c1d083a3111221f418d80cf0c5a121c3c9876d0e8e4c8c7a04507902e113c25b85069037113c25b88ab102e236c1b485271041113e22788652122223a283c507103622aa447c88f11b5226e3388bec91271a74614488f902e3d5c4634821877e0f0c25485f920fe42aa3d0c7a11e75205e410889311b6205c463852b077e0f14828866b1e8d211e2278864902f113c4328d6310a9113e227881710431b24449481b877e0f0c8f385292099205e45e889f07220f041e188d7105603348be849f1e3920560668b6e8ff71d8c198836922251e3e1988ede8f07149c26bc5f91b51113e46d875d089e210429c86cd0f06413c08388c7077e0f141e185230cd6135a3c1c3c50786215429587490ff64144463444f913e113c283c5070f06228c24f88148f07124c24888208a0f226c45a84a9102d113e1e283c3089e226c457881b1fb61e3a227c3bf078a0f0c29387490f06113c22885f9012e223c8198506908314b4789475d874e1b3238bc36723bd141e283852b0a4e2102283c3c50786141c3ae87170dd222bc44d8817246a211a457c3c107861214066882a913f151445e481b878a0f041e1889f115e206c2938545019a40dc3ae4f57877e0f1433585231e8e44e226cc3771e9d135626a84fd09b12a7654e80cf01962b3a54ecbc5019a2a721d6c0cf071e127429e83ad1ae60ecc1a590a50f693c8e2ac90df22011f6e19387da9e174b1463d4ef78536441a771cb2d15e617f45a34ec1819a438c0dd4eb38f22007a304c6090b0539ee83081ef100a14043cf88d09c333d4466749bd86360c8418a89bc9c0714bc3634df184223d5a6e2c0331f4204a26ddc549114a071a114c7df0e6e1bfc2ea806d22020ccc83782450451369e461914699bb0e248a44cb5996a084410b8cdc9b2f00ec1ef41f3807207ca6bec237050d2d8e1ad8ef68deb013c37a8f22801300245b14b6980122da2005c0090015358e0048dba9a830024896434980120d22460c009118134c60049182915b002445648a5801222920a8c00902a12276004889c8c430024310476f80121dba445c00911150596004816490ef002443b487f801221fa3d5c0090f55160e0048582803b002400e4ce38a12071a66fc51d0a7a125482b4cd58a623e22614c68f1bc52dae2fd849b0a3a3aa24b0ce0319ea084c70c48c9893a35ca462c5fb1d5122fe741813b236522ee28e83b291530334838489189624c82442c51d1e1641823a6c3fd0ece0ec2004c0090d9a0ee41da874c91030e8c8cb487b82fa333a438cec325d5218e29986c685fb07a445f42f785fa0bdc1b0485f80c23c3206bc049010a035a2ecc5d9038d214e3618ec0909b0a8485c461b8af2186a422c465203120fe1c492e0906f001c0018170906b44343c89142905f0d9c69a482d864e0e920c6c49d031920a61ca8e7a90170d8c41b47eb8a4a20b23e1c119262d17a6206880a83b307645b543d3805a0f4a2c7c87112c1004e1cc80128563163c67140278562009a230c4610bd11e1e30691708edf11e43b74681a30a30a232ec38f219d0d261c088c885530d2415445b3854619722c0c32716dd15f61c48eed0c2a02dc8cc901b22b115de28c8b428adf12742588b38875b0e3c27d84ff091241243c9834b22d10e9642f8554850b35043da4265854205347b741d78a524bd20eac4a324090026004882883a70c4414a92648013074c00486d083a70ed469841a1893a488a0c6c0cf265d007e1b6846880131f0c0048871003e06841d1839f105e0e2c0c641a1801206842bb857d0c6a20fc43d41a18f86007c0048871071620d4198818d909a0ec200fc7c3074e002443881a1003e0e8c8e4828c803f1f0c00481a1003e21c41d383a523920a1200fc00910e20e7c00490c5110a23143e18009218a16041c481a10a5e1b1c2f790c11496025c3c38871071619c41b190c5110216042bb869b020e07540e98db91b8a37c46cb8da7075a06440c6858f0b66) (q (ReplayFast.packedGroup 6 0x188e465829d0a6e01141ce87731ac60df44c08cdd232612ec76e808b0d020bdc1b084d905d61c5c1438f872542188c45b8b45168e3b8c84888cc919701146b18981164a12ec14487179b023292022c04519491c16193901522890116621898117e2011453383671595195605091f8854b1514382404597e2310c4c087170da20a745338c93008a2e642928e93219e417441d89ea808b1854776838714ce324c2a48045074608dc8cb8655107627ac82e8f8b038e03640a581511da20a9241dc331077f463c85f4045990a127c4658367192614944248c2517a20ebc41d80cf0ec61d943b48099013e1d0c38786ff0fbe09b479d81a501ea191c022821b021a0efa41dca6719260d9c292883a98c719c435a4717994a310c368898117e231c4640871714ce318c4f54c81a172299a5f8cc4313021b4414e8c81172e436c5f84c819092300631b8dde97e3321456f927b23f12e5e1d1858e8e2f299c86d8adf0e2e3212112c22513011bc6058801c83c3173c31886f12025077e0ef81e10f012e2e28d8c708d5f039436b466f8baa41bc33786ae8e0b0d948b5414982921c140004b87893e3202349c69320092cd6338811522a12a6605285fd0499195e3168f788207195c08183cc92cb184430585828e9f19c408a92648bef17442fb86488e6314f406786598c5a259217fc2ff0cb23dea38ac3a3046e0e1489685d91042222c0a89237039117660a5811b0bb116062ea91e2877f174c36b429d994e2a642c0874f0e62260414e913b170e46f45cb42d38ad63f8214ec3bf06ee0cf4169865f1d76201438a87fd020e0674942829b05390b4e59a88050e2a1ff4083908d05a60a7614e8197033a014c0ba4b35966a41446484ac380620672398c58105121cc254ccca50d9616043a7873115321524420828915862602398c73121652e1e8ae8b988e631b2c54c874f130215243988ca510822b0a59ad0511d9a2e2a561cb9918a63b342e985fb095e3a9a398c3bf0d96160454c905d0e9e2b0c6018c2720961cc46494ac38a9214b47238379073a4624048808f053e0d8254ccca50e9e0dd44c08c71250e2d223a7c6cb077e160454c8a67218a413c592913b020e2b0c6008c91172e2d1c1b7874f20a92b0e6018b9921522d2254cca670d96160454c8981077e3b2429890c506f62b0c1449190958719fc89d8289158635240668bf1170e320c8548b349a9318746ae83bb109e3b8c1948d4895331b2c2c08ec914ce1b2c1df90c50cfe431489d898101c62a6431b88491abd3b266b18a668b031b2c1df898118860da42c08acb0a564174867904c98c741748678da518e1160662183bf0d9641244c08c631d92299c4c090c5190a2b7c2c08c029d9315241d181c9038e03640a8923b14cd318e76490db14ce4314631913b24813b2688d800b14cd2b2e6428ec915bd2b0e5658ac30ec22a3a2c0c0cd0a8a1602824cc4320921d9475291391925318e291852718c544f618d8f40a0a712a4829513b980619d4649512d870a4a6288dcc8517321d84638510781662df23c0c6df0f01440e29a8b7d24763bcc056811b02a22082871c6df0469412e61383151805366e2ea83290d692f066cd904b1b652a665e08a99019e2b2a7d1cfa321f140de128825706c13f6e1b988c68ddb14fc3768e4498db12c46364d8198be18dc6c04ead824202c49934d819092375a45fc3211b011fee1c888be877f329c4f587fb1fb626041df90db1732440c92f43bf804e40dc3fd83bf1fb626045cc8ead22821d94387915f14cd3ab62a4876f1d5a1d947528ca50bf6324c2919208a06f1fec7ed898118e21efc5cc4eada06e0ec23fdc7fb164a3ab2867c38d184d1fee7ed90cf21b6260456f90e30ff5440e3b18adf21c73a6c8be8c84a1b70e4456f50cf877e3f6c4c080270016299c85c8c70801714c400543bf9fb62f441c783311dbe324a06bc3bf01ad00a61df80288daf0efc36b4663877e198a36dc3bf0db500061df80008dc30efc3704781877e1e023e2c3bf0f8915961df85648dbf0efc36f50b9a48a479a826d2410cd6324a693c0cf0c5a349a7edc9eb1fb63ab6533908f1925349e2fc84a91a4e19141a583471d593a3e747902a9fb7413462180271fb6260456f8ca520662c9404b8b99190a47e468a834f251a1bf27edd0b3130231c464287611fb542ce4c08adf01c618dc4248d3f1783032c0668bc0a14b197c8585097879e133a829c0cb01e61bec37e8e9b0f0a414c8d2504da09a009a838c3811db541366b18c42804f328c4f5802711ae42444c050499b3a2f4281bc325180530961c78bd0804f009c6214b6b911649e21d6c62d075908961128a66804f009c65149dd984a1a74393c7271bc5224633f8de08dc714f44ee466986e62daa013c027194e26041448c851732329429e8890844b32148758b98804f329c4c089eb004e4244652907117322c948244027877e41344658bd114ce32942588559206e1edc3dd870f1d4a1cdc3ef87fd1d76447488781070cbe19a433085f11dea159411286e3004d424624e8c8498df12c42538c6ea0ff0dbc4b7503794ce300c98f9036a0e3329444890578a7a3212826ca6722ba3292824cc710bf2212446642259692309c18e81f900da089281bc8bb1909409618c911a9feb0eec6c74fdb85122e627d0c29b24e93d5e335904120a1) (ReplayFast.packedGroup 6 0x13d61b0865b252613d26c8c19d1f4e10c2633cd9118ce33b41098e1298cf087463341e583ca3a5c10c92189d2f36541088da29d2b00c47b04e939b223a4c10f82111c453a4e71f82151c2539fe7c28cce9cf736c466782171b4137de2b38f7c9be336bc66682171b3d376654186ed15fd36066ed82191b41357e0668bc68cb7196c1b04d5d819a2f22151c23905452eee25884a71775352628f90e71e7532d632f9264850b0a147454ca7885600c42194ca382d205840b24ca1871a0e3c4994c939f1a3cda648c54f0976188c6e84c83871a2ad20d6c1ad15ae44e45724c81871e2f22163c2c722b1296628c8a5898df14cc46044858a7a10e4247848497db1c3c3aa897e899714643aa870f0f6e1554338850117d9030628f853d014610e491c84cb018131b646d9050984f42f474b88ba948b147c28c8a44984b02d40b24bff8e1e31045f1875514912fc63368bfc910308dc4404bdb871e484a0b2c165015e00724ddc5a32116099a1a0c341137636c25c5c0591e291c6629f87188397032c0668bbe808336440e5804125fe1b5a305c60b201e20fa4dec091088526ee4dd89bd171526ee4de89ba978305a40b0801c972b0fcc21849bb86620c9c4dd4b8b938a0cac5ed4b0f86422c3a5c3c53d12f52d1e2858ffc968b153c3674b3d921a241489c89128c27159c2dc83e108610c3614d830c8c1b184c30685828f571eac218416582ca0072596c51d0a3225f2583cc3d019e2ed2579ced50ab1134e33584d295bb21cc8cb40b1815602c24f4c9e913960c444e14a7d895a12746274819893a20624f4c319064a2f7a4f3c1151cf52776258849d1919275e2ac90df01ed1fde1d98c3c82cb21cc3fb40b1816205924dfc02d036526d6055872982b21ca2378c0ab0de126be0ac84f300ae06523c6c5190f19269e150919691970e1428584c71d2a06bc058812c9033129c63041c9888615e42b8869a82bf152c1d181c9038e057c44547cd8a32146c560478d8a3631aa3b8c49b12151ca60a7801c8e2f129428d866b0bf23cf44008803100a1e743c4879f0aa2140c2808455214e4542340c7b90652175481f462392e21796247897a8b13053c08d81968b0300745b490c88ac7129c29e87310f1a428a230c50103dd0c4e31689e2854702ac04a850d1d290896189906883cf0a7402286c91946079c07e822483cf0114144829d008a1b2407e89811946079c1518399067632945a484b10baa118460183291b5e36cc7a8819d033607cc0ab8f31116d11867a3871715bd0a8e6528bd10776309c5a4831f03f217545e041e78d920df4230839905460cdc0f342a38546299a0f3ca6703ce2b7c340871683cf0a6c15382410d6e459c7cc825504a237746c98db11a3a1a042c4809f014615640f387bb0e521f7c3e685630c0a1794323821f169111866528bd10962309c4f585590f761cdc5a4832100da1602151cca50962300c88b89ea84c7055c84992a305461a641e690fd08c220fa07ec981053a01141be88190a6e3b143b986c9119603f41cc833b17e2442c13190c10236025c29b862301660074045808d1e5e0f3428a85390ee22ffc5a28eff1729188e0ab9093254608041af82a30b7e0a1c02886228ee3430408387711716155c3db87bb0f0a1e6c37f80f700ce269c45b8f83040611b24d3cb8b160e2cf4771867114f903f6465829d008a1b2429b88190ee6025c76280fd06fa26045c3839b134e14dc7628773012e1b245c3910b04c6277465284b107761a746f18ca52182046c29b877306fa3b144d790fd203a3c7c5a485d5116e222475b8dda935f20fc2338daf0d4e37624d3d0c1133314dc8c9808b0c370d8480e9023107e15ac30d48cb853a011429b87730d92025c07e898105122e1a40ccb2d053a430402289810d9220644f38b45172a0ccc025903913d22ffa40cc981212203f4022829d1302430429b8773012e1b2459689b51332206405688cb2072275c4df89a7135e2b2e19489e983ba3fd24ebc0971e462d22465d0c10a6e0d2414d8337040221ac8498da1203639fc65a8b489033260407e8b2d008a0a7497985370ee6025c36489b513320e6c1be91931196022c3db87bb09b21cf437f80f715962b744f489bf134e275c2fe881895bb44045a449b593ba4bcc56f8ca5096226d40d64999812e266465184b115ba27a45e78b4700da2bca5f8c045053a1b2429b8773012e03f44c08b8799462b7c5e88ca5096220e2596c29d008a2c9429b877301fa26043648771051226664cc8ca288c311848f94b15801e000c0964af39c8a032c92549b58f6a1eec74d86ff01ee27ac795806d1629266604b8b4915e602dc4cc88391e4626d2579d2f311962b7c3dd88390dfe44044da4acb935e01b45794a8f805a4caa53ecb2d15e62cf405292209333266456e8a8f14fa156411487ba91972e2c2ab477198da31bc65047178ab21ed474d8e4517a1098e8668263107d03f602288cb01fa1c5c881828a8e2f01144c08d6301ba1a068488b871941188e45b8b4881fb0a7402285370ee6188c0568d63088a3bcc885898101fa04b402590911ba212f4233846507fe37dc34040fd853a14dc02287731de60e741be800f01f603f476e8fb31ed51a066b185370ee6025c025834923d600fc6d890e11b82364c06190051dba43c43b8805f0d3a3ac46d08df11bc5))) (q (q (ReplayFast.packedGroup 6 0x1545288a230ab21edc38787eb172523ae02a8a0e91ab153c36547d586420dac14a8115175518be29e8c3c891f0da44b74087891e021c4ce448f8a7e021c28d805511d6155c3db89f111da26cc3c285fd014a45d44f14139894e35da043c08716be123a043c0550a361edc3c2808716ba2a5457380a50bfa45d4569408796ba01540fa84a70a3609a404387bb0dfe1edc3c28139014a454c2fe9175167504e63dd86ff1712033400d8afa810f129c29f87bb0dfe1edc3c287b51e063a6c28d8c8d11aa2e8421c917d019a343c24280a5069e06ec07785ad08aa021c09c813500d618bc3ea86da96bb188c3dd87df00aa262c49885fd20de247a47fc39f1e9d029e47780a711fd123e2ac848f16b92f1e3ef906e96bf14fc28d855496bb129456746698c5a19a2583d1f50f6d29be930801c8aa71e442a948db8bfa29ba42ec5ff195d206629e8b888bcb338c4f141f58bca2ef42f2897103ea179440c851d10ba2d746308ac7072e439242ec51f14ad161e25888db0b0d20660fa85e510322b1c583885d16bb219463d4b078bca01546308b8518d614f47ed485d92e201546308b85031a295a360c22d0d8120662f28397103231822f2c85d094e179242ec85d160e2d745af80a519462f542fe85590f6e1e148828bc69947146c6514b5f96ba2c1c42e8e83127d2d76583805510ba2d745af85f90ab21edc7528f3d0cd62d6a583c1f510ba39dc75d80a50a361bb487080c3019e20745834ebb9cee01545d18ebb06f62e8438b8b929d7715643db870f1d4a48d451085f91e7a19ac50d4e779cee2634741c8db213539de02a89309c33029495d4d1b95d2426c54a4b07a1762b422f5c5eb088529f652e8dcf14012176311885c941f23ec50789309233246419988e694a325b447d80a7126121762a784bb10ba038c49b8d3690bb153c0fa84bb00aa219405f863714a221745eb4a5194a2375c68d8a7d014a2e82528c8fb126229444c5485d979228bc42e8b6094fb18b452e8a51171117ae2f5836091d7129425388ea92c7124458349379aba24da3a7c3310e9d1bd653e89628b6b16d437a44d9873213626ddc3a11b75320e1c88c829be301540f3405180a21ec235fc1770d7d154e28f85529b430e3c1c88aa093ab0e3c4a04819977a035488a41f593aa07d2311c8190c4507d663081f5093a188a650c51f06ce0e924eac1f5094e188a0fac9d503ea32824eacbb503eb07d446b89d483eb4b546d081f521a2155c3da8e9b1b9e30f26d0c1f5157527564ea89cf03ea267495880d513c535ce3b68c90847708e411d844285af0b5c2f7915a994735dc84d85ff0a0640f24eac51b0a322752650c8d7137132461c7925e960f18b458341f5a1fe07d2583c5fd0c8926fe1b28f4091c32e842fc8ba283eb01540fa862312be32844df853d12d235cc2ab83650f82458447049bf91ae239a0fac81900aa07d45838b7b24b230da0fac1f50a36235c4ed41f5a5fa07d429e83b31ae61f041b2876d13663a0c5bb41f591ae278a01ac1f5007200d40d9493d805626fa02ad3010512015249bc941122a03544bd42079d36328c4a0414f8d4a39da02ac207260201548a7891f0c6e4bc42a786cb126e32446ef8b251ed24c146ee8555029e1ed46e88e9b0c7a24f249bc0e30a9e17844b184bd1a6e374c2eb8936843b00c41f04055840e015448f854f0d964c0410e8f171fa6207488592f1260a15544a087b51d36328e4bd8dcf122908761dd8db1199e088c10e8ddb1b26165c7ce4977810635a202ac207123e4c042a783bb12ee39ec78b80551b62374419989e092ef17840409224927b25dc49e8dcf1221306e4a5875511f529ee75d84f6876f0edc66648af87323cba3d5c0c7018a1b7a103d3010512081a37bc2031d91108e3388ad8840f4c04103914f1da222bc2a786cb1836053e8a780e30976108c77683bb029e066c0cb841f00ee406c27b8fe303c9053e25d815b02b2053c783816500f23862107c0cf14f5081e4578ed12602153c1dd83b51be201540718f170a9648b487f82071c321b2a02ac4bb076a0eec40e8f550c6e1b2c3c38da10dee083c3d580551fc613da3d5ceed09ee171c7dc87aa841f1bdc30a8ca3041e02d41eb91d91f6a2c9a6d0c4bb1dda38642148da103ca000c029923120013d561dd86cb1e0e12ec30a8e19084a107c214922903ca09648ec924d164d386625d85331dda185445b922504b23ccc83d8fb91f6d37c6457854f09762c9498083bb091a37c40618015170604a45798f85135937c640e8c1b8aee306a6d0c42925360792612cdb11b42360410b8e18884714cc7768615083a108c7dc91dd1f6e13dc23b814f18492f168db801893b343f42ed48afa602153c5e280e30a960e748a78f17231246e487f8091216e0eec7aa8df1116e276412d88af0d953d562b78dd09b0f05f46c34dd987e216e427b4bc5a6022f146ec4eff8a123e525e2c4b1093a4c0440e905f178a3b8e29f8e451d361ed44688c9c9bb334dc40e8d5c983715bc6ec4bbb886610b42ca8f4293b3129c25889d9177646fc60d4d9f9b3e3d546d746398ad618e2768c54f097a29f46e84ec98d2e0c2275dc4c50d353ade11c80948b6713142d94eb18e464114184484d82c221322d9c6950b653a5e28f8e138a32298a6afc0cb1abd357670980cb1ab9384e56980cf1541) (ReplayFast.packedGroup 6 0xa72013c18d1c16009a189c49d019e3b541d94027804e27944f185190625009e9808027092a03744328b7d0c4203f431b80971a921a74461897b12aa262c316868f1cf9230e6f188c31efb1a3c6104da78c5a30f2013c027149203746248c470a3a257c25885590b0e1edc5bd879b233237c408384d31881230e24e80cf21c1009e46183770a9e265c47689f31b4e009c7bcc847010d369e4f2851d1b4e276c745c4a7088d369e4f2866b164a14d44d991550d7a041c85a4d49873a0cdc95a90f09187230c06e48478a6a3bcc42381b0918712543f1cb250515125653888fb096215643dd86ff0e6e1f7c50a806d06663bac2ea917b00350c4e29e89ad13e21754189849b0c8e418c3f1434b8a7a12542a8426f8d1e30ba0c6c8c301ba063428f898b0c5a126c74587bb0fbe262c775891e831b147c24e83b30f761f7c0c689f106263bac4d6418d91aa18dc28f83b30f6e1e6c3da8743031a37c4776865f1bbe18b43698c9c831b033c24e818d0a7a2e845c9862d1a920d2c1a3826e918703744bd8c8d13c612c46d38c8f1ef2230c5c44f799be23bb432f8c7f02264c526d3c97b0962369c63f4f598962230e46190f88fdf0c6c3f74b998d3a378c5d6868f17a12dde5cc868f16ed31c6638868f18393afe28c8d348dc714ec3714e4b86d2231c5e64e29893a4c523f7c68f0fdd385e28c897e905f4c144178d3506ca23c2705c3a72601380624e8a5c9bf30d945114dcf8cbe425a673c79f1d5520be28f882e8d770a541b587650d763b6480547579d7a1d5c84246bb8ec61d943ad8ea50d7527468308675023227420a6c14d19cd34361c88ce98a564c2a0fbc1f7210d01260688049015133161ab81048437086c662821f042238a2662ce0b043237e210dce4b1c02085470b42178436085c10c822319d1085e71482171a19086e7258cf30436385a631d2fb1a05264e07d894686070c1c181423b84761452164c19b059206524c8c05f03351d463a88c6292c7475c1978ebe91cf46bc6e748e58226149490f489b8a821a3c7694487871a121a3ecc33705364b4c2ed8f9d0b72004a3e9c31f20f91efe1c690248e4f125c7ac46e58d3a1c9c6154149821a052236ec23f040621da363d2d103791a2e1988cc48cdf183c63744a386ca128a01ac3890a6e428401a4663a1fa3e7a2f2c4390bc9197676c8765137d192e1d086e48b3b1b0c2ce4629823a049400e46258c5218943314631897e226a0e8c1cf03a21d6a2fbc37322c5134e25f84d283d307a400e45f38872149c2ff80a5200d17962a090ca8947427c88c89be857f0afc4d6435986b208f48c9407da53a01f2118c7631d3647844f1409d93de1efc364809c83c318dc69f409d8f7e02744f889cf13b626cc0f082310e26264464887690fbe258c4c9423183c217f452580970cba26e20f0c9cf0946276c5cb82691366267447685fd06ca234c1c884a9014a1d943b491f90e7a1e1437f87df1532114c07980f70c9241bc3228231018e0782251c9db13661c4c4cb42bf80e2274a04ec9f113b602743df89cf1ef20e1c4dc88ed095217944ce8edb13963c4418d80970e02030c40480b1112603f204ec9f113b61efc15f89cf001614bc1348387048220cc4ce88ed135a27348eb85d5072212a43b187650ed21d9c74d87df0dce478483786470bee19bc2f985ab0c621f4c3ec87c50d16192c4e58ecb13860d8c39c86dd018a027438042bf8f7e14bc15f8f5f139e265c4ce88ed0722369215fc4a30a5e0afc2148f7b1f3a08dc1c389ad11ca39ea15fc4a30a5e08dc1c388e51f0a0e1c36389ad046e23947be82bf1d9617544738db2857f0e1c11b88e5135a0afc20f8ec324490afe1c382370862480c133802f20020afc8cb82810c753ba66f18ee91bc13e1636187b29efb0e1c01b901704cd3dee1c386110b261b1a7bcc9b9139e265c8fb88ec8947178425189d30ba612e46e948e5868a23fc1a144a3894612a447249a7846e0e7c4d34f69862626e275fc5d52359273619789ac938f10d42dd842c91cf0ca475f48e3938e0c6c4e647bf93de276c3df89f311c626cc476876113c5238e4ed89f111c6239c6b1899c91cf3da44f948e3851227cc2fc852711c640cc04b89b920a623b2471c9970c02238c67188e69ed323b430089968b9f173c2e983ee8f7f3da44f789cf13b627c44f983692156201c3b68d9d13721e0c1c8899d001623b43df89b29ed3276c4cb89f113e618044764ec19e9e13f49884781893a3b021f3c3e707d21e0206ec54f0c4603727aac4b112113d3e1ca868f02613d0638687a31da500961c780249e7b0cdc7f24f27810e079a768c06d24793b261a384689d772e3c64d482384a2208a741c23d11fd39de1b2836316d935de396812c9a1f1a3c58e4cd182262d0a272c13f0d1e13925e3cbc70f752f564498c209757442c7b690c096bf1a745aecc29182d283e3478ab492df14ec82b48eb872e3c9a2eec7911d1507d625890e8810f021c4ed808712e2188c02a8c790ab21eec5c282291665057e2ee8558810f021c47581f512de057c50788ed21d61d844cb910b13e5283e47589e292df01544d948eb8c46235c31180870a362354475886512de283c0528c470bfa2d74317855696bb1edc3c291051879283e432895e92df219402a8b7a91d701542a780bf11d625bc0528cd092df)) (q (ReplayFast.packedGroup 6 0x153c36882a7026203e406d83bb0512188406182a7026219846e885590ee21edc38785d082e7397c26f8d8281f30eec76e82a702620a2407c837702e60a6c244815d252a06e48918f9308e6251c7f88fe482e70a9c098828901f21f1426d8fc91b62374469c8ccf0dea19840758621123201845dd886c81f30eec76e87c509b6153c1538131097a0a241bb83ff01f20a6c3ec84d91e3e3a7c13b827105e61a8a07cc3ff1a720ddc7e480f90c422df402f806108ca30942188f4d0d4503e67e48ccf230a20dc6d880b9252a3cdc68e80f902e6039c61288de8f8b1f140f347278e4e28523e2d3011be21f141bb8f790cc237423e3cc6f0c1e160a3e2c7c5103a4c023e2d3011be212341bb8f79054e04c42ac87b70e1e030c2e883bb0ee309ec612472f94f613ca2e8d2c9142a1c9c4d588df0ba2267a393ccd1142a06941b88afa8cc3126c4c58a71174243ac646449b8962126c4bd413182620e4c08b8027133a198474d91c311d91abe2d781451d361ed484a84fd1e9d19863da89e10ab10b3e6b08cc082630e4c9808117004e0ddc26d8727072e04f447584fd02621a1c330839905360cdc35780190afe0b3c81b92768cc31c9c47585190cc2308a393c54f266a03743938495212a280457487b70e1e1e6c56d87c70da60f1454a472781ba2b6c5928eab0f762b9c54a891509621c861148a828e2f14644f246ed93f243bc48246af820e0e5c29d84db11d604f427e8d5502620c3c343872f25da3cb21c9cdf1004e045c1c98adf01fa1abc532851f255e2602357c6af0a3e0c4c4c046af81fa299450e872114b519a647c866911ed0a16142897a8cd33f6c47843938726045c013853f066a13fc28c8c9d18fe18b424d8cf6866b0e5c19a45cf95a618b45734587a1862b1442588c715810e4e08b80270726015454a85cf0cd22b3c2c3890a8cd30dcc29e8669118e2b5a2e7cae512262b442e78ad887271adc5698ae715b624dc1c94691872e14fc4174665894e1bb2327c9251fb625622b2c0d5019625e22b1cc3b18723f6c5bc41ad8eca1dac752879f035a2cf224ac51f0a3227f221dc557229a3d521f3c51d0a322b62189c4b10dd9069e28f851914bd052628e851918f9035e82f87711221034e1b28f9a81a30d9c28f83910a7e234406b90d5074a093c3db80d301a20c6c3878149034d045e09c8ba4821b12fc086866507ce1b8495586910ac9035e28f83910a7e1ed43db8e9b0e1e3a1c0df8e8925b6045c08680d68273009c24a843b06262a8409c8df10a3a42543da8e9b0b5e1edc02a833d06ee1abc2b1864e8d5f3a94828906b05362ea2327c51d212a1edc3cd853f06ee1adc514864f0d5e134c1a3829b020e093c8db88bc8ac70ddc23c8563185a2ea438b8ba68ac7048c19e837707320a6c81b8fe48273009c24a843b154214fc09c8b5b1242231c1a390e516b104e629f8373118e24e409c8bb908f2158c5144313804e10ec55083130a7e392a189c027092a10ec550853f0a3a15543db8ea50626289c8288bb08627048c35b8313176246646f889351d162eba379cdf1051910ee24a802726022a8421d8bd88d5f1abc515443ba18614fc517851f0aaa1ed43db87bb1d361c3c3cd87df087637c42d78bcd17ae2eb44a084bf09622bfc83785ef0de60d1c0d381a508d21d2404b8107177a10dc77a85331b9e11da379c937037d05260d2802302911abe514882914491a2619c815b0d2e0c242e484f6892b2e940139301092a0372330c13d1d8112565508495087601545cc839905360cdc26c8823252e3dc4183c3071bdd10ee29f843a892b2c944dc8aa10a7e12544688559127212c45e544958f7625045b08bd715fe12c41144335926e4452189ca970a7e2ec45d98b57118d009e705802706262e945da839d229e0cf47a38b988627009c5d28313004e03744dc8661066a2c944a086af1be21edc3cd8377145e147c24a829b066e41ac5e68bd9078a1b4a24ac7b50f4614ec5e6849517590cd64a08661066a1a24357c559096228b48a18bce8d131edc3878a2f21f22d82330c94100aa19845eb8f5916c119861bb8847145d193e4638a288ac743ac5df44899a92188221dca2f128243bc5b043358c4235245cc4313804e0a5e7058bb4834315cc19a4027804e158c4a540758a3e14ec25885570f761f7c88786ff0f6a3c0c3cf80cf0c5a19640d083131dd6191c32284890e4e026404f80e500ea1abc2c2850508761bcc3e587c50c0a198434482970c9d158e14580270ac637c451c8c0d161a147c25885d5212a1eec3ef86470c5a2fda2b1c28b004e2c945fb8c0d17de158c5fe47779d5a0a8c0a88edc8ba3147c5bb45cf819e0e4a226d0eb17ed07fe0ff8ef31eda2c547b54393893618b429e88d10f6a1eec3a18f030fbe196424588cd04da3bac3238489009e17442e985cf087611343bb83930f96195c3024b7789621f2224ac4bf09c907e624e80cf091106367fc88b6804f009c705818d260212540fc48c38d1e25520fcc39d229e079c19e891f1e8e3c744aa869d03f112561ce914f03ce0cf47a3869d2286378c3dd87df0d1e308458e8c2d093a4cca223c53b21de2dda0c6c18d229e079c223833d229e0e747a38f1d142a1a7452081f9863e07e470e4447873a3b1428491ba831b2924861847912be312461b8c41094e42ec2238b7b00aa) (ReplayFast.packedGroup 6 0xb8406883930a764454957824f01aa19a40a2812303720a0c4a742778a7609dc28c83170d5e25440698c12862f1abc5b94277872e14ec1278555255e09dc0a287c11ae62532170c00701a203e48618e13054e0e4c09c853b004e15543da8e9b14f903460cf82a7000e0e4c29d802705c20c5c068837121de2434463891281a30a9c003802701a10c5e170851f054e001c1c9853b027203e41cb831705360ce41a483812286093c3db87c102661c3c3b692e91922041c1e4837717890e067d191c28693147c0cf83a5255e1edc49490c7125d0c5e1cb851f0692450c12787b7028a3a944a9905112a10b8628f819f054e001c1c98027062e067c153800702720b841a4869112bd0d2628f92ae85c30d2417082a7000e04e41cb80f90672147c1c984db212a093c3db81330e1e37bc00c92e90b8e041c7cf8ef686930a9c00381390a3e4abc49842e18a3e067c15380070726009c09c82e1062f0d248a142e18a3e14ec1cb82770d5e43bc88a80d5129d09de1cb92af049e051449141b9a57e064a0d3c145049d06964708b848293430c07c41058a3a14645c840d799060eba068ca8d13ea2a4c1ba8277118d001e07c88d52186035c00388d5020a034448a930511f603e41c181490a7e15543dc86e712621edc387833d226e06940838955123e25c44c581b9261a409c8e840d181ae4c1407c800711aa0e0c0a4810504d205dc0d3853f0aaa1f043b682e109b60c5c06888d311e5034626d853f0aaa1f043b6826901f205dc068840b12bd03464a689511026034218bc92511e224a440780d085c34c1429f85550f821db43da8e9b13020b842d788d31299069e06b81051229035e07c88d52186035c29f831701f223541c181a70f761bfc3da8e9b000e0524033838124de43bc52e43818a7e43bc223431781ae14fc07c88d50706069c3dd86ff0f6a3a6c0038149062e49bc5c4431780ce0e0206bc105092a0c5c06b84578ab21edc38790d31401069e2ac85550962069a223cc2d235228f21c0cb7523522dc2170c04505c20e041d2d1431d56286a1c0c53f0f6a1f0474d876d0b5e15fc19789a482930a6c19c8148862f041454a428382460e0414d8339250905262e89284823b38644fd8a88800f03e4003833d0506257c07c8007067a04748618283029214fc9668a488507052407c811d2186001c19c833d061e0e4429f882f0a7e0e4465090e514b232842aa83a50f820d943b6857f062e285a0a4c0f9023a430c003833d061e04142238149076243420a4c10501f2430c24a82830ec9047608e80f9000e0ce419e830f0291047607c8007067a0c3c0828457215e11e404b811d15722a144828ab7094e328a22bc0f9000e0cf4082830f088e4344082811c85c314ec22382e1148a15543da8e9b0b5e2692170c53b07220b841d88ca10ed6339c51f4447892a15543e0876d07621bb454242e18c0616ba0d6c49d019a1c620a4c1490a7e15543da87b71d363a940d685630792439493783471826415460a41ad8a7e115a0a4cc3f165a0b840a4411d835a0ec2003c10501f2153c0cd819d023a049422386cb0706174400381590f2208342b385bd23423e0a223c0f9033a23541c185d1020a12242ac87b51d36111a2e8c29b136e3a0c314418d9e02468a003c175000e017c0c6444795062c7448f926f1675001e7c1922500be05d410680071ff50f26327895c8263281c18d8a08820b111c07c810521862d12082c3a301f204c414d815307920ce44db8f6f040643cc75c90f70a1e03643148193020a20840178f9f05a916761658fd68263111c1d180f921e604c4022457f95da2bac2058a02888f03e419e8fa101f2153c22390c30d95111e07c914f03ce04c634e8de30d1e2904223895481f303e415381310aef153c2a6c2890da1116e55d8a0110762b6a1a4c7b705071c3c500891521a62a5213bc53d151503e607c80dc8347147c87681a2840b3b0c3e2920e8373159c2b4866e824f3d2c94f40f98522081419b829b01f2049c2a7854d06ee0a9c09886cb0fb216746d882711e3e36042bf9295037212245be845b1ba1081609380f902de079c1dd8db11af609dc09f83331639049e153813101f2153c36583bb0a66049c061827b05064a7411f87af0f9622dc97b84890cf215643da87b71d361c3c41185d1249e4382093c54f0d9614cc1dd82a7026203e42bb812724f22df48608349012e041c10286790db908161cd837704fa09cc10287708dbb1b7403387270ab2275c3da87b925e23a6c1fe882324b623b2411c8df122e3cac47e46dd8dba12243c8c18d24491b762ac8e7b0f6a1eec74d86ff15061b7483389ac8dbb30b45898d15122d15de2a786cb0a660eec153813101f219e433087910aee1b7413e8fd3047e1f2c7c191270b7a23023e5c72503e2159c46046dd87360ddc73d811f025249dc1af82871e9a3bec0f881e48cf314cc14d886b0cf219dc3e5827d0db91f2e14d839b06ee004c34b88828f23000c3308f8d0aee1e443e3cec3041a1f162e384f68aef15dc4d647919cf600bc6cf8f5103c91dc68c6823f0f8d1c9e4ee849b131515de2ac87910aee1c9a3acc4091cc51bd628590808d4701449454621805e33c22b7d2d3234512267a4856f123909de26d869d1ec6378a0d2c3710a3e0692138c29b06ee3c7c6f741b98a6e1d6441f40f981ba))))) (q (q (q (ReplayFast.packedGroup 6 0x12c40ef853f03ea28e20efc51902be27da059c98b000e15ec0ef894a815b430408d8a4b221602b405984670b02477441f833b13bd077e86081070ce23c6c48f403f91aa06c401f8453000e43040838abf0a7e23443db8ed903be19c48588b2883bf2f942f08b0101a317546ed403f8956114c003803f0cfe077c29f84ad0a9e0344338883081a312b428c85510f6e3a94928930106f6001c95085e1095a14642a887bb0dfe302c58585d301a2363486e41df800e00fc25584ad2602114c0d883110ce2077c0838ef3264e14d404b834b0a062ba484e8ac6869714642a888850f6e130c56241df83be2ba2188c519155a0dcc82a88050f3e0d2c55241df88c22212069c5190a760c4201fc4ab08a6001c01a8501095a146429f85510f761bfc86081071496025c08d861b0a3212b429f85510f6e1e6c6f584c1021e19c404b87bb0dfe43743dc86e70fbe17845a980d310de174c05980d121c2191c3568d95007e17d406285ab03bd186e25690dd16123454581450188a606c40038aaf2182041c2808a828b9f173c55044ab92ce06c4003862f0c36193c29f84ab110a2632327c51912921e5435e88050f3e0d2c4a2462f88a6001c4a590c1020e140448f461b9202244c66f890a88a7186c00381b108a6132c526461b8af614640d880070c3614fc31784ad0a3215443dc86e702be29c433885d30d6a0ca450a462f895a057c51c461b8a3212b422b457b8362001c28c92f10aaa1edc3878c1a88a728c45f28943154614fc0fa43d18b7a11b21e0c00717f9034e3c6861b0af6034c64e83c118b5034e2a887b70f0a17f4069845316860f44594461b98d6312c2808b328c0f327c2508c2e8c0748cc5ef45f3865207742ea8e05206a393a261c3d124ad043e33884c3021e45420e7c4a7014a15543dd86ff0f6e1cf42fe80d3153203dc079822f039e031c36b45018ce20ca42eb87512161128633883150ead0f0628d84a107a217cc3db85510a0614041e045f38f0a1e6c7e243e787220f9a2c3cc61019a25c228bc89f0a2d15fe29d882c8ac70e3c54f4517871a1fca287c3cd23e512962fd8c7a89372abc96c8ada892b22c47554489872e2ed2226c51b0cc9111e097819285c3129c17043e78a7e20b21d6c1b115290e2e6d0921287033efc09742e19d66155a127c00716d907be52889708363093c17081ef004e06c464f8c2718fd0b8612781b105c231fc0f78bcd019e1274525809721c10d2663f8bcd18820eb464e424f836225fa0f7c1b105c2052c00381ef12fe327c5c98c7f0ec231aa0f7c24f029748ec0f7814b16d605420f7c3a31042071c08d85d90a1e33120d8c2e1036207bc1a4914f21ea185c61b895f16f62ed466e90bb18910d260d882e101fa14ec1a480270716146431183810aa222143da898d18f6323c78183a58e6232ba1c5c2e1036203f486081070692009c29d85190c460c461888550869314ec28c80070c4615443da824f0692221463d85e5191d0d260038b6d17ee2fbc42a8c0e849f0e8c8608537113a0e248c9823d0c3507be0d882e1000e39dc0f780fd21ea43cc30b90ff018633741c58027049e0ebc3b287691d4a1bfc31180f320c22e8c0528c7a849f0e944c641ef874e06c428c82e10a9e14ec25f824f03de1b3c28c853b0c4615443db879b2182041c96c424f8a761464013824f06910e964a0928912a90d2629d85190949093e66e90f725fa0f9a0f7c623000e252c5b68bf717de0d242f9889d181d06c628c82e1000e14d40d881ef09b6453c87990ff074a18bc4af8b7b187a0d5460b867106d612740d78295062a15440838b0683df06c417085350a32001c07e896f097e111c0138489089a093c779810703de323c96c849d262511364c6844d12bd12260038447004e1464860810703a7074c24487b713ba1542244c79b25b1074e28c92d913161e6c24d888683630b8429a85190a9e0e9c24490f30c2e43fc1aa838b004e06bc0d88107012e1b3c1f3853d10322f240e98c2089130b8428c80fd12de12240138495020e4304252c381071e0f9a24ac4a5071e125464044a5800e39dc28c832725b21e2c1d54495928219c4714448985c20e9c2a788cf0d9d1136779810703dd111e88188cf12be2f8c127cc49049e30f21f3c0071cee34d21c0c9411792093c5ec4349800e39dc95e8bde86233f1c96c41d3845a0d8c188865d137e074c3b2865f0e7a47f441f41b98ce206e2170c34905c20e041e4cb9321d631fa1c0c2e112fd0d2653182e185c20e0400383490e1e1edc755851903ce453c3fb895e874b2f8c8a78c0287030b841b38519000e0d241c0870f0f6e0e941d9870517110e965c388d08703001c4a5844d16d90d263aa894b228a2db2170c2e105150c5e70088fa85c3001c51c85190c2e25bc2aa87b90dce29c4141c6711b36285213bc68f1481093e24e888483730c54842412386e62312068c0d1214504169198a4081a717f42528bc70aa103469838648800f0a9c003802701f20e4c29d80d105c2034c082847907ce15543db8ea51a36161a082c9fd13ea3f6c4ff40d382460b841538007072614ec09c81b9020a30fc0698b2c83730a9c07c800702720e4c091827706720a6c17080d10a76155495787c10cd20f243b6906d1922197c303892e824703e417081230a2e3e3a091c2a701f20cf40038139072e) (q (ReplayFast.packedGroup 6 0x1ed43db8f030e1e00fc886850514e2297431681f8807f00fc74b870f0f3644346f58a6280d320d41c98a6280530e7429a837b03fe2df2012c043004a005400f802700521bca01fc1150222298a014c835149200a453840258086005400f8027004a31240148cae804b005400f802706921bcc08a80dd097e074c1e280250a32310464e8029864a0f1a012d0950f6e1eec3dc87c10e7a1e6c3ef83fd0eda00946208c4716f604540e984d1096208b41b5865f0cce01a441f85ef045e0924322803f0c4e18ac0c281370051010e0218015003e009c4bd898b0c6e18b419583bb1b6d010e00f8027170e257c4bf838f008500560598139002a265c00f80271a422792059c01f004e04e40598020827300540a98139132e007c01384cb13c904e60108df10a76007c0138139035a29cc64f8c8f093a12aa0d6c01f00423a5c6f8853b004e3bb432f85550f721b9c0d690831686366c64e41ad942a366c5384153802a007c01392cb035a00846f8834b02a506b69658055132e276c47686e305c1068e5a9862d1675054e02a8015003e009c0a989e5132e276c47686e3094e12aa0a9ce97003e009c15380211be214ec09c81a3035a054c19d864b21ee188c15080c31706400c09791cc835b007c0108df1004e14ec74b80550d3a15546f187b704ee1c3c1b6846906a5068e29d8a4918824b3c08c81a28273007c013897f099623ea00ac01f004e005409c81bb13ca125483089eb100e090c3b689cf19222c944d94139802a007c0138055010f1d1c07e4015803e009c043801506c606ec4f189e50a3223b408bc53d071e232200ac027054e2c940d889f3139e467c5d580151db9021e3c6805501fa14ec31185570f6a3c0c043898d18f60e94647408780aa03f486081070c4614ec00f80270a9e18dc25d8dd7010e32743168c7e821b27cc85e89c280eb06b44f1404386c63afa00fc04315ce01d46f88021036e007c222811700862a8456d8aaf152a267425885590f721b9c1fe87bb0fbe1edc3cd8ed9022a0dac3388b3507961f54195910f240e0ae426086930d6101d600f8117008607a409c800706fe03e429d84b110c22b6c75587b50f6e1f043d1870f1d4a1db403a8ae91b3a2aec23c833d140241ac987902b0ffa447414d8673013e02642f88ab5021a2b4a03ac861000e09040e78149140201d456941e9803e045c021853b09622b6c5578eab097e1edc255879b140206ec59a899c803f007c0648f26803f0154979811700861f3421d87b50f6e3c0c387879b003e04e4563873115a5007e557801f158e41fc574401f8f9a2b1c00f8a0124a6126a08bc91500870adc0f4828517ae2f3443c8117062637c40108b611372010c5e44313822e12c429f85190aae1edc3878755145e2c9408b8021072626e215bc2851dc60a14722871f0dd2032c29f83130b1612c427f851f1072025c5778a5d1496323a142c9411316385c14241e98a7e0adc19a81e9022e2ef483f8bd683d3015408b853f177a2f645eb8bd1229a1edc3e0870f0eda007c517853703d10e2e1b1882483d3045c1c58bb51de607a45e64335889a31e43c68312856f25044b4833483d3041c043414786fe0ce474182af05363f944db81e8821b14f425f810d07d2051c27142b39226130c54f42459abe11820e9c5191d5612fc6cc41bb964a0082043c51903a501560438055004104d61c8856281671d1c6f8409b8a7603340598439090a137439d404386d612c42ac87bb0dfe1edc76c87b51d360cac29f80cd21ca12b468a81bb069a05e40358043013604d415982b70dc2091431288cc819337c4010406980d2032457944c3819e032c568410f821e2d8a256c49d019a03d2255c5530ea9122693791e1182d119e13b8a6688c3159449f445781e640b40dd445380a605b21e0c36306460ea21d6c68f182d070e1fb902f00ba070a1c9c53b11a214643388fc723f50dce1b1857e86970d8c1a5435f8f6e43043cd8e9c86a71d54635434b871e15fa188c15503290bfe1448020855f0ce42e841f98a7a07e2156c36d13a10aa61bb87d88507148c269424f8a4a1b4a121c37b1ef107d61c8848883bf0dec42341cf82ee03e20dbc2a7072504e61538138821f0d7c17f40c58b8a184a059c53b0f0102b6517862d14b901064968dec804300845c98021174202b402080210ce214fc468868115f502b6010824e80830eb4010c54f0d964c040108041000e00d40568acb168502b601083c0808306c401080ad016614fc02040b3804225fa056c90d13fa43ac564404194c607d464e403f855e0ab498a402191aa00fc28c93010362001c05981df006a43048858a4b020e046c04b828306d60084573853f0ce223443db879f0e7a1e6c96c80fd1b2637847c98ddd04860eec6d88581062a0aa40448c2d06a634e40ad81b71af5008600381b1260200fc05981df006a0a0c1b58a4b012e430408383ff0a3205dc25883110a7e15643db87bb0f361bfc07b80f3018a031c33880d3021e0d2c26a80fd0082008405686d7039e229a1a5c1dd1b250c4605980070362077c14190c1020e19c478d8a8285073034525809709622abc2ac87bb0dfe34545fb41df816606c400381df0506132c5384283800e06c405981df0a3212c4188853f03ea155c3dc86e705050c4605981b10a3212c422b41df83be28d444c8aaa83bf) (ReplayFast.packedGroup 6 0x1c743d2860317f903b609a801502a2054c0768135218a00545578e7701a503b609a80151e22025c43f8157218a2abc2a180cb23862dbc38f830f0dfe03b4033819a82a743145f14151826a431400a894a82932a9c89c81399e8a0a0a09ac015266a001c09a8137800e302209ac1350097001c0254135a186261208bcb8f0bf617e45c0401f800e30aa00ac015022e007c6b186cc822f007c6b18069003e358c14690c10236292c29884db0a920a9c30580ab021b110c02dc515079a194c8e44015803e0a9c26d80150515009652583891331005600387e90d960e242ec910b14961b4405586f10eee054402d80150dc9007e086801f004a3684193907715b504362a1801f1b4200941b78327021a3e6c76f8bcc821b009400f8da1064e41dc4bf40f9800e03340658bc2803f007c07c8135004a413c08388691799007e08680f9026a009408b8025003e413c0839033012e21a45c9822d0cda2c5a00fc01f022f327408b904e803f2c94827810710d2007c635413581f200941468c410a620e140d78117820e21a2086c94101f20094086904f020e21a44bf410d81f200944ac852312b614c450588691006041c3a087d7035e025c1c28925045a1ef207cd335004903760038bd28193001c4c3402581ba03240128a9f0a860d8c1228ea281bb032457480dd004a0d8c064813523863a6c3b1899a81bb03244c640d38a863e6a064c0250192034c6d083892062025c5eb8941154247e45e440d3800e0d8c54d893b0a863a8c0668bc28193009406480dd2182041c48a838f06c62b6c5738bdb0ce21d8c3b485170e863c0c3ef80d315a503761b185431f36262c4bf90c10236041c1938bdb0ce21d943b3879b0dce4b6426a86b50a420f3c2e685d312e2178c4b3888908690326003802501922f6c3b386e701ba2acc0dc8ad481bb001c01280c915c2243c5ed87690fbe1d8c7818743071e0b6c56680d38a8218b4067849f0cae1964322826d1dd6191c119848b221e1614302804f0f9e07f2064c00706c6150c7cd8986804b1f8c01240c1974632bc64f86711e362d52059c49f0932316a04dcc8d12f612bc6274069964a0a3202ac007191500960128069013615045ec8c7b195e015464f409b81c61b24043c0070c6e12ec65589871aa22f4a03ac007188901a62a08bb5188230dc6238055926e12fc290843920421962012c025187a31fc64790c1020e1b240038987195631dc5e98b9f0a420dac1168a990e7e1e7496c402598fe30f40128c8e8053001c61584a115c5009600384bf21821b248e48107195631dc5a7865f0a4241d46cd401f9a4e31fa00ac33b0612198c8e44007802a007c2bb80068043269c0a3401f804a007c4a58bfd14723034258802118da303a010c02512963034258801f1d2e28e45fe8021138603742ac815f0f6e2db43cd8df11dda197c1274021803e3a5c0128a3917fa005401080c90a76450c25f87b70e1e1e6c0148eed0c2a197c26783cf00aa0a245f14055a5b6025c7f38437164d00a600f8025147203248a187b70f0a1c3c3da894b17de03045fb4027851226ca012c027003e00a4980802500aa198488b40558a3e23b44d9815f096227c2014c0150aee0082013c029003e009c4cb88fb1492380446b4029803e009c4cb88fb002a29c418b85590f760a2451182291429009e00f88fb004e007c7008558804f009c3e0876d003e475c50a4027802a008400f8289149100961448014803f009400f81cf1296303425888d7004a007c0e780dd12962f8c60684b116fa025c7918b0c804b4c0400f832b077636c200fc027003e015401380f91386007c01289e3064e12749714025804e00a44ce80f91386273c860802513c2041c07e80d313c900a6013801f0052015607c89f3021a20143cf88bb13c500a60138717003e009c00a8029007e26cc4f884b101f2270c1b5853f0aae01d43db834f0e7a3b644d681dd048e092404b85ef036620fc08390a4807f0a242be4029804e007c02a80fd13b6146c29f84a70aae1ed43db8f030a36026c4f14027804e0054010871500522c945634029804e032429d801500421c5400f851b094e155c3db8ea505fe2aec0148ae91af22b9a014c027002a008438a80c90a3614ec00f84a70aae0bfc55d87c10eda05241d88aaf06462a0a013c1bb003e1e340138391019214ec014803f034e30bc60e848f185900fe014802707220054010803f1d96010e6068bef0f06303a01fc39106e60322014c027263a0e44064853b21862fdc1c58c8c804f009c0648021002a127406683b325721ed40148439051230da014cf030a761d2426e882a804f008400a82891879007e476801f002a008438a8237070a009c064401f802a0084144801e804f00544a5891511fe1abc4aa401f802a23b44bf895f004214641b1871507ce245200ac029007e005400f8027145e2f245eb851f00d100a601f8043003e037401382a702ee00a2021c015052d00fe01f80c9002a26e201fc03f002a007c0138bcd0a32125475584bf06be2f6201fc015003e009c5e68631145d00968a78242802b007c0138015004a279c021803f0e8e37c41e48a62807f007c013802501ba00fc021801f004e00941b7801513ce1474620811718fd01a62ee910c807f077c04340258086007c0138015004a0a9c0bb80dd005201a46f886610ab2))) (q (q (ReplayFast.packedGroup 6 0x14243b986f11de600cc452808b22ce0bdc1ce83611df212ec1f383b3006a20fc7b090fb116e1784021826287cf058c1e1815d220e358c66984bb1a7a37540758438878703f400a815d02c6441c04e8d6319fa0f9c99386f11f220f0a0bfcdb519a605fc6b343c39cfe0cdc1e143e782c633f46b1837b07860f9c4564439871e0dcc2488232878f358c1e343c387862242211c39d06f6108c0e3810106c1108e1ce837b0a121cb477940b7816e08a425d8289048718dc0038dd68453317c121849304510cd6025833487d3012c06443e7811e459a1e6c54503790f2e871875a8793109c01883de800f001c59b409d800e02721e3c0070dc90f160038c048787001c5fc43b3800e31d2104c00704110eae00389b0874b001c54d4393800e12d21c7c00713050e2e0038a6a86e7001c4b5436f800e2f721b5c00718c90d7e0038c9686b3001c64c4353800e2aa21a5c00716cd0d260038be8866b001c4e04323800e2f8218bc007180d0c5600389ee8627001c4ca4305800e24aa17fc00717350bd60038b8c85c3001c57a42b9800e2d3215bc007143d0a8e0038a46852f001c5194285800e2842141c007165d09de0038b4a84db001c48d4263800e2c8a124c0070965091e0038c888487001c6434233800e25d2117c00711d108b600389848453001c6394219800e29a20ffc007192907f60038acc83f3001c5f941e9800e315a0f1c007195507560038c7683a7087c10c8dfa839f38b470782111c9d06ee6bd81271a7106e62988ec5018106de2a388408367150c09e8beb03c61a9c6aa41b18d1e3b4c3d387d2835f06bc50180a5141906be05080a315e1012602481bc835b15b46f141a7800e29b20a7c39106ce239a0a5c14b154e19ac556414b8cda108a0a4c545102903160a7865f0f521a9473c40c1801e0a42021cc63008639ac2078e5a8087104c96f4037800e3162007c037051200dc7568b25002a03f48a780430a623e2443f800f097101960328b410cda2c12032c66b0ce22c2a007c01501fa0564007800d23ba0fcc03b858101c60192021c6cb000e010c060801501fa182c4478c55018a277c8e440c5800e1a5c31a814a8087030401b8ead164a005407e80430c720f8436590c11496223c08d80ab0de22da45ca40439d5a0cec2c4858100861b2a060c0371d5a005407e914f0182046c0a48007034e19fc5fc801501fa477406241a7800e005407e8a4b2182046c37891dd18aa178459b86371bcd052e59b8de68293007407182a2818b001c62a85e11bd103068968385035e06ac4da8b4680cb0bd403240378d9a005407e86d110fe0e14298912d164a3c447c48547006e182c006801501fa12e422191dd07e601dc062843110fa34c2021c0ab1495005600a8025a18643143654015804a03040218015164a1b248278107181e2db45fe805b8272494200ac02500861b24060801512962c346078bef181a2db42ea85f6802b0054144804381820054021814b0292016c5578c0f072246545fe405b808600540a580c1155e052402d83911496025c0608c0d23f22fda02dc0c11295010e02186cd01820f0c02d414981822f8a02dc4b917fa2fbc60681d517cd010e1488025018214c400a800b070a06bc083805b17c6010c0a48aac80870e44021405b804a21fc228805b00ee271c236843480b73c44055860b088621fc007853109b6157402d41538a464c2a09ac5491dc1030609a8015004a1b2482781071ac603040a9836f0cda21a46118adb052a0c543a58ebc82a7181c57440c1a09e041c3648289067619fc060866d10d232745a185f3172504d60d38135004a1b3400a8b97035a2ad40a98ada835b0c145258097002a2e5c6418c2d12aa47e461041a7826a009400a86cd172e2aec60b84a11881054e0dc9073112d04d609a86b70d9904d6012905d034e2b9c0d38153004a41740d68ae92182041c54a8a83026a2b6a0d6c015073e41742988385046e2c940d7810715b60c9c33881ad0fda3b643cd926525b20a4c2909197158906b63388d9b1505069e0a9832706c6069c4c591130ec63a6c8f08c8c834f054c1488015073e00942988385046e21fc59281af0402041c0d681a705260d820d6c543064e0d8c4bf8ea30762030c6358b430ed20a1c25485d50fbe45e20d3c391064e0d8c338908882a70a440128531002a21fc7888385035e312426d8201073e0e1411b8f2f04b2472487e869908da4a8c0c88df516410096012813682a3001c6564029800e2d3a012c15302a20054368839b004a052c014415f800e2b8a014c00700523262012c6cb004a43020a9c54d0029054699a80070da2005419d828902a243040838153113a2b845488ad5026a29fa0a9c6d12182046c525833b0a6e005426d81b502a6098c88341538da200541bd8289036a292c860811b0a6e136c1ac9193115e02342874151800e2d345ce8ca917f219fc2f941358ce23c6a086c36f0d760eaa076c007173d005600a8135218a2e9409a801501da043482781072066025c8628bfd181a19ac29182830d821e745b68801164a1ae42fc8bee821b04d40768015218a1b2460740ed826a431400a80ed20ba04340a88bfd0fde2f7a086c28d002a04d48628c0f026a21fc07685491e2202ac0078b2509b614c4862860b0219054609a801502a503b60768135218a00540a88aaf2386) (ReplayFast.packedGroup 6 0x3bcc00a896718a6274c55f813d020e2ca4040833300da3b449528cbf0e0e0e5c7b8806100be3a6c6658cc7196616d208ecc53023a31740a1803710a22afc8388be70fb6314208ecc53006e0e2476d8abf03a204744e940a98152312a0e8c01518a5050e00a89d2823b494c34540a7823a029c484414192da293c0508b8081a705e404e40a981520e443c181e90722369452683a70da206e404e833107621da437f809d165201b4254918081530e9c1c88da5149a06e404e833107621d8c74d917d189d0216131827522ce20da011c5a325f10006295854307220da40768783075e08a46d492410ec61d942f88e9b03a21c3c0de902b028605040428023000202a436f86db01a6033411a843d0e721cec32682ab05310d2660c89d3186229342438c50866b0e3460c432984d2021a18bc79318a61a3c60c40f9819617540718d3a800f03e400381e0860f0a2431b80071bbd0bd614d8399060d0ade09989a885470ddc79e429785ea30320fec1fd06460d9c14b41fd86c60db415140f981f20e9406781fc8127024c1b042ad9c2a0ab415b8cfe8627298c08a8a38860b04f409f8ab085ff283c56f42fd8ce2298217bc56b22690bd63368671193507be0f782f515f22cc217ac5fb0bf22bc20f7cc7915ee17fc5a8417f848205fc0f742e19b0a38d40be8cfe85af183c30442cf86fe49046d4865f05ad0ae62ed89c70bc10ade2038d04855b104c3ac4223844631e212fc25f06c1085e10b8c46850b142c7fb428386622c3a13bceed0d99085670d8215039d09b61aa91e8848f14bc7bd4219843222342f48810847f1a746f18d0f169108be17e903682f3359466781791af508b67d5806121f508a61b491ca84472ef43168c608433223410c840f0802340210cccfb0812395210bcda71769083684583db0616218a104c50d112908065a38f88825b131c09641ff8c5a30820f6ce211cba09ac6a541dd9a0e33941358cb883b30eb462141c99eea15820aec4eb03921452076c3911d41039e14480e705122e82073c0ed02ba039c5d1415d8baa36e433e8db281db0ca45b640e78cda19ac5b240dda41e264410640b9822e2e42043c6cb01ba0324043802901da02e4073815d07760ee41948193026d039e05c8329066902e607683bb02ba0a240ff8315077607b405c81dd02ba0eec2f081d900f222dc6648d1904f6039c69941d98bc20e6c1dd83b9041205740c98201042e08f40ec4217803a2da40ab844683b30e6c45783611e9a2d8c4458091042e14cc10c823f0c1e0764184815b0a1d086683d8fcc842f08a48f8420184f6449c7ce82730402164c694801c84130994917814c81730eec0f6828903ba1f442f08289017e14cc1dc83bb02ba0e6c1048217017208f422082191ea2109c2379127225508660c9844705ee3d341434217806600ac0ce420982ba0eec13d808916d222da0f6c3bb002a03f40ad86f708da07762ea8db281db0a240ae83bb009603b4194834b15960c7c1b740ed9b1e0774076408781ba03241dd815d0512021c0f680ec83ff012c1e28d8e83db05dc01482090096363c0eec1dd026d021e06e80c907760a24043802900da067c0bb8333199249ac68c80a101d9021e06e80c9009605dc1dd815d051200a4043829715960ada043c087116e0f447c14087a182021c1e981e5111e0c220c9c2af1fc905761dd828907d21d147c0903520723fac821822d07724a840ae819303da0bfc10c8c0d0142085c08c81fe83db1d1482181931fd640e481a81db03da17ec15b834b05ea0ab433a8cbd0232088c6b841ed8e8a410c0c9903503da0d2c83282f483db1d1482181931fd640e481a8f810bfa07b418b838b01420d7c08c82179a2634441118cb083db218c1a4836b0ce217ca0c9c27705c217f42fd828310c60ae20aec28907d23fac81a874503da09dc116828907d23e043a283b920723fac0ae8193206a07b4821822f0572218c123828283db334c6da82231bc9064e3a28feb207240d417083ab042e064c0f6823384e60bda117c6b725423fac81a874503b608bc10b8233050908be9508feb207207b413982f722ba064c189422d85120fa48218745045e0c141c780b10bf608b41be8862845f0fa413682891fd640e481a8745042e07b413983b902ba0bdc0c9822e84c709d4696888a848f12a422285fd014a348a119c0a104961cf43a087dd10063b3415c919d048d0896753911c83bf12a494041d58ace49ca0d2c2cf1afd05fe52880a114ad058e0d281630bfa12920b1c85d18f1054650c85fb14a902de51088db14a502c649386c90191021e49e8fd2803f358c00f80c8806b410435c401f9ac602dc1bd839d006a152c0e380b10356453c0ef809d245a207443290ff003e05441ac8225026e021c915802900da0a2478e921501b905761dd817e816f00d46b181df10ca075407680550ec20542043c8ad011e0b0a01ac3c7010e2c9414580351dba0e740e385090ee6113c019888b04ea108a043c0351dba0e740e385090ee6113c019837b2322021c44582370845021e6b1839d038e12ec1bd8edd0a1246443b98637000e02dc1c78373046612446eb403581fa00541bd816324560dec1ce8163078648fc28487731de600cc452808b05ee057437891071ac600d450285e7050e021c02a403582ba058c8838d6301fa00541e1837b247e)) (q (ReplayFast.packedGroup 6 0x8fc04b8abb19060bc448481d711dd0bc637583b0847f06dc68e8095018608fc176c90513f2028c55b423f9fb22452053c0a7017e34720fcc1fd00aa00a40c7804503f206b46ed841f083607242a48fd5047e0ce487e8ee8847f08fc2ea8ae685c7465c14841fd8052063c2f0842108520a144218045035a034617b8fac80ab0b8c01880d11d6a063c06881fd0ffe01140d681b51dce0a3c0fe87e70d3a0bc402a427784ee0a42171c2e301a21782171c1fd01a21ffc0de41fd81a200a42a3818f032205cc171803110b611947f989af07be26242628567052207f436642e38052151c06885e1037a411486c818f02e634bc25c91d90d9a44cc7768290837b06f46ed42299b820ecc6e841fd870e25948ac41c7853237220decdc9071e3702074c50b168e411442140d180ea07f45248075037a071c0fe8a71031e03a421480d1142903a60228543061e2dbc0a480e883fb07f41c8802900ea06f40e380450a86063c1878f3f1fda1d8c74d91e122da323407484b70b0d03a602280e91bc60bdc59d8fad01a103a634381ad1ba2108414880e91bb63474320822883fb311c0de8045031e2c840fe81ad084203420fec1bd03f301dc03c869d05da0bc414782910d9a269c56e41c7808a23ec4af836707220c3c1d487631d3616bc3b2879b038e0ce44aa41c792961f0c4bf41bd80ea00a418781bd038e29240a48a5c838f06dc03381c7186e30f4077c0a3019a124c07786fb0dfa3a6c3878ec922f9071e1c881b71e7e3fb43b18e9b23c231820dec91f12be25fc1c8898b061e071c1b383a90ece1b9c3b2870f0ec63a6c0c7802900ee1d544a5897b0672151428387c712aa06f421485d50fa60b8c6d141c780ea23ea0d3c07900ee06444268873031e14bc1c38f891ee6107c27b41738a8e0a1442b820082bf0df41928a80826f05cc7294075837200a2025c18f005215240e383a317062022014c04b06720cec060802921fe01140d381370c620d62014c30f00960ce419d80c103fa0324014832306a60e440fc83a88053012c19d802900e901561438237052100a6014815f01920e441e087631d36478402a404b877601d406483a700950e4e1ff839287cb0ffc1f743db87fe0fb21e8c3ff07d509261ff8248806f105401b43c9882200da038c071006d0f1e24b8036878b12bc01b43c3881e00da1d9c40d006d0eae2048036874b101c01b4397880a00da1c7c403006d0e2e200803686fb175c01b435f86be398a0bfca5102fd0bd619b82f483270ce40c94373803e1b42054d15701510dbe1d380c086db0ab4460410389d6040a1b5c59507910da615692e68567000c45a4245848a0aca15bc2b71c790d7e6c584df1cf106b60d68d7a866b0cd44c543558bd614521a5c43103a212dc7d3420f8696083c53a434b8196033457e406f80de00da1a4c09d164a27c44f188ed1366127c36489f30bf626b483787dd1d4a49444f240638b92018c2a38f0c82ff05fc5c2433592f618b44a0416d80a61f943f0816c834b067473f809c82f720340bd81a481a7065406943258ba600da18bc331030d0ae615c8042856f361c6814043808610d401b417b82f605f465d42ad8a5e0fa2155c513098e3adc00e40498092236214cc3e5006d07e63b18e9b23c207e2141c66b17e108d64618980843319fc35f80651ad5012e025833e83d307a4199832f063e27120f4c283134501ce039803683a310cc1568036828f10bc10c803682874b5c01b40a98ee6030201bc0a9006e30c208ed177028d017e7a08f3a806f017c01b86c91896317408e8a4d18b618044b3405f806e14b42f18f8900bd04760a18535023a00dc0e880150d920a742f18f8883a3274c0f4811d03a200da0f4c143023a00dc0f49033012e2c944b38b7f18a2316c627866b162e0d3c8fc41e9823a007c55e811d006e007c0a18b25150e241c827810724a220041fe924714ed050e62d8037023a07a40a18c4b18ba149c11a86b90cd6314211ac5272066025c40187892132313a114c2611bb9050e0a181e98d9204720a1cc5d0bf2312a08ec0a9186101261c88ce90ec61d9474d80488153259c0548bb718b600dc62793290c6e127c08e85e31bad047662d8967189e127c0548637176e4ca425c8dd6815304740548c4f054a259a08ec05f157e0e8c87989d3023a317487f8c510b3e306208ec037157e2e5c526805f074643cc0a140a9823a2afc01b805f0a8e259c62d881b0151050e0a189d2809315141c8804922d9047608e8b7f149a0e8c02f90f313a607a462e8881052608a45f3905902220c9429483b118961d947768ed9196908a61d38ecb069107a6295905917ce3b2c60c833506323134628411d806e002c5bf40f9851e002c148405f81f2274c02f8a4d023a30c40a1c83b18a1047602f8a4d18a603e44e98037023a2f9c088832b02862afc09e89a903a31b2462e414381f2274c08e8be70656017c5268111006e1b242c682b718b904764b3805f149a03e44e9803706ee047455f86c90b1a0c5c62e813305360cdc83587091da22ca208ec96718a603e44e9813d16523b443838e9b1966313a07cc11d00be293418b8967006e1b2462e905d157e316c8ae8b7f05122ca42f080f9176d04764b38c53006e017c526831720ba2afc2a18c3106ce3a8c0668c4e80bf0c5c01b853118a60b6c08e8c31003e) (ReplayFast.packedGroup 6 0x836106824381ca056c121867e841b03940dc854702b614bc36186c50ac212e4164820d05ae0c1c87e83f910850836018820c860f131c16b91d9005604bc1e842c982b6065416485e120124aa487e8f0f02850b5e072815b04870b2418391fe81cb03943688087097a09a412140e581920f140f140d982b60ce475880d91f1213dc34a868909720b5c07286cc85af0b5c1b4430782b6151c19c8eb109e6144c27b868905963e9415783390c6e484417ed2311bde0d7436685ed10ed0bbe862836e834f0e4436340d7926203244aa840b0ed21f7c18d838d2296151c4b8898b01ae185c4bd8841034e250206bc931074e03240dc891512aa0e3420587650e1e25fc29292e9020e25ec2a280d70266065c0148194859f11d437a847321ae10fc6a0884281ab253c06a8932857f431400742b590f633ba156c6d1060e3bf40434037899a00da10ac2151c090a5634e82351bc50a4e14d833706ee37fc15140db87f6036a125c09306a908c61bb8399053613647cc808b232508be49b83ea81f30dcc00f80f8845322dc48f42258a5a3f32110c6a71aad02468d384d88113024404484768397072c56d41db9cb2340c1cb8e6081370f1c04d410ba52e01840bc40d78216035a0d2c72320b63f7c81787f082a30bf451b41398a8e3b0c438884281af471c06b409381261452091c1a50db2010a088c2ef194904360868a09063a28ea086c32d0632281a05bc0b7144617f40a8410b86ce37e207aca61022203a65fd8113146d0366156875d07d214b4074809d01b20ab408580f50abe3704790901907b2377418781391ba2112c68e40f587d214b419b83d901e9042e1f483cf01eb178407840e987d2056c19c80e9033503c62af82291bb5039619c829b06ee37bc8db819b024a3ad206dcdef0ff2004a04cc09901b6370c1c58dca81b70ecc1d28dbc81b314c41f4409f8af2408c8e940999b8e36fc1c78dd280e308dc1cf8ecb1aed009e013807113e6273c4d6822123ad01c611280db1372036404f8027139e23b404c80c300e226cc76589c3064e0afc7ec4071813e0894038899d11da02641d083150b1e265c06187c90a4a279206dc027139e036404f8071133a02641d083150b1e265c1b390470ed21f7c4f1837913e1036604f8315013a12dc4f880d90c6e3da46eb40d9804e273c476809f00e2267404c83a1062a163c4cb82250186027406c80db01e21c0404b80a1136608dc30a8387134e3dfc7928266813f23b44f1849f13e102664f88071133a08c401389cf13960e3418a8549013a02644cb8b25172e1dbc4d989f3138627a4086867513c90266476822500e2267411889e3093e009c4e780db01b209a44e5838d018620cc1b3812313e633a42958e8f075e26cc6d48097013e02643b187650ed217c438786ff0ffa03d408380e503b6270c14a810b0795076e1d1822f059d048e01389cf06ce272c1c6812306360ea2091c027139e0d9c476822500e2267411889e3093e036c06c83a31396030c04e87650ed23b6437f80f3012e02844d98881046e185477683870526099c32f81db045e0c6c0914231939623b401389cf137208c44f883c50496265c1b382b50ed21f7c4f18379864a3a1215ac027227a273a125c02700d20272118c9f1062a027425b88ed13c63da431b849f1bad08964f88071133a0c547c589b911da278c7b48637019e34fa110c7651d4a44e44f24071804e273c4768071132e08c46d54071844227cc0138071136615f404e4221804e273c4f18545115223b2078c027139a273a038c9e3004e273c15288ec804f23b44f18027133a01c44d980f113e101c6144807082470ad44e1407193c6048c4ce854513720c5404e89f10c6e23b407189ad1aa212dc03840f1862a0d244cb849f019a028474786c913e5009e18a8349132e1b244f989f111da391c09189e3093e009c112911d10061d0437f80c3051226cc05080f1049608844d64027862a1b244f989f10bf6009a091c315013a27c44768349132e1b244f983750a560e742a4922d1c8e14b44dc81232356278c7b491b901c2127c3778ea9011e26cc2f783791ece11dc26c803c8247048c18a839d0a9248b42c68fcb1c8d048e18a8549013a0e744f891ab0a5a06dc36489f30a2a23b41e28349132e0dd4295922d1c8e3da48dc80e11706023c0918ea9136617bc1bc89bb23b10fb623d847d1a8d0866041821887d7356469584df1a9905ee0b5817a827330cc58f8c3514860dd409c43e78bc2050a1e8c029005647121e0cf2924c635121c9c63901890d666f183539de23782191cde31b621aa46ed4015802a03f2178c4bf102d0bbe3478c2c858706f401d8ac2847f013423e81f907a107f607180e100b216320fcc7750725000e00183de83af0bbc16141c198f231ec8548b32834f0c941e38e84831b0bdc0c64135822604d2095c545097e051414c812b0381063e6bf8e3509be39220afc5410ebd01c603880b3227d04e60398874823b0e7c08e41358272415203ac63704d2013c2d481fb0e661dec1f284db0fcd015627b841f040100a61dd8028809717846ed40298052063c03a80551012012c8e7405580ea07f402a815f1bb5029e1b381de80eb01e40148075026a0a3a03ac1f90052151c0c7807500aa06dc03b81c9083e13cc2638b690a2612343668079061e019c05381a710e6)))) (q (q (q (ReplayFast.packedGroup 6 0x24480d813980521eca048c42b07e201e410e81f9031a02641a480290272056c897800f00aa0e7c34a81c904ca0be4161809105960aba161c67f0b4a0ee44414265873e09941ee812e82730264215820906aa00a416f84ef04120d5410e81f9031a0a1409c82dd1c863824712821105850b767388e3f1d26388c6c482dd16322c442fc8b1a85870b0c4b88c79093e2caa16fc285027202640148e6b1c8638247128e791ce6084416f883c858711246f240f1834e01fc1b9821d03f202a41618fbb01e10b0e142821d09e2177c0de41a786e6014c02b80770152069c0de407f805201fc0168197058613bc7dd832285873d440148079058501fe03f841f1b910e161658f9686e70dcc17180291b590dce1b582e30062398c1c28d6d03160dbc142842506160dca1c2c21d05c60dac73180310052041c8e283151d2a0dce3558e6685c700c402b912484030b8c36641a789ee16e410e872e832315140d3895e81670f1c059898a81cb050c7774099858e06340a18087058e02641b980430322062c1008fa50f65026604c8599071e0e1401482c7028606340728df309f10396856838481330e140148197058e050c072818d010e0e342158098871f0b1c0a1818d010e0b1c0c6867f070a00a40cb814301ca03c4215838d89de03121c2c19d07760de610e81c886e700ec26442ad8616031206cc0d905590bbe17782ac859f0b3c1564225844a0ab2123c24705590afe15f82ac827304e415640f181e20ab202ac05505590dbe42182ac83fb07f4156406380c60ab21a5c34b055906de0db82ac82db05b4156417382e60ab21aecec705590d5637c82ac86933354156420184020ab2142c2850559082610482ac8393072415641b983720ab2005c00b05590ce65cb82ac865b3a4415643299db60ab218ecdbb05590c6670182ac862b210415643079a2e0ab2181cf8b05590bd682782ac85af163415642c99c8e0ab2163cf8905590a8681982ac852f3ddc1564287a0ba0ab2141c809055909de7a982ac84a73d9415642439efe0ab2118cf5f0559088678282ac843b151c156421b8a920ab210ac6c90559083625b82ac83f3158415641e38abe0ab20e7c55d0559070629882ac831b14bc15641438a5a0ab2096c5451909046e23d85ad02a1043e43382ac81d7159c1ef40e786fe0b1c1b440cba0f20ab2055c94b1016257a038c0ab22160ab415f838500e2430405540bd8862050a055c2890d99021e6fb87ac80eb01d400e8086813f12e46664087801202046674075810e01d4144801f01cd021e043801d206601d412c82530512025c298904f0012001c1bd801f013e02ac7c483b50776167466784290f6502ae14e80cb17323c4c14d833705ee187a04fc08700ea0a2481980970012001c05e809f053a032c5cc409f810e0074819807501562c94298904f06f6151c46583b5013e110c28a40bd810e00741a4903300ea02ac82780330a62002400380bd1f12232c5e08843083e333a05ec033053a04f4547811a80eb021c00e83492066413c004800700ea0a7405e80eb027a043c547803302373db465f410f86f6007c789829b066e0632075c087017a001c03a801d209e40cc019800906f6007c14583bb021e03ac08d410f9fa648ac3d783d30612424c3f3810e823719fc0a58d0881d73c4c14d818c81cf18dc2e78dde8197032c92591c2817b01d400e801f02de001c14e800906f61a74667922b00ae06b203ac087003a413c81980330a620dec00f8f890a8e06dc38586a1017a4a441da83bb011604b428a83611e2a131480e828b0f8e0a1c77d8ee51e86031200ec087209e40cc0198531000e0dec15f90c5002a3e2408d83b50a8e1c2c00e81b70d4203ac0e7815b00aa10a4212841f02b619fc2d9861d07760ed41458f810dee1694441922f16c6039c06481ef1c5e3a0403a8e6881cf0a2c30e83bb00ca0a5c073821b109e17f40e040eb802a00cc075401d8a8e0eec1da88a10152211432d808b0e5200740cd80571ea206f2004c00700121b2a0aec05d1e3100261dd800881d71c2c8c9808b01d50026004834900ce00542988f89039e1574819904f00660afc862837b03361ca404580330e160ed4075c65b0a290026298904f2066007c0bb806d00de00240758547036e0eec1da817d17163c5400692911f320a240ae901d041e074e6f182211a6503ae004869d000e0a740368d0f1bc500261dd806f00da05dc8279033003e05f40048d3901d6374425b81d31ee24a44144820e83a740cc827803317820234096c5472066413c01985310a2a08c4096417d9b6205f46bd41cf802a0cec7d840878d96001e00386c9010e09a400f80e2800f1b2419486c9003e001a0a8c1f907b503962cd821c81b3131c421400f81b21b34054815b0732066c897807700f20bd418182a10516003c09740d986761b32064c21503a6073a054c0a9097a0322054c0c901ca056c2a3855f02a200a4758912f108600b406c8513070202a442281958bc206f20a8c0c90972056c0cd833b01ca09da077c14b0f2a0a0c0a880ef17ea19c463e40ef81de31ea064c195019217840e840c982b605cc064802901ca078c2f083c51cd906560ad819500523ac20cac15b0e460654184833b04021b420cac15b09da139c2f080430336065419d86d908ba11ac68b86d081cb039410686c90485) (ReplayFast.packedGroup 6 0x18417980330286083411882b302ea004c0974033801e0eec0cd80611e1a15c42b982f3033a03ec10a8f09003a00cc02181cf03c600e40ba82c9137a489a01cc01d0026068406240338776066c16f82f3003a105c73740238ad627b200ec08b003a0cec0ce85e10552003c00a8399029a008c10682b3025d008e00e833b011608540cd800f002a055c0ce927d00723f7415481f307720e640a680870082008c1338033025d00e61dc82331e61007600e800f002a178401c8315041a086c21682b307760ee42ca819d03363e7407d8175025e066c02c821501162eec93e81d305122d8c2b74039877606740838215001e00540458095051200e204acf4d001e0e046ef408b801e034200ec01d001e005200ec5bb001e007442f819a8073079c6f1826f02c61b54233401d8bc21074007822d0bc2106420e82090b761eb41aa833d001e034c9548f0c801f003c2f083bb001e09ac0db8215229e067493e8087011616e42de809500724a7402080230512007204ac00f011616e42de8215036e021c135927d012a3fe40118040812b003c04585b9042a49f48a782890586074a045c215001e09ac93e819b02b6453c2ed856b01160a24161869b03a5022e00785db0b2e15ac135819b02b6037410a81b7010e49f4011869b0081008e45b81ee803b08a431b82cb116e0392007c02301e2008c00e837b057e070406a91930542022c17a818b00521624012821d001e0ed427a400f842a003a00ec023042a0254054800f801e056c09c801c812b008c0818095003b00740584095804600a403283e301aa08548a7810f1eba02fc12c82891e0e0f04122807f0396083c33585d50192025493184f6821f008c081807900ee00a403283e3042a453c090828901c60aac0d7810e8243008c00e828a820703c401140e584462d4c0d185f917b1008e1dd8022812713dc05e86391b2d008e10e819d0336056408183770c5204840db80e509d2024c05e835b004504860908103024606741a580bd202e4b940494121840a066a081c19b033a03ec10a821d0cfe049415082f9057e048438581a902060312092c67f01f604bc01d838d0179048e25c8122812706740cd81590c5204941bb815b01260e2c0db81a70559024e10e80bd008613a427781e3018a4074049438b8336056c0ce8fa7018a00ec31c83e083c324dc19a80e303c10e0634e8de303ff2124347811103fe2eb2069c0d306e700a40cb42db85b631fa1b0c4db17a90b6e4bd82db18420dcc5698075191a29741b08377066e0a6c10a8c8f22ba41ac5c4871b0512470c5e44373850e007c10a802714ba423c64742db89b60b6c4494305860a307a1b0ca5d18fe18c45fb434987222b4a0e9c93703a50cb656380a31401091e12389d91dd90c860c682151ef60a4218fcf35223d0c7623d84831a8500c60ce803123890c360a1847484d309a46e4430b9dfe07e2180c18d058d0bee0888de285bf0c0416f82fb19190c064b88c79093e318217dc4a912f50be61a4801485bf1244249898a85bb12fc08987eb0a4a475216cc37510e90b5608989f6844b086c79c40f5863a0cb411240e981d20a9c08a80f4859722dc1078d3e815b02b453842c38512038a158d2830e560ac2142c2911afa0a3a138c7ab0e6503ae07582d880070fdc1fa8567000509a66ed83a51ba1099619883211821094e1a2830d068508f66f7803c84230c9473a41db999e376c1e48dc0839b076c0e68cf9071633fa0e6c1db07560f0c72940d5843a0c5407840b184d60854007914f0052262c0718637066a247c2ea8e4d1ab60c7c06a8902803b09ac10e8215062a0a2430e801d131602c448f85d51ce5007600e813904d601e4394823d00520a240c5839b042a0ee41b081cd204e1a0c1c941cd839a498c19141cd818a0b5417d41398272073200ec02900f201941f1815b225e007406c8271025d0736135807900ca0f8c10e828509e6056c1294139805201e403b806507c6087406c836f032e078c5b48513047a04e43e384d9003a0e0209cc029032e01e409c801d04c904e609c8054835f498c3d94095831603c403c872900ca0f8c135914f043a085401482c309e2131404a8efb0cf6031204ac3e3043a13c42628fb705ea085418a84db059609a4144823d017e025405f80c50cf640342d081af0b5a390c713804f07ca1df439a8799063e07320d7ce4d1a4a38347158211035d0b2e49b80e31e510b0e0788139842a498c135813884a708740fc82850856094c31c84f084d701941f1821d08520a1427984f102b64872078c5e101e201941f181bc834f087439484eb01c903c601883df06160dac054806507c618e442c80c48123389473a826b1aa501fe54e898a80cb0dcc0d3807f00ca03c4048420589de0c8a078cdd1041202641aa8ddd0892190463c409186e63702032c373012201946e140ef8052065c10282af242101960d3807f050a08740328fbb058613c2032cfbb043a069c03f81f9031a0a141b9802909e213cc7188e0706023b5c0c58e1f1cae0b541088064812308740d3807f03f20634104837301320d5414283490052019c0788091084213c480f84f31dae062c16182d501de3732161c5971f590246048842b00f208740fc818d00520b0c90081970e5213bc16580c50b42400434190271d5e3a62165c20901c60a2c12c8eb68587)) (q (ReplayFast.packedGroup 6 0x7fc31e847b05120c1430c8cc280cb009c0b782a91eda018e1dd8e7e80a306dc027c5e1009b003c013801300ae0744106807306fa3412023c3451f0500ae007802b00730d0c1a2802f85360252015c01300560a3c148802f00720f54023828f073e0a442ed85b91e5a091c366404799b23b2c01e40398026015c1068078805f0834009805704fa080c3c3858307aa01e2015c02b00ae004c1068bba80570a4400781e9041a004c02b802b19d638cc71d802f004e01b44c5402f8c7e18f471b8e3904b6449c6fe82131c2100ae00781e9002600bc0158026805f0a44147820d088a33b467a847b0b5a00bc1ed87790f2e092431e803919e500be027804d19c209ec65b402b801e07a41068445008e01b40158e41005e0fb46a38151047e169c2d884db0d3e3942017c00f03d20a44147801304f609fc4b08257011e40dc1eb803d00c60af4131816b02f100ae036804705220a3c00781e900260834222811b00560c7413d827f18ce095c047903707ae00f403182bd04c605ea015c95712e60efc59288f48027050c00780310026047c0158f17058e05b41414013801e00ac0178013006218dc6ed8ddf0c7e3742009c00f0026047c229802b00fe00bc04080570062329c7e98f1708560a3c1dd8215053a0fac0f2823d0d3900be007802f0062019402b800f0056004c02880771f5a047c0f38453045d01de007802f0062050c2c8830a802708740078031002500ae015800f0062050c118402b801e49b40078031011600bc03b800f005e02040188289073608241108355005649ac2c885b71fa60dec5b18883042a0752045c0570116003c01880810856329c7e983d503ca42b47f7830681170eec148800f0062050c118800f24da022c01880ee8117003c08f84530776015c04582810b8616fc129408b877601141208081088a1e1c045802f011e0d0c1a28d93073e0a9c15882851f5204da045c031077602042158ca707aa3f4c2c182850b960e7c34e4063807a45dc7f84031841a0202017c4270101003e02b800f005e0834018842b00f2023c8144031805e083400780bb2632003a017c00f0b46015c00785e1017a00bc014801d2389003e031800f00620dac0068077852202c4130806584120d72031c057001e018c03c85951f3a3eb400682910d9a091c1bc800d05220a3c08e800d008a0edc14a8de30222127c7be4063801e00c610685e0801f015c018800f03a2119405e400f806200340a1802b00520074007805307a208341188f5b051e0a4412e816502023c7c0f2403180ae018c01481e50062015c106842b07aa018c03b8ca7001a03540228029051e0a44139827904f605940688d930b8e022c10f8065031d022e00680d5008a0d7c032c10104be0c1a018c05700c6007401480310379018e00681d1017a118c148915906ae37d4006828f04f20034148828f046e080202bc14301160834032805700c6003411880dd0b82172414880c908ea09b40ae82848193018c00682910c2a032206ec063001a022c07283d500ae0834068829080c7022c07283d505c6015c106806301a20a441508315043a3c34085802680c7022c02b80dd01ca0b8c2e4806281cb022c02b80e481df050c16340e5841a082411040dd8b7610643d6824280c701946fa405780ae03741484057801a018c02b87b080c70394032808b062a018c1dd8cd881cb022c2dd85db083208342c880e481bb0374045820d04c2039677f831481bb0b8c032808b0832050c05a80af08be034c7848df481a708741f98a6e81a3050c2c1860d2635032600686cc817744c418340b182860c2a032c08b00ca08340a185bb0832165c2c1843f0ab644a41ae406581160f8c0588057083600bc94d80651e1a159c04781f08163022c106804307aa0f5c7f78725060d023e12d82590485022e0478cdb01150256147839f1fa1023e2f0808f07c6022c03280808117022c2f081da811f1c8c3ff8df481173eac2d1872305c637d203cc42d0399010630e8c690282045c68f401d8316003e006801d00f200a400780d5008a1b340208b5301160c8c7f481ac81171f9c17b8fad0f660186361863a808300340308c47001a0074007806112be08342ea8041093e30f2020c0411ba50186014832f1b61003e045800f003a01e416f80410052065c3d9901b06460184043c00d0d9a3ebc362915880c319448088fa7001a06e405d808d0d9a1a640c685c50a2a073c215400f801a007403c82df008200a40cb87b300c2406c19181b9001e019c03283e3070a214c1b780d90a2604bc16080ef1642021c34b891f1906022c8ac809701ee1bfc3b483b1075e0d9c098408b801a0a42043cfbd1ede18dc17e40618052065c3d9901b1b62376c10f8d92808310a46e8403b8952028c7469238803b00741f180650ffd0076006801d039e078c25c80d5008a17840d681bd06e6116407f8514803b05cc2f0801c80731854366400f84360ef4147800d801e003410a8029007249f41a980d11bc500e610a800d0052003c3d9832325663e7a00ec7ff04d1004e0a181f8801b0eec006801d001e066c81780bd033a40243d9400d801e005400e801303a202f410683bb0772073c0f18d91033a066c01d80fb025e003c80b83e105a20a4c2b4829f137a110c164800d02e900ce047827503f9004e0078f09002a0eec0ce819b01f6) (ReplayFast.packedGroup 6 0x9c06a80d70152004c48f404991f60e9c0578cd6807f262c01a819f05de009c0a980731319005648a8035074e02bc4bf8003131600fc47d852500923bb430a838700ae009c06a897b029e250400a83cd0266039c070809711460c3c18d832703322554157894a809325fc01f88fb122a00d44c6897b104e01244c5403f807e01e44c6403f807e078203cc2bf004e00d41d380af0f1d000e00083150005005674d87631b55000e01a800312fe25ec48a80c71302078400a80c305320bc44aa81a51b9100564c08299097e24541d380af025625548b7871b0e3a1c3c3d284e109c61a1c099813d004e00542ba8c1a8007016c0688637066a26044bd89410532399498183fb11ba1ffc001807881a3016c1d181c312f6071c4c0405b80020c5201ac03512bd011e0b491da806b016c0068027008e00d202dc0e913020034013897f01a223ec17a8b25020e016c49840e9842a263201ac215131a06dc4c5832512fe19ac2918f57006a23ec2fd8b251261039e106804b864a012a072c177043103860a182ce81bb00341bc40d3842a039a068c3750269033e0068f12806300c435140c984ca238a014c0291f9d031e2a1812c803b007492440c1842a32ba05dc0290f6102c60068c36804b009400680c0810b0e8c04240af922a0e444af40ad82660892055d161100d025604e8057922a23ec02b897e80772c9461b403980760a9c01c80e90cfe003404186711ad100ee153803901d231a464d8a61168201b401d40398302298c33a8115054e19fc0068976800300e410e8ca500720004026821b15ce04f46468095019a0004006821d043606ea01cc039012b0004048c04d077636c4023c333123d00e610e800100720b6c6424001808e000410d8ae6808f000410d8915043600045698039893e0242000c0010436087401c801503ea14e449b81bf1d361d8c023863701c634fc6d580ac808f086c49b863701c60252000c21d007200540228001131632346238a71019a0d9c0764001843a00e400a80010722257c61e8a49019a127c0238b7b0f921494620404780020e441ca8c171d962f8c10e8039002a292402286311881000610e8039008a011c000895f187a19545bd80ab023a2d7a055c21d007200544af8c3d22fa2ffc38d400181560004023821d008a25fc0578ecb10522552057c97f0c62252a055c00112f6011c10d821d0072011428885091262064492f87131a1a05143b28971131a255438780ab041a01948f28755012e252c23883831fe2064a055c0b30123073c6e84001808e0d9c10d821d008a14e46d58da51d461d8c3b280cd0b0e3a6c38785af00022e248a28064800330841cf8241046e000459d8c8f001e0e1c7974047843a00e400a804511f6292452e80cd22fa0a94076871d14460d8c3d28a391d96041453140398122009c10e8045027a00e410d804702de1a7405583311ae902ae60b83ad117d025610b8d3e808f011c0138331008e009c1998b20808f009c0488039043a0114023895f1316247c345885112c602ac08388ab1319011e10e80450122009c09e809500da011c0c380cd0e0e082c61e4095812214e459d88151641024601c821d008a086c55d8027122a0cc40488ae707621da43b3873707fa02545418ed10baa01b40fb8226812b086c57383b10ece1b9c34386b30baa2a0a048c027043608740b7869d156a04fc884402f805e0d0a047c01701860c0c8fb8bac811708546108c1d182e005c06180cf06062eb2011c02305a9022608f8452810f4b1c6d8407f970603aa03cc09103da0f240ee407796f62e4c1df8a22802708340094073848201dc03c807314e200dc0db80bf02fe3472039c2a5074e090403f807315cd01fe1d3824100e6127c152833107621c843b4407980ee23ec4c5833107621d8c3b48e9b0fbe01e42f7807f0c92190c246848108fe09dc8b6891480ff262c2ea891e80f3262c1c483190cbe258c48f407780ee25ea01bc33107621da43b3877f07fa1b9c03783c5064a00dc0c44077874e090452e806b00e70ce41464037806e1ad2035c38906620ec43b383fd00d6025c0d58107248e2cea035c38900e6323403585ef10c6197c4b18b3a80d70d24569833107621d9c1fe87651db21cf43b1875311720d9484f824d179208ac1a8874f17ee23fc610813b0ff60b9c1728ed1030e0614063868d03f601ac084827080e72b4c19883b10ed21bfc3b287851db21cf4646836505be318403980f30bfa148454c84551aba08ac1a885030e9e1efc5fb88ff184101ce63080a512f5019656d897f054a31fa02fc543027a044c29281b3068e00f499286a700bd017634e82fa80af0e4466b405182ee0202027c045009b00340134047a2ca444201ec7a1049d00ae14183bd00ba02240704023822a04644c74013802600ac007856b05720f5c01181d10af215cc0a1828f052208dc36683871dda18cc33b808708be02bc0698f091f863364174833e8057003c2b582b907ae15e42b98ff1007a0a3c392825106da3abc01540138026003c011828f052209e4139802b008e0dfc8c6402b811e095c8c6803c8027003c011856b052237d47f780bb011d003e007802b009d003e0a1804f041a08c40078051009e004c02b820d00f20f5c02680271776019403c85950bb615c47ce8fad0776378c6ef821506120b8415b817d0222))) (q (q (ReplayFast.packedGroup 6 0xbb468e403b8002011400d820d0d9a00440cf8177007e0e8401d82970106030c6b28113002d00fe34e8c29011500ee1d080df1d9608e40504039817e016a017c5cd0d9a00440bb802f06620ec441d87690ece31fc3ef86e7006a192435a8daf0bde197c1b48344805f004461e8035199a0124590402180122b6c41d8aba802f0044635801718810006000806f0022026c01c809f02ee0204000c6cd007600046ec8064800300ec366818d033e05dc0008021083e036400e8685005e00a2000c03f007600e4366801102ee05e40008ddf00c200240cf8dc50f66020c16282bb1a3a01b40298223110209ec6fa8a78807f00ec01c819f02ee00fc0bc8dc50012067c0828d1c807f0a0c01dc6cd060200ec01f803900b73474029c06d01222e1201fc03f0076014c366819f02ee016c73f8083070e0c64166915880b7034c1a240538d9a05dc30886c300a60d141a182eb0d86096c7e0825503ae0d0a029c7b306a63eb46f1403f8852014c01d86cd02ee00fc014829100f60d0c1c1829b01a61b0c310403f8d9a06340bb8053253600ec01c87b306461b1436184eb052203dc133403b80721b340c6819f1ffe0de401d8429224202ec046832309d600fa01dc0390076013e004819f02ee371440f8ada807700e40cf817702ce37141a18e7e807306dc00dc06f00a2333a008cc4710763272006c0910021002600d8009001a311a00dc09d00350026006801b001203048478c9c801b00e4004801b013a003410a804f186e06dc02f403980b600d400d817700f206d401c803b009f016c00d817700f206d403780711a7100ee10681b71a6e079c09388b2807300240068f0b0037016c00d80e71d361d8c6d580088037006c0268c468037012c006802701620834026800900b600d403c8c410a4a02645bd801b01ba013a00dc00900b601e40da863110522f8c6a78c17023a038a006c00900b601b406b80a30dfa0d1c01c40098076006c0048027001a292201dc00900b603c41978a1480370024538805b00f206d400d80e31a71006e004805b013a292410a8a73006a01e41448a230bf6285400d870320dd002602d803b01660b7c03981b7001203f2039c05b007600d4012802700b601e42a280d1188d01c603e8cce8077009402d80790a8a009c0688075188e00ec5bd807300e230da039c05b00f2040403986fd01461cf41a7834701c101c602d80791a720294012802700b601e42a281b51496025c7ad80ed027a03f40db806f199d00ee03a803b00ea311c012802700b601e46718bb500e203bc38f86ff00362c82052c0750d99027602d80790a8a0342035c3251bb5019619085da80b701ac03a8c3d00b61adc3ae405b991e019402d809d015e01ac0528b8902ee01c40648c3d18420ec409d92550ecd03461988b6e814b06d407189371a7101960528065191d02be02d8a5d004a009a032cc3d00d606d4032406b80b62972032c02500ca01ac01340a580b6323c04ec00714b9017e620805f0089016e02d80d1013a02941c88331015d029605282151879029602d8c8f191a029463040d181d6016c1c880d118c102be0578c6081d7003461e405b80b617846ed832506fa2ce2004c04d027a03ac3fa800881ff0dc407f40398e1e0252001c0390005042681d8002811f023c001408b8116000a01bc037000501ae0358002820b0cb4001400180020c7a020c041000500ae000802a814f029c001407580ea000a003c0070005040e000824a80df01bc0014101a2e6000a07fc1df000503de000823a81e700040e440f18292000a077c489000503b622b800281d732cc001401b8036000a074ced10005039e8f0800281c32a640014017802e000a06bcd15000503466d28002819b491c00140c79342000a057cfed000502ae8f3800281533f6400140a58c02000a051d1f900050286000918881331f24001409588d2000a048c0a1000501e6066800280e70294001406d8146000a02bc4a9000501260368002807f000428a4035893e000a010c00103f1004e0008012802b0b241bb803322cd002e1f38f3303b50026001800903060bd2001c09112be000c4b8898b002a0274010800b015635e2010c6b70041002e005897c804325fc005c00b002b0e9c00a8021008a185c1474021802a0a1c26d88c30d3a00d400a828712f6012448f4015874e06e447d800312e2262c05787131262015c01f80731296008400a891e80e70e9c0dc88fb122a36ac5f6876480af000c4b888fb0a52262c26b898c807f00fc1b383a7015e0ebc1038762809300044c583bd0c2e04cc4c0854112aa06c44bf403f874e06e447d40159316475c3b386e70ed21f7c2ea832f070e1acc11a80150632197c4b14015931617bc04c848d0c91002e48f800b1316258c32f83a7052247244c6400b8016000c04a400b8016000c04e801512620cc401f88fb19ae0d344ea81eb009100fe001809d11f6121c4aa400b802a002c4984035866a18dc73e400b80160cd46004015802a26340018971131617f404e833114960ce404b84a3128100564c5800312e21c4c47d401391ba40bc0e24003806a0e9c366801312fe000c00a8027006a00fc19c883b11f50126765894a807f00d419883a713aa313403488fa802b050c4c5861704620cd431b820d0bc20842009c97f000600d41d380af002a24c401f88fb0092) (ReplayFast.packedGroup 5 0x41dd8684801b05dc08f8001005a01d40944007800205dc008800d023e003c1e9802d02523f4c0038def24c5003e008800d0002003c78085a10546498a006c00d0001004600181770022022400080030022001400c800c802300440288055000605dc914401180a20004023800f0cfe00640b08001066e0ddc0bb8075253600747f2400f842a0002006c2150cfd00163c9800905fd000e0008005042a007c001817700020b2478b87af000a0cac1538215003e00c414482d3001e00a4072400580020b5c164821502ee001404087af036e00c47e48f17002a0a24169800f1619001600082c9003e3d740bb82d707a61ebc0028067001a000410a801f016e207c05b8ebb008203fc05c400d8002085430e8ddc800b001400082c9051207f2000c6cd000203e40048abb001200340008ae700122b1c004833107621da43ef80170bde004441f40178012015c8378a828023197c4b18a8280030004524833107621d9c1fe801702ee021c0008011044a04cc0748a14802f002422d400d800200340108017149205dc015804521fe0d02015c00109b600ac056801080570cc43a6831303090086004800d08b5005e006802100de00040bb8081002e0d0c0868cc8804300340db8011002f0e8414d8fd0802300042338792801b002400883310712003419483b10ece0ff40658107019a2a0a006c0090022003456d8017036e002401b8ae6802f0034022800906620ec43b18ab515a61e8c09f889a802300e4006c33900d100060048011002e20ec1988001008a003403383b10ece0ff456d8317027e04cc6118ecf018602a401a8c7e802f00340cf81770042005c9358d1c802f1b340008045002e00847768c410cbe23943f540218122025c5bd8017000201143668eed1882197c024803c802f00340338011002e20ec0538c6a802f30dc036802f1a39003600b802b066220ec1d887650e1e0254635801100560cc41d887650e7a1d8c3d1883b0002011401086cd033e013c03b8091001a031c5fe84fb09fa139461180df045627242f7803f06d1013e41d8eed007f197c4b18b42805f067c0bb8c411b8a207a015c0171882044c79d871107fa0334590401786ce0084017801b00020114366818d002e083401f86150092025c05a804f028e00ac07a82f316b9013e0008045079e0b7462040498d9a3bb432f8615003608341b38001008a0c3462084370a4a044c0af8c3c807f0dc41b38b7a802f0d9c61b8367000201145af852906ce0084000804507420a5c061801702121c342f28c3c80771d9438780aa8073002455d402f8036067c017820d007e00ec01c403f8012067c56d804f1076)) (q (ReplayFast.packedGroup 4 0x764233868f011e31c2005c005050e0022003c025000900060048007041a000400282870016003487a81550c2e0c442f0807f012500360018009000e0014143820d008a004c0e3836080170004003820d001500060008009001a009c14380d500b90036003820d1ea201aa004c007001e08340018009000a009455d8a01158e00ec006400f8012012c573400d8012475c5414007800603ca002c001004d000e0268001800a000c0318000800b006c0068001002a0ddc003800302ee0014008899319260e64154800e8023004400040058002001c00a8005019e00341bb8177252e3dc46f7922f1fc50056000817700ea020a008c011077605f2008c003000233041dd82b4800f00040bb801f0106000416b82c9003e05dc0038b831e6d001e00082d702ee0b2400383770109001e0008377000e0b5c164839d003e000c0bb90ff1326003c90e83bb006616741ac400f836e10c402184ef09d2078c08182bb05820312003c00105ae03ec1648059003e0854001817700de003c4c980110bc202f42778d0b1a0a1aa40034011800205dc0b880db0329003e000801f02ee020a006c0750001001e037832506fa284c5a882d9167d000e0048001001a0bd40018adb000e08540bb800f0296008c6b7400f800200340038ef5000605dc08f918b001a) (ReplayFast.packedGroup 0 0xc1478001000a185c00440018006001c000800b00121a74022805d1bc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25934 : (runProg 6 (evenMask 217) (s25934,get4 s25934 0) p25934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s25934 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R (R Z5072 u63 63) u127 127),Z979,Z979⟩,⟨Z1819,(R Z5639 u120 120),Z1819,Z1819⟩,⟨Z2755,Z7517,Z2755,Z2755⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4422,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1183 88),(R (R Z5204 u84 84) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1987,(R Z5823 u103 103),Z1987,Z1987⟩,⟨(R (R Z2996 u106 106) u124 124),Z7834,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4771 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5342 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6850,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3397⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4893 u63 63) u72 72) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5474 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),Z7351,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4035 u72 72) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R Z5098 u120 120),Z1005,Z1005⟩,⟨Z1854,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1854,Z1854⟩,⟨(R Z2786 u120 120),(R (R Z7590 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z261,(R Z4596 u106 106),Z261,Z261⟩,⟨(R u93 Z1292 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,(R Z5853 u120 120),Z2041,Z2041⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z496,(R Z4799 u72 72),Z496,Z496⟩,⟨(R u60 Z1423 60),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4939 u84 84),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4155,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z5137 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2852,Z7708,Z2852,Z2852⟩⟩,⟨⟨(R Z299 u72 72),(R Z4656 u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1343,(R Z5278 u106 106),Z1343,Z1343⟩,⟨(R u45 Z2089 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z3183 u61 61)⟩,⟨⟨Z525,(R (R (R Z4825 u63 63) u72 72) u127 127),Z525,Z525⟩,⟨(R Z1462 u124 124),(R (R Z5401 u84 84) u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2393 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3531⟩,⟨⟨(R Z750 u13 13),Z4986,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4249 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1137 88),(R Z5176 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1960,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1960,Z1960⟩,⟨(R u60 Z2947 60),(R (R Z7769 u44 44) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4736 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,(R Z5303 u120 120),Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z6807,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3327⟩,⟨⟨Z554,(R Z4859 u72 72),Z554,Z554⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5430 u63 63) u127 127),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7181 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3613⟩,⟨⟨Z901,(R (R Z5032 u103 103) u120 120),Z901,Z901⟩,⟨(R Z1763 u106 106),Z5603,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R Z5077 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,(R (R Z5646 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2768,(R (R Z7546 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4511 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1229 88),Z5213,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2001,(R Z5830 u103 103),Z2001,Z2001⟩,(R u60 Z3002 60)⟩,⟨⟨Z463,(R Z4775 u72 72),Z463,Z463⟩,⟨Z1410,(R (R Z5348 u84 84) u120 120),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3433⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4899 u72 72) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1536 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2529 49),Z7371,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1015 u24 24),(R Z5108 u106 106),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1863,(R Z5698 u120 120),Z1863,Z1863⟩,⟨Z2793,Z7618,Z2793,Z2793⟩⟩,⟨⟨Z270,(R (R Z4618 u63 63) u127 127),Z270,Z270⟩,⟨Z1309,Z5242,Z1309,Z1309⟩,⟨Z2046,(R Z5864 u120 120),Z2046,Z2046⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z507 u106 106),(R (R Z4806 u72 72) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1428 60),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),Z7057,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3491⟩,⟨⟨Z715,(R Z4947 u84 84),Z715,Z715⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5525 u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2578 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4160 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),(R (R Z5147 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1936,(R (R Z5752 u63 63) u127 127),Z1936,Z1936⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7716 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z306,(R (R (R Z4672 u63 63) u106 106) u127 127),Z306,Z306⟩,⟨Z1349,(R (R Z5285 u103 103) u106 106),Z1349,Z1349⟩,⟨(R Z2133 u106 106),(R (R Z6782 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u128 Z3306 128)⟩,⟨⟨Z536,(R Z4836 u72 72),Z536,Z536⟩,⟨(R u29 Z1469 29),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z7125,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3559⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4997,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3774⟩⟩,⟨⟨⟨Z146,(R Z4260 u84 84),Z146,Z146⟩,⟨Z1148,(R Z5183 u120 120),Z1148,Z1148⟩,⟨Z1967,(R Z5800 u106 106),Z1967,Z1967⟩,⟨(R u60 Z2957 60),Z7788,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z357,(R Z4746 u72 72),Z357,Z357⟩,⟨Z1388,(R (R Z5312 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2230,Z6813,Z2230,Z2230⟩,Z3335⟩,⟨⟨Z558,(R (R Z4869 u72 72) u106 106),Z558,Z558⟩,⟨(R u29 Z1504 29),(R Z5439 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩,⟨⟨Z926,(R Z5043 u120 120),Z926,Z926⟩,⟨Z1783,Z5620,Z1783,Z1783⟩,⟨(R u113 Z2713 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3996 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,(R Z5083 u84 84),Z991,Z991⟩,⟨Z1834,(R Z5655 u103 103),Z1834,Z1834⟩,⟨Z2778,Z7579,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4550 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z5217,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z2033,(R (R Z5839 u106 106) u120 120),Z2033,Z2033⟩,Z3019⟩,⟨⟨Z471,(R (R Z4780 u72 72) u120 120),Z471,Z471⟩,⟨Z1414,(R Z5354 u84 84),Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6906,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454⟩,⟨⟨Z605,Z4907,Z605,Z605⟩,⟨(R u29 Z1556 29),(R Z5492 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1051 29),Z5117,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1868 u108 108),(R (R Z5716 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2813 u63 63),Z7688,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z290,(R (R Z4624 u103 103) u106 106),Z290,Z290⟩,⟨Z1327,(R Z5250 u103 103),Z1327,Z1327⟩,⟨Z2050,Z6714,Z2050,Z2050⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z511 u106 106),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1432 60),(R Z5388 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2359 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3500⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4961,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5535 u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4184,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1122 88),Z5160,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1946,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2921 113),Z7728,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z315,(R (R Z4708 u63 63) u127 127),Z315,Z315⟩,⟨Z1355,(R Z5290 u103 103),Z1355,Z1355⟩,⟨(R Z2158 u44 44),(R (R Z6787 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z543,(R (R Z4842 u72 72) u106 106),Z543,Z543⟩,⟨(R u29 Z1477 29),(R (R Z5413 u84 84) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7148,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3570⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5017 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R (R Z5576 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u60 Z2639 60),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3818⟩⟩,⟨⟨⟨Z160,(R (R (R Z4310 u63 63) u84 84) u127 127),Z160,Z160⟩,⟨(R Z1173 u24 24),(R (R (R Z5189 u63 63) u120 120) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1972,(R (R Z5806 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u60 Z2962 60),Z7803,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4753 u72 72),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R Z5318 u84 84),Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z6833,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3351⟩,⟨⟨Z562,(R (R (R Z4875 u63 63) u72 72) u127 127),Z562,Z562⟩,⟨(R u29 Z1508 29),(R Z5446 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z7280,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5053 u63 63) u120 120) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1799,(R Z5626 u103 103),Z1799,Z1799⟩,⟨Z2736,(R (R Z7486 u16 16) u80 80),Z2736,Z2736⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u72 72) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,Z5093,Z998,Z998⟩,⟨Z1847,(R (R Z5671 u63 63) u127 127),Z1847,Z1847⟩,⟨(R Z2782 u120 120),Z7584,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z249,(R (R Z4588 u63 63) u127 127),Z249,Z249⟩,⟨Z1278,Z5229,Z1278,Z1278⟩,⟨Z2037,(R (R (R Z5846 u63 63) u106 106) u127 127),Z2037,Z2037⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z478,(R (R (R Z4791 u72 72) u84 84) u103 103),Z478,Z478⟩,⟨Z1419,(R (R Z5359 u84 84) u120 120),Z1419,Z1419⟩,⟨(R u45 Z2330 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨(R Z615 u108 108),Z4931,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1580 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R (R Z5725 u103 103) u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7700,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4645 u63 63) u103 103) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1333,Z5266,Z1333,Z1333⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6741 u44 44) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z517,(R (R Z4819 u72 72) u106 106),Z517,Z517⟩,⟨Z1442,(R (R (R Z5393 u84 84) u103 103) u120 120),Z1442,Z1442⟩,⟨Z2382,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z2382,Z2382⟩,Z3524⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4978 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u128 (R u88 Z1647 88) 128),(R Z5552 u106 106),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,⟨(R u113 Z2603 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4200,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),(R (R Z5165 u103 103) u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1951,(R (R Z5782 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u113 Z2934 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z340,(R (R (R Z4720 u63 63) u120 120) u127 127),Z340,Z340⟩,⟨Z1359,(R Z5296 u106 106),Z1359,Z1359⟩,⟨(R Z2162 u44 44),Z6793,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3320⟩,⟨⟨Z547,(R (R Z4852 u72 72) u106 106),Z547,Z547⟩,⟨(R u93 Z1486 93),(R Z5423 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7156 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5025 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u106 106),(R (R Z5586 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7465 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3825⟩⟩,⟨⟨⟨Z182,(R (R Z4417 u63 63) u127 127),Z182,Z182⟩,⟨(R u88 Z1179 88),(R Z5199 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1976,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1976,Z1976⟩,⟨Z2990,(R (R Z7821 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R Z4766 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R Z5325 u84 84),Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3385⟩,⟨⟨Z567,(R (R Z4881 u72 72) u103 103),Z567,Z567⟩,⟨(R u93 Z1528 93),(R Z5456 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨Z941,Z5062,Z941,Z941⟩,⟨(R Z1814 u103 103),(R Z5633 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2748,Z7496,Z2748,Z2748⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5073 u84 84),Z980,Z980⟩,⟨Z1821,(R (R Z5642 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2758,Z7518,Z2758,Z2758⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4452,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1184 88),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1996,(R (R Z5824 u103 103) u120 120),Z1996,Z1996⟩,(R Z2997 u106 106)⟩,⟨⟨(R u65 Z447 65),(R Z4772 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5344 u84 84) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3399⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4894 u72 72) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1533 93),Z5476,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4036 u72 72) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z5101 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1856,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1856,Z1856⟩,⟨Z2787,Z7606,Z2787,Z2787⟩⟩,⟨⟨Z262,(R Z4607 u120 120),Z262,Z262⟩,⟨(R u93 Z1293 93),Z5237,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,(R (R Z5856 u63 63) u127 127),Z2042,Z2042⟩,(R Z3051 u127 127)⟩,⟨⟨Z497,(R Z4801 u72 72),Z497,Z497⟩,⟨Z1424,(R Z5377 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2335 45),Z7011,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4940 u84 84),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1102,Z5139,Z1102,Z1102⟩,⟨(R Z1920 u103 103),(R (R Z5742 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7712 u44 44) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z300,(R (R Z4660 u106 106) u120 120),Z300,Z300⟩,⟨Z1345,Z5279,Z1345,Z1345⟩,⟨(R u45 Z2090 45),Z6774,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z530,(R Z4828 u72 72),Z530,Z530⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R (R Z5402 u63 63) u84 84) u106 106) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2395 45),Z7120,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3536⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4990 u63 63) u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4250 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1140,Z1140⟩,⟨Z1962,(R Z5796 u106 106),Z1962,Z1962⟩,⟨(R u60 Z2950 60),(R (R Z7776 u44 44) u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4737 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1380,(R (R Z5306 u63 63) u127 127),Z1380,Z1380⟩,⟨(R Z2211 u44 44),Z6810,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3328⟩,⟨⟨Z555,(R (R Z4860 u72 72) u103 103),Z555,Z555⟩,⟨(R u29 Z1501 29),Z5434,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3614⟩,⟨⟨Z906,(R (R (R Z5035 u63 63) u103 103) u127 127),Z906,Z906⟩,⟨Z1765,(R (R Z5607 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3946 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R Z5078 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,(R Z5648 u120 120),Z1828,Z1828⟩,⟨Z2769,Z7552,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4512 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R Z5214 u103 103),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z2002,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2002,Z2002⟩,(R u60 Z3003 60)⟩,⟨⟨Z465,(R (R Z4776 u72 72) u103 103),Z465,Z465⟩,⟨Z1411,(R Z5350 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z6867 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3434⟩,⟨⟨Z593,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z593,Z593⟩,⟨Z1553,(R Z5488 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2530 49),(R (R Z7377 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5109,Z1042,Z1042⟩,⟨(R Z1865 u108 108),(R (R Z5701 u63 63) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2794,Z7619,Z2794,Z2794⟩⟩,⟨⟨Z281,(R (R Z4619 u63 63) u127 127),Z281,Z281⟩,⟨Z1317,(R Z5243 u120 120),Z1317,Z1317⟩,⟨Z2047,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2047,Z2047⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z508 u106 106),(R Z4808 u72 72),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1429 60),(R (R Z5382 u84 84) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2339 45),(R (R Z7061 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3495⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4948 u84 84) u120 120),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5527,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4164 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),(R Z5153 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,(R (R Z5760 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u49 Z2908 49),Z7718,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z308,(R (R Z4689 u63 63) u127 127),Z308,Z308⟩,⟨Z1352,(R Z5286 u103 103),Z1352,Z1352⟩,⟨Z2145,(R (R Z6784 u16 16) u80 80),Z2145,Z2145⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z539,(R (R (R Z4837 u63 63) u72 72) u127 127),Z539,Z539⟩,⟨(R u29 Z1470 29),(R (R Z5408 u84 84) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),(R (R Z7130 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5001 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5568 u106 106) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,(R (R Z7455 u16 16) u80 80),Z2626,Z2626⟩,Z3811⟩⟩,⟨⟨⟨Z152,(R Z4296 u84 84),Z152,Z152⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨Z1968,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1968,Z1968⟩,⟨(R u60 Z2958 60),(R (R Z7797 u44 44) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z360,(R (R Z4747 u72 72) u120 120),Z360,Z360⟩,⟨Z1389,(R Z5315 u84 84),Z1389,Z1389⟩,⟨Z2231,Z6830,Z2231,Z2231⟩,Z3337⟩,⟨⟨Z559,(R Z4871 u72 72),Z559,Z559⟩,⟨(R u29 Z1505 29),Z5441,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z7245,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩,⟨⟨Z927,(R (R Z5046 u63 63) u127 127),Z927,Z927⟩,⟨Z1787,(R Z5621 u120 120),Z1787,Z1787⟩,⟨(R u113 Z2726 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4001 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,(R (R Z5084 u84 84) u120 120),Z992,Z992⟩,⟨Z1837,(R Z5656 u106 106),Z1837,Z1837⟩,⟨Z2779,Z7580,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4551 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨Z2034,(R (R (R Z5842 u63 63) u106 106) u127 127),Z2034,Z2034⟩,(R Z3025 u63 63)⟩,⟨⟨Z472,(R Z4782 u72 72),Z472,Z472⟩,⟨Z1416,(R (R Z5355 u84 84) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z6911,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩,⟨⟨(R Z612 u80 80),(R Z4913 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4117 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1057 29),Z5122,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1869 u108 108),(R Z5718 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7697,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z291,(R Z4628 u103 103),Z291,Z291⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨Z2051,(R (R Z6716 u16 16) u80 80),Z2051,Z2051⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z512,(R Z4814 u72 72),Z512,Z512⟩,⟨(R u60 Z1433 60),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2363 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3505⟩,⟨⟨(R Z722 u77 77),(R (R Z4965 u63 63) u127 127),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5540,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4186 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),(R Z5161 u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1947,(R (R Z5778 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u113 Z2927 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z318,(R Z4716 u120 120),Z318,Z318⟩,⟨Z1356,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1356,Z1356⟩,⟨(R Z2159 u44 44),(R (R Z6788 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3317⟩,⟨⟨Z544,(R Z4847 u72 72),Z544,Z544⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7152 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5020 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5580 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u60 Z2645 60),(R (R Z7462 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3820⟩⟩,⟨⟨⟨Z161,(R (R (R Z4312 u63 63) u84 84) u127 127),Z161,Z161⟩,⟨(R u88 Z1175 88),(R (R Z5192 u63 63) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1973,(R Z5807 u120 120),Z1973,Z1973⟩,⟨Z2963,(R (R Z7818 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4757 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1394,(R Z5321 u84 84),Z1394,Z1394⟩,⟨(R Z2237 u108 108),Z6834,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3352⟩,⟨⟨Z563,(R (R (R Z4876 u72 72) u103 103) u106 106),Z563,Z563⟩,⟨(R u29 Z1509 29),(R Z5447 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨(R Z933 u84 84),(R (R Z5056 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1800,(R Z5627 u103 103),Z1800,Z1800⟩,⟨Z2737,Z7490,Z2737,Z2737⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4023 u72 72) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R Z5095 u106 106),Z999,Z999⟩,⟨Z1848,(R Z5676 u120 120),Z1848,Z1848⟩,⟨(R Z2783 u120 120),Z7585,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z250,(R Z4591 u103 103),Z250,Z250⟩,⟨(R u93 Z1281 93),Z5230,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2038,(R (R Z5848 u106 106) u120 120),Z2038,Z2038⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z486,(R (R Z4794 u72 72) u84 84),Z486,Z486⟩,⟨(R u60 Z1420 60),(R Z5361 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4932,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),(R Z5499 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z5127,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1885 45),(R Z5730 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2841,Z7701,Z2841,Z2841⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1336,(R (R Z5267 u63 63) u127 127),Z1336,Z1336⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6757 u44 44) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z518,(R Z4821 u72 72),Z518,Z518⟩,⟨Z1445,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2383 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3525⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4979,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u128 (R u88 Z1650 88) 128),(R Z5555 u120 120),(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨(R u113 Z2604 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4224 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),(R Z5166 u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1954,(R (R (R Z5785 u63 63) u120 120) u127 127),Z1954,Z1954⟩,⟨(R u113 Z2939 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,(R (R Z4731 u63 63) u127 127),Z343,Z343⟩,⟨Z1360,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1360,Z1360⟩,⟨Z2189,Z6795,Z2189,Z2189⟩,Z3321⟩,⟨⟨Z548,(R (R Z4855 u72 72) u120 120),Z548,Z548⟩,⟨(R u93 Z1489 93),(R Z5424 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7159,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3589⟩,⟨⟨Z883,(R (R Z5028 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1760 u106 106),Z5587,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4418 u63 63) u127 127),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1180 88),(R (R Z5200 u84 84) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1983,(R (R Z5816 u63 63) u127 127),Z1983,Z1983⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7824 u44 44) u108 108),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z6842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3392⟩,⟨⟨Z568,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z568,Z568⟩,⟨(R u93 Z1529 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩,⟨⟨Z959,Z5064,Z959,Z959⟩,⟨Z1815,(R Z5636 u106 106),Z1815,Z1815⟩,⟨Z2749,Z7498,Z2749,Z2749⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,(R Z5075 u84 84),Z981,Z981⟩,⟨Z1822,(R Z5643 u120 120),Z1822,Z1822⟩,⟨Z2759,Z7519,Z2759,Z2759⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4466 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5211,Z1186,Z1186⟩,⟨Z1999,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1999,Z1999⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R Z455 u77 77),(R Z4773 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1408,(R (R Z5345 u84 84) u106 106),Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3427⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4896 u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1534 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4044 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1010 u24 24),Z5103,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1857,Z5693,Z1857,Z1857⟩,⟨Z2790,(R (R Z7612 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z263,(R Z4608 u120 120),Z263,Z263⟩,⟨Z1304,(R Z5239 u103 103),Z1304,Z1304⟩,⟨Z2044,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2044,Z2044⟩,(R u60 Z3054 60)⟩,⟨⟨Z499,(R Z4802 u72 72),Z499,Z499⟩,⟨Z1425,(R (R Z5378 u84 84) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2336 45),Z7023,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4941 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z5520 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2574,(R (R Z7419 u16 16) u80 80),Z2574,Z2574⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4158 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z5141 u106 106),Z1114,Z1114⟩,⟨Z1924,(R (R Z5746 u63 63) u127 127),Z1924,Z1924⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7713 u44 44) u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z302,(R (R (R Z4670 u63 63) u106 106) u127 127),Z302,Z302⟩,⟨Z1347,Z5283,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 Z3197 128)⟩,⟨⟨Z531,(R (R Z4830 u72 72) u103 103),Z531,Z531⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5403 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),(R (R Z7121 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3542⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4991,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5562 u103 103) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩⟩,⟨⟨⟨Z139,(R (R Z4251 u63 63) u127 127),Z139,Z139⟩,⟨Z1141,(R Z5179 u120 120),Z1141,Z1141⟩,⟨Z1963,(R Z5797 u106 106),Z1963,Z1963⟩,⟨Z2952,(R (R Z7778 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4741 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1381,(R Z5308 u120 120),Z1381,Z1381⟩,⟨(R Z2212 u44 44),(R (R Z6811 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3331⟩,⟨⟨Z556,(R (R Z4864 u72 72) u120 120),Z556,Z556⟩,⟨(R u29 Z1502 29),(R Z5436 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩,⟨⟨Z907,(R (R (R Z5041 u63 63) u106 106) u127 127),Z907,Z907⟩,⟨Z1770,(R Z5613 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2682 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R Z5079 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1830,Z1830⟩,⟨Z2770,Z7553,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R Z4522 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z5215 u106 106),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2030,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2030,Z2030⟩,(R u60 Z3008 60)⟩,⟨⟨Z466,(R (R Z4777 u72 72) u106 106),Z466,Z466⟩,⟨Z1412,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6869,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩,⟨⟨Z594,(R (R (R Z4903 u63 63) u72 72) u127 127),Z594,Z594⟩,⟨(R u29 Z1554 29),(R Z5489 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z5111 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),(R (R (R Z5704 u63 63) u120 120) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2797,Z7620,Z2797,Z2797⟩⟩,⟨⟨Z282,(R (R Z4620 u63 63) u127 127),Z282,Z282⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨Z2048,(R (R Z5868 u63 63) u127 127),Z2048,Z2048⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R Z509 u106 106),(R (R Z4809 u72 72) u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1430,(R Z5384 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2357 109),Z7062,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3496⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R Z4951 u63 63) u84 84) u127 127),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5531 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4174 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),(R (R Z5156 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R Z5764 u103 103) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2913 49),Z7719,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z309,(R (R Z4692 u63 63) u127 127),Z309,Z309⟩,⟨Z1353,(R Z5287 u103 103),Z1353,Z1353⟩,⟨Z2156,(R (R Z6785 u16 16) u80 80),Z2156,Z2156⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z541,(R Z4838 u72 72),Z541,Z541⟩,⟨(R u29 Z1473 29),(R Z5410 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7138 u44 44) u108 108),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5004 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R (R Z7458 u16 16) u80 80),Z2628,Z2628⟩,Z3813⟩⟩,⟨⟨⟨Z158,(R (R Z4300 u84 84) u120 120),Z158,Z158⟩,⟨(R Z1171 u24 24),(R (R Z5186 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨(R u60 Z2959 60),(R (R Z7800 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4750 u63 63) u72 72) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1390,(R Z5316 u84 84),Z1390,Z1390⟩,⟨Z2232,Z6831,Z2232,Z2232⟩,Z3339⟩,⟨⟨Z560,(R (R Z4872 u72 72) u120 120),Z560,Z560⟩,⟨(R u29 Z1506 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩,⟨⟨(R Z930 u84 84),(R Z5047 u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1788,Z5623,Z1788,Z1788⟩,⟨(R Z2731 u125 125),(R (R Z7481 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4015 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,(R (R (R Z5087 u63 63) u84 84) u127 127),Z993,Z993⟩,⟨(R Z1844 u44 44),Z5661,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2780,Z7582,Z2780,Z2780⟩⟩,⟨⟨(R Z244 u77 77),Z4582,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1255 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,(R (R Z5843 u106 106) u120 120),Z2035,Z2035⟩,Z3041⟩,⟨⟨Z475,(R (R (R Z4783 u63 63) u72 72) u127 127),Z475,Z475⟩,⟨(R u60 Z1417 60),(R Z5357 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6932 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3456⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4916,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4118 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,(R Z5123 u120 120),Z1065,Z1065⟩,⟨(R Z1870 u108 108),Z5723,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7698 u44 44) u108 108),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4635 u103 103) u120 120),Z292,Z292⟩,⟨Z1329,(R (R Z5257 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2052,Z6732,Z2052,Z2052⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z513,(R Z4815 u72 72),Z513,Z513⟩,⟨Z1434,(R (R Z5391 u84 84) u103 103),Z1434,Z1434⟩,⟨(R u109 Z2364 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3506⟩,⟨⟨Z724,Z4973,Z724,Z724⟩,⟨(R u128 (R u88 Z1641 88) 128),(R (R Z5541 u63 63) u127 127),(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,⟨(R u49 Z2591 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4187 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),Z5163,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1948,(R Z5779 u120 120),Z1948,Z1948⟩,⟨(R u113 Z2928 113),Z7735,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z320,(R (R (R Z4717 u63 63) u120 120) u127 127),Z320,Z320⟩,⟨Z1357,(R Z5293 u106 106),Z1357,Z1357⟩,⟨(R Z2160 u44 44),(R (R Z6790 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3318⟩,⟨⟨Z545,(R (R (R Z4848 u63 63) u72 72) u127 127),Z545,Z545⟩,⟨(R u93 Z1484 93),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7154 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5022 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,(R Z5582 u120 120),Z1750,Z1750⟩,⟨(R u60 Z2646 60),(R (R Z7463 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3821⟩⟩,⟨⟨⟨Z165,Z4364,Z165,Z165⟩,⟨(R u88 Z1177 88),(R Z5194 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2965,(R (R Z7819 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4760 u72 72) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1395,(R Z5322 u84 84),Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z6835,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3363⟩,⟨⟨Z564,(R (R Z4878 u72 72) u103 103),Z564,Z564⟩,⟨(R u29 Z1510 29),(R Z5450 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2513 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩,⟨⟨Z934,Z5058,Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z5630 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2738,(R (R Z7494 u44 44) u108 108),Z2738,Z2738⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u72 72) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,Z5096,Z1003,Z1003⟩,⟨Z1850,(R (R Z5679 u63 63) u127 127),Z1850,Z1850⟩,⟨(R Z2784 u120 120),Z7586,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z251,(R Z4592 u103 103),Z251,Z251⟩,⟨(R u93 Z1286 93),(R Z5231 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2039,(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),Z2039,Z2039⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z488,(R (R (R Z4795 u72 72) u84 84) u120 120),Z488,Z488⟩,⟨Z1421,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1421,Z1421⟩,⟨(R u45 Z2332 45),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4936 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),Z5501,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5130 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1894,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1894,Z1894⟩,⟨Z2843,(R (R Z7705 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,(R Z5270 u106 106),Z1341,Z1341⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6761,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z519,(R (R Z4822 u72 72) u120 120),Z519,Z519⟩,⟨Z1451,(R (R Z5397 u84 84) u106 106),Z1451,Z1451⟩,⟨(R u45 Z2384 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3528⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4980,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1659,(R (R Z5558 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u113 Z2605 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4240 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1956,(R (R Z5788 u63 63) u127 127),Z1956,Z1956⟩,⟨(R Z2942 u125 125),(R (R Z7750 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4732 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,(R Z5299 u120 120),Z1368,Z1368⟩,⟨Z2204,(R (R Z6799 u44 44) u108 108),Z2204,Z2204⟩,Z3323⟩,⟨⟨Z550,(R Z4857 u72 72),Z550,Z550⟩,⟨(R u93 Z1490 93),(R Z5427 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u128 Z2469 128),Z7164,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3591⟩,⟨⟨Z894,(R Z5030 u103 103),Z894,Z894⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4419 u63 63) u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1181 88),(R Z5202 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1984,(R (R Z5821 u103 103) u106 106),Z1984,Z1984⟩,⟨(R Z2994 u124 124),(R (R Z7828 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4768 u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z5332 u84 84) u103 103),Z1403,Z1403⟩,⟨(R u45 Z2298 45),Z6848,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3393⟩,⟨⟨Z573,(R (R Z4887 u72 72) u106 106),Z573,Z573⟩,⟨(R u93 Z1530 93),Z5471,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩,⟨⟨Z960,(R Z5066 u106 106),Z960,Z960⟩,⟨(R Z1817 u103 103),(R (R (R Z5637 u63 63) u106 106) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2750,Z7513,Z2750,Z2750⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),(R Z5076 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,Z5645,Z1824,Z1824⟩,⟨Z2760,Z7522,Z2760,Z2760⟩⟩,⟨⟨(R Z218 u13 13),(R Z4500 u120 120),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1200,Z5212,Z1200,Z1200⟩,⟨Z2000,(R (R Z5828 u103 103) u120 120),Z2000,Z2000⟩,Z2999⟩,⟨⟨Z459,(R Z4774 u72 72),Z459,Z459⟩,⟨Z1409,(R Z5346 u84 84),Z1409,Z1409⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6865 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3432⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z4897 u63 63) u72 72) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1535 93),(R Z5482 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),(R (R Z7370 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4045 u63 63) u72 72) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1014 u24 24),Z5104,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1860,(R (R Z5697 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2791,(R (R Z7616 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z267,(R (R Z4617 u63 63) u127 127),Z267,Z267⟩,⟨Z1307,(R Z5240 u106 106),Z1307,Z1307⟩,⟨Z2045,(R (R Z5862 u63 63) u127 127),Z2045,Z2045⟩,(R u60 Z3056 60)⟩,⟨⟨Z502,(R Z4804 u72 72),Z502,Z502⟩,⟨(R u60 Z1426 60),(R Z5380 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4946 u84 84),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨Z2575,(R (R Z7420 u16 16) u80 80),Z2575,Z2575⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4159 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z5143,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1930,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1930,Z1930⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7715 u44 44) u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z305,(R (R (R Z4671 u63 63) u106 106) u127 127),Z305,Z305⟩,⟨Z1348,(R (R Z5284 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3209 u125 125)⟩,⟨⟨Z532,(R (R Z4831 u72 72) u106 106),Z532,Z532⟩,⟨(R u29 Z1468 29),(R (R Z5404 u84 84) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z7124,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3543⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4994 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R (R Z4252 u63 63) u127 127),Z141,Z141⟩,⟨Z1146,(R (R Z5182 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1966,(R (R Z5798 u106 106) u120 120),Z1966,Z1966⟩,⟨Z2956,(R (R Z7779 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨Z354,(R (R Z4743 u72 72) u103 103),Z354,Z354⟩,⟨Z1383,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1383,Z1383⟩,⟨Z2229,Z6812,Z2229,Z2229⟩,Z3333⟩,⟨⟨Z557,(R (R (R Z4867 u63 63) u72 72) u127 127),Z557,Z557⟩,⟨(R u29 Z1503 29),Z5438,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩,⟨⟨Z908,Z5042,Z908,Z908⟩,⟨Z1782,(R (R Z5616 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2708 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3989 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R Z5081 u84 84) u106 106),Z988,Z988⟩,⟨Z1831,(R (R Z5652 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2777,Z7554,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),(R Z4539 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z5216,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z2032,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2032,Z2032⟩,(R u60 Z3009 60)⟩,⟨⟨Z469,(R Z4779 u72 72),Z469,Z469⟩,⟨Z1413,(R Z5352 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3452⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨(R u29 Z1555 29),(R (R Z5490 u106 106) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1050 29),(R (R Z5114 u63 63) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,(R (R Z5707 u63 63) u127 127),Z1867,Z1867⟩,⟨(R Z2809 u63 63),Z7624,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z283,(R (R Z4623 u103 103) u106 106),Z283,Z283⟩,⟨Z1322,(R (R Z5246 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2049,(R (R (R Z5871 u63 63) u120 120) u127 127),Z2049,Z2049⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z510 u106 106),(R Z4811 u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1431 60),(R Z5385 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2358 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3498⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4960,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5533,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4176 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1121 u24 24),(R Z5158 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1945,Z1945⟩,⟨(R Z2916 u61 61),Z7720,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z310,(R (R Z4707 u63 63) u127 127),Z310,Z310⟩,⟨Z1354,(R (R Z5288 u103 103) u120 120),Z1354,Z1354⟩,⟨(R Z2157 u44 44),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z542,(R (R Z4841 u72 72) u103 103),Z542,Z542⟩,⟨(R u29 Z1474 29),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R (R Z7145 u44 44) u108 108),Z2435,Z2435⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5011 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5573 u120 120),Z1712,Z1712⟩,⟨(R u60 Z2633 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3817⟩⟩,⟨⟨⟨Z159,(R (R (R Z4309 u63 63) u84 84) u127 127),Z159,Z159⟩,⟨(R Z1172 u24 24),(R Z5188 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1971,(R Z5803 u120 120),Z1971,Z1971⟩,⟨(R u60 Z2961 60),(R (R Z7801 u44 44) u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4751 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1392,(R Z5317 u84 84),Z1392,Z1392⟩,⟨Z2235,(R (R Z6832 u44 44) u108 108),Z2235,Z2235⟩,Z3341⟩,⟨⟨Z561,(R Z4874 u72 72),Z561,Z561⟩,⟨(R u29 Z1507 29),Z5443,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R Z931 u84 84),(R (R Z5050 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,(R (R Z5624 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2734,(R (R Z7484 u16 16) u80 80),Z2734,Z2734⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4019 u72 72) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,Z5090,Z997,Z997⟩,⟨Z1845,(R (R Z5662 u63 63) u127 127),Z1845,Z1845⟩,⟨(R Z2781 u120 120),Z7583,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4587 u63 63) u127 127),Z247,Z247⟩,⟨(R u29 Z1273 29),Z5224,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2036,(R Z5845 u106 106),Z2036,Z2036⟩,Z3045⟩,⟨⟨Z477,(R (R Z4787 u72 72) u84 84),Z477,Z477⟩,⟨Z1418,(R Z5358 u84 84),Z1418,Z1418⟩,⟨Z2329,(R (R Z6933 u16 16) u80 80),Z2329,Z2329⟩,Z3458⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4920 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),(R Z5495 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4120 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z5125,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R (R Z5724 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7699,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4636 u103 103) u120 120),Z293,Z293⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨Z2067,Z6737,Z2067,Z2067⟩,Z3158⟩,⟨⟨Z516,(R Z4816 u72 72),Z516,Z516⟩,⟨Z1440,(R (R Z5392 u84 84) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2365 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3512⟩,⟨⟨Z741,Z4974,Z741,Z741⟩,⟨(R u88 Z1643 88),(R (R Z5550 u63 63) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2602 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4188 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1132 88),(R (R Z5164 u63 63) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1950,Z5781,Z1950,Z1950⟩,⟨(R u113 Z2933 113),Z7738,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z323,(R (R (R Z4719 u63 63) u120 120) u127 127),Z323,Z323⟩,⟨Z1358,(R (R Z5294 u106 106) u120 120),Z1358,Z1358⟩,⟨Z2161,(R (R Z6791 u16 16) u80 80),Z2161,Z2161⟩,Z3319⟩,⟨⟨Z546,(R (R Z4851 u72 72) u103 103),Z546,Z546⟩,⟨(R u93 Z1485 93),Z5420,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7155 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5023,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1751,Z1751⟩,⟨(R u60 Z2648 60),(R (R Z7464 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3823⟩⟩,⟨⟨⟨Z176,(R Z4408 u120 120),Z176,Z176⟩,⟨(R u88 Z1178 88),(R Z5198 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1975,(R (R Z5810 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2979,(R (R Z7820 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4761 u72 72) u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1400,(R (R Z5323 u84 84) u120 120),Z1400,Z1400⟩,⟨(R Z2239 u108 108),Z6839,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3372⟩,⟨⟨Z565,(R (R (R Z4879 u72 72) u103 103) u120 120),Z565,Z565⟩,⟨(R u93 Z1527 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩,⟨⟨Z936,Z5060,Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2746,Z7495,Z2746,Z2746⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4032 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z5097,Z1004,Z1004⟩,⟨Z1851,(R Z5681 u103 103),Z1851,Z1851⟩,⟨Z2785,Z7588,Z2785,Z2785⟩⟩,⟨⟨Z258,(R Z4595 u106 106),Z258,Z258⟩,⟨(R u93 Z1287 93),Z5233,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2040,(R (R (R Z5852 u63 63) u106 106) u127 127),Z2040,Z2040⟩,(R Z3049 u124 124)⟩,⟨⟨Z491,(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),Z491,Z491⟩,⟨(R u60 Z1422 60),(R Z5364 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩,⟨⟨Z671,(R Z4937 u84 84),Z671,Z671⟩,⟨(R u93 Z1590 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3713⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z5131 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R Z5736 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2846,Z7706,Z2846,Z2846⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1342,(R (R Z5276 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z522,(R Z4824 u72 72),Z522,Z522⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5399 u84 84) u106 106) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2386 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3530⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4985,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5559 u103 103) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4248,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1136 88),(R (R Z5174 u106 106) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1957,(R Z5791 u103 103),Z1957,Z1957⟩,⟨Z2946,(R (R Z7752 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4735 u72 72) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1369,(R (R Z5302 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2209,Z6800,Z2209,Z2209⟩,Z3325⟩,⟨⟨Z551,(R (R (R Z4858 u63 63) u72 72) u127 127),Z551,Z551⟩,⟨(R u93 Z1493 93),Z5429,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u128 Z2475 128),Z7167,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3595⟩,⟨⟨Z900,(R Z5031 u103 103),Z900,Z900⟩,⟨(R Z1762 u106 106),(R (R Z5597 u63 63) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4420 u63 63) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1182 88),(R Z5203 u84 84),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1985,(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),Z1985,Z1985⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7830 u44 44) u108 108),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4769 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨Z579,(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),Z579,Z579⟩,⟨(R u93 Z1531 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩,⟨⟨Z962,Z5071,Z962,Z962⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨Z2754,Z7516,Z2754,Z2754⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25934 ok25934)
