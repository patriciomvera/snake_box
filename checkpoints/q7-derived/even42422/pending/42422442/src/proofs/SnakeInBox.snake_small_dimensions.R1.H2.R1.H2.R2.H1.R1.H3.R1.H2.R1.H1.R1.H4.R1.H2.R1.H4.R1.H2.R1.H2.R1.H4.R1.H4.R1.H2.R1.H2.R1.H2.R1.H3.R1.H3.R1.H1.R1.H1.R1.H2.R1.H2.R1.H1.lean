import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s19577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1490998) (lf 57349) (lf 57349)) (node (lf 11879669901) (lf 1130537660177088582) (lf 11879669901) (lf 11879669901)) (lf 14430150867) (lf 3211543)) (node (node (lf 900799099506311300) (lf 698136016694919176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322458773) (lf 1153029265873731592) (lf 134702322458773) (lf 134702322458773)) (lf 14832803997) (lf 3178857)) (node (node (lf 7674638247921714299016) (lf 1130531059349127182) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362575901) (lf 8560226081394077073430) (lf 4362575901) (lf 4362575901)) (lf 7986798663) (lf 9371765723749927010320)) (node (node (lf 13745439023113) (lf 792723704772952100) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453701) (lf 8707800060372300988486) (lf 44535120453701) (lf 44535120453701)) (lf 140204310421687) (lf 7379508363183486566428))) (node (node (node (lf 4630618117) (lf 139653010145376) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877964951692) (lf 140754334580840) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 121510330671253) (lf 3326245)) (node (node (lf 9731940485) (lf 936833943771676680) (lf 9731940485) (lf 9731940485)) (node (lf 135802102669491) (lf 114358605185036) (lf 135802102669491) (lf 135802102669491)) (lf 17114587295) (lf 3375485)) (node (node (lf 46731190509573) (lf 891797948303196180) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309023) (lf 108863462883376) (lf 4228309023) (lf 4228309023)) (lf 1621353597059760200) (lf 9371648634557661675544)) (node (node (lf 1286299) (lf 1130512369261789222) (lf 1286299) (lf 1286299)) (lf 114912455614601) (lf 2007225) (lf 98966650126366))) (node (node (node (lf 1543577607) (lf 139649654702126) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1153002877594271752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15101255893) (lf 3522875)) (node (node (lf 10671497359) (lf 10403020812) (lf 10671497359) (lf 10671497359)) (node (lf 35737953558553) (lf 101165002326036) (lf 35737953558553) (lf 35737953558553)) (lf 1990885) (lf 83572547584016)) (node (node (lf 117110136348821) (lf 936833944711200790) (lf 117110136348821) (lf 117110136348821)) (node (lf 11806208975238779568176) (lf 114362497499206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 69826438291503) (lf 7379481339386699038744)) (node (node (lf 10551960982613777399822) (lf 1130531061630828592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1925323) (lf 9445881521099733975230) (lf 98966650126366))) (node (node (node (lf 11208417415) (lf 7896107289032050409536) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 130851011411976) (lf 12282388627) (lf 12282388627)) (lf 1810643) (lf 3391829)) (node (node (lf 26939175837705) (lf 1130537656284774412) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564861) (lf 8707800032884510294036) (lf 1564861) (lf 1564861)) (lf 15638241477) (lf 105562780467216)) (node (node (lf 87421443301511) (lf 16845930564) (lf 87421443301511) (lf 87421443301511)) (node (lf 11953940565910847266820) (lf 17181884534) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7852564533) (lf 6715326497336932417564)) (node (node (lf 1324087980348203014) (lf 1130531062973005892) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 16040648847) (lf 3416479) (lf 105564793733166)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (node (lf 11879620749) (lf 1130531063778312272) (lf 11879620749) (lf 11879620749)) (lf 1744981) (lf 3440925)) (node (node (lf 1138699) (lf 16845438984) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 1153030365385375752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338079) (lf 3342697)) (node (node (lf 1543675923) (lf 1107970730014720014) (lf 1543675923) (lf 1543675923)) (node (lf 499741) (lf 9076734915458884042774) (lf 499741) (lf 499741)) (lf 16577798375) (lf 109960827043856)) (node (node (lf 1261038683667218452) (lf 891802896575283236) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 44535120453641) (lf 8707908152260916215888) (lf 44535120453641) (lf 44535120453641)) (lf 9372058511608756486326) (lf 7822239228152575868956))) (node (node (node (lf 9463472261) (lf 98967723868206) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 1099009161364930670) (lf 26941189316623) (lf 26941189316623)) (lf 65426780905495) (lf 3326247)) (node (node (lf 1171471) (lf 1130533257969762312) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 82472901722126) (lf 100617327796375) (lf 100617327796375)) (lf 23623114846) (lf 3506557)) (node (node (lf 86321931657363) (lf 1130531059751780372) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523341855) (lf 107764488110136) (lf 8523341855) (lf 8523341855)) (lf 15638257865) (lf 86871619387416)) (node (node (lf 1286173) (lf 1130531060959739942) (lf 1286173) (lf 1286173)) (lf 14027399365) (lf 1908921) (lf 116558836432926))) (node (node (node (lf 2617368583) (lf 9371810779537410097204) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622097) (lf 7674521149379438624776) (lf 35737416622097) (lf 35737416622097)) (lf 1761433) (lf 3506497)) (node (node (lf 11745222795) (lf 792718755963994124) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 127553281785876) (lf 106115288719541) (lf 106115288719541)) (lf 133056612319460) (lf 85771570872336)) (node (node (lf 7822230220957885309060) (lf 1071941933532561430) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1441187618913452080) (lf 17181491270) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 17114718383) (lf 7379508360984463310872)) (node (node (lf 999886538786652302) (lf 1130511270958104632) (lf 999886538786652302) (lf 999886538786652302)) (lf 5436383245) (lf 17249067201) (lf 9371765731446508404766))) (node (node (node (lf 13745036271623) (lf 117660629778496) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339638579221) (lf 8707601867903835865096) (lf 31339638579221) (lf 31339638579221)) (lf 1827027) (lf 3391835)) (node (node (lf 79724190736521) (lf 698140415144149006) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056381) (lf 108861718052886) (lf 2056381) (lf 2056381)) (lf 15906676901) (lf 1179664)) (node (node (lf 100615985488019) (lf 15570526312) (lf 100615985488019) (lf 100615985488019)) (node (lf 1026937276696404100) (lf 7674728341350577111096) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16443416757) (lf 98966515908636)) (node (node (lf 100617059360903) (lf 1098986071620747332) (lf 100617059360903) (lf 100617059360903)) (lf 1071978771065159822) (lf 3178761) (lf 139649654702126)))) (node (node (node (node (lf 80273610948740) (lf 117661166649416) (lf 80273610948740) (lf 80273610948740)) (node (lf 12684927117) (lf 1130537660848177232) (lf 12684927117) (lf 12684927117)) (lf 1531287650685304852) (lf 3440927)) (node (node (lf 1155085) (lf 1130494775062216712) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 8707908112678497615880) (lf 31339772796951) (lf 31339772796951)) (lf 1843423) (lf 3309935)) (node (node (lf 12013723795) (lf 10403086356) (lf 12013723795) (lf 12013723795)) (node (lf 1548469) (lf 108862657576996) (lf 1548469) (lf 1548469)) (lf 16040911015) (lf 139647641436176)) (node (node (lf 10268893321) (lf 1098968479434702884) (lf 10268893321) (lf 10268893321)) (node (lf 57729259970569) (lf 8781713156148537688168) (lf 57729259970569) (lf 57729259970569)) (lf 2105591) (lf 105563585773596))) (node (node (node (lf 10000375941) (lf 100067235512366) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510375) (lf 78074452492296) (lf 97318524510375) (lf 97318524510375)) (lf 14430134423) (lf 3309875)) (node (node (lf 81604190059559036492267526) (lf 1130538755527983112) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9076653869361651925158) (lf 114358739402766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305041) (lf 3408255)) (node (node (lf 117108525670547) (lf 10403102742) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114341567) (lf 129754720993336) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 105563317338136)) (node (node (lf 846763051944411276) (lf 1107976778201088038) (lf 846763051944411276) (lf 846763051944411276)) (lf 13490495625) (lf 2056427) (lf 6641611579735509680158))) (node (node (node (lf 4765048839) (lf 7896071254737473241142) (lf 4765048839) (lf 4765048839)) (node (lf 106114751783057) (lf 91268592222216) (lf 106114751783057) (lf 106114751783057)) (lf 1745097) (lf 3293509)) (node (node (lf 6420178585566483398790) (lf 891797947766325260) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639129) (lf 7674674278363839266836) (lf 12416639129) (lf 12416639129)) (lf 7047258181) (lf 6641539514444890226704)) (node (node (lf 47832447000599) (lf 11007123492) (lf 47832447000599) (lf 47832447000599)) (node (lf 1153027620231151800) (lf 17181573200) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577896691) (lf 105563317338136)) (node (node (lf 1351717) (lf 1130531062167699512) (lf 1351717) (lf 1351717)) (lf 14027415695) (lf 3187075) (lf 9371810767442782191646))) (node (node (node (lf 9740205138888510980100) (lf 117661166649416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 7674674271766769500168) (lf 64325255864357) (lf 64325255864357)) (lf 1728715) (lf 3408225)) (node (node (lf 114908697059465) (lf 747682759824424974) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056383) (lf 135249997512726) (lf 2056383) (lf 2056383)) (lf 1892455) (lf 95667175669776)) (node (node (lf 118209782210711) (lf 15973179502) (lf 118209782210711) (lf 118209782210711)) (node (lf 12027736550504451858438) (lf 8707800052675719594040) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 69826975031351) (lf 116558702215196)) (node (node (lf 126455515504774) (lf 140750642962500) (lf 126455515504774) (lf 126455515504774)) (lf 6510223433) (lf 3293449) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 139652204838996) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877965000868) (lf 1071984265065775208) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 14832804037) (lf 3195173)) (node (node (lf 86321394720907) (lf 882790748243132424) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508503) (lf 1153051256106614792) (lf 65424767508503) (lf 65424767508503)) (lf 17114587351) (lf 3252619)) (node (node (lf 29139004465171) (lf 747682760227078164) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592311) (lf 114360350015526) (lf 4362592311) (lf 4362592311)) (lf 9076870068535266164902) (lf 7084252369413516525592)) (node (node (lf 828746454143238280) (lf 1130504672680280102) (lf 828746454143238280) (lf 828746454143238280)) (lf 128106595147973) (lf 17248985321) (lf 9371900838335818137628))) (node (node (node (lf 13221666949) (lf 105564793733166) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 7305577260705321746440) (lf 131403384938639) (lf 131403384938639)) (lf 16577650839) (lf 3211577)) (node (node (lf 9731956875) (lf 698139315498287116) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 8707908115977032499214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 843877) (lf 5756068777307456864272)) (node (node (lf 99516071190661) (lf 882790749182656534) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226783) (lf 127556503011396) (lf 12819226783) (lf 12819226783)) (lf 893029) (lf 139648178307096)) (node (node (lf 8117414155484147122316) (lf 891809493645049904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15638012041) (lf 1720444884563640414) (lf 9371729702649489375262))) (node (node (node (lf 13355786375) (lf 109963377180726) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 108860778528776) (lf 3691421747) (lf 3691421747)) (lf 1646745) (lf 3227975)) (node (node (lf 44531361898509) (lf 1130533258238197772) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526425) (lf 8560172037099036901396) (lf 12953526425) (lf 12953526425)) (lf 7852564549) (lf 9371657637358869921808)) (node (node (lf 47832447049751) (lf 11812429872) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 135255768875116) (lf 1613893) (lf 1613893)) (lf 9224480056519836713138) (lf 117657945423896)) (node (node (lf 12148056197) (lf 1130512371275055172) (lf 12148056197) (lf 12148056197)) (lf 16040730767) (lf 3260675) (lf 9371909846634584522782))) (node (node (node (lf 84122371432583) (lf 139652339056726) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716973740197) (lf 7305793433487435923464) (lf 101716973740197) (lf 101716973740197)) (lf 1663131) (lf 3539297)) (node (node (lf 114910844559501) (lf 891797947900542990) (lf 114910844559501) (lf 114910844559501)) (node (lf 1400987) (lf 1153022669743390742) (lf 1400987) (lf 1400987)) (lf 7047274535) (lf 9371756716550672252944)) (node (node (lf 7896026202252887867526) (lf 16846340214) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14430036103) (lf 8560226106682844512324) (lf 14430036103) (lf 14430036103)) (lf 17114783959) (lf 139648446742556)) (node (node (lf 1400971) (lf 1044943975603830854) (lf 1400971) (lf 1400971)) (lf 14027399313) (lf 3326223) (lf 105565330604086))))) (node (node (node (node (node (lf 90117) (lf 109964048269376) (lf 90117) (lf 90117)) (node (lf 11476967565) (lf 1107994370387132486) (lf 11476967565) (lf 11476967565)) (lf 14295916691) (lf 3424537)) (node (node (lf 900803497552822404) (lf 1130481580922486792) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936804533563976614036) (lf 7674737322161552801800) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826911) (lf 3211625)) (node (node (lf 936845489248256140) (lf 1130533258372415502) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 532541) (lf 8707800033984021921814) (lf 532541) (lf 532541)) (lf 7986798631) (lf 7822284257551779889168)) (node (node (lf 31337759301653) (lf 828752501791981604) (lf 31337759301653) (lf 31337759301653)) (node (lf 57729259987013) (lf 1153035867104346182) (lf 57729259987013) (lf 57729259987013)) (lf 140204310323383) (lf 98966515908636))) (node (node (node (lf 2483200005) (lf 2080894) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1130534364192292972) (lf 1433647) (lf 1433647)) (lf 134704470204565) (lf 3162407)) (node (node (lf 10537279629) (lf 1130517864806744072) (lf 10537279629) (lf 10537279629)) (node (lf 105015777091751) (lf 129751768203276) (lf 105015777091751) (lf 105015777091751)) (lf 1843297) (lf 3391869)) (node (node (lf 46732801187861) (lf 1130512368053829652) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 114361021104176) (lf 8523341879) (lf 8523341879)) (lf 1621353597059760200) (lf 86871619387416)) (node (node (lf 1302683) (lf 936839992360697894) (lf 1302683) (lf 1302683)) (lf 15638012103) (lf 2105577) (lf 100066161770526))) (node (node (node (lf 2617319431) (lf 9371765743541136310324) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 82472499068936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1761493) (lf 3350935)) (node (node (lf 11745239183) (lf 16845471756) (lf 11745239183) (lf 11745239183)) (node (lf 35737953542169) (lf 107762072190996) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 85771570872336)) (node (node (lf 7822122132367603810436) (lf 1130517865746268182) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1441187619047702584) (lf 127556637229126) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1648378493627318318) (lf 7822203197156533583896)) (node (node (lf 86441664369572064459407374) (lf 1130533260654116912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1663115) (lf 9445881521099197104318) (lf 7084369466302363254814))) (node (node (node (lf 13355901063) (lf 109964048269376) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 134149546344456) (lf 16308953267) (lf 16308953267)) (lf 1810635) (lf 3424597)) (node (node (lf 44531361882121) (lf 1107970729880502284) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548467) (lf 8707908119275567382548) (lf 1548467) (lf 1548467)) (lf 15638241445) (lf 109960827043856)) (node (node (lf 100615985504407) (lf 13288824902) (lf 100615985504407) (lf 100615985504407)) (node (lf 125358554284229) (lf 8707908128071660404772) (lf 125358554284229) (lf 125358554284229)) (lf 7852433461) (lf 7084261378811794538524)) (node (node (lf 1324114369164197927) (lf 1130533261996294212) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1071978771065159878) (lf 3449251) (lf 109962840309806)))) (node (node (node (node (lf 1138823) (lf 1572928) (lf 1138823) (lf 1138823)) (node (lf 15906250917) (lf 1130533262801600592) (lf 15906250917) (lf 15906250917)) (lf 64327135043605) (lf 3490077)) (node (node (lf 1006739467) (lf 738675560167014408) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 8560226073697495678984) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8523604055) (lf 3211631)) (node (node (lf 3422740499) (lf 140747018035214) (lf 3422740499) (lf 3422740499)) (node (lf 12953559221) (lf 1153035863883120662) (lf 12953559221) (lf 12953559221)) (lf 15638257863) (lf 116557896908816)) (node (node (lf 84122774184073) (lf 1130512369127571492) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259986953) (lf 1153049061915164752) (lf 57729259986953) (lf 57729259986953)) (lf 17249001717) (lf 9371765730346996776988))) (node (node (node (lf 10000343173) (lf 7084369475098456277038) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 1108016360619688046) (lf 61026184060967) (lf 61026184060967)) (lf 12618104422856248672326) (lf 3178801)) (node (node (lf 17043571204107) (lf 1071941932593037320) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015642742935) (lf 91268994875406) (lf 105015642742935) (lf 105015642742935)) (lf 193520556818512) (lf 3539325)) (node (node (lf 99516071190675) (lf 1130533258775068692) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575607) (lf 108863999754296) (lf 12953575607) (lf 12953575607)) (lf 128108541542600) (lf 95667712540696)) (node (node (lf 1279038238836817932) (lf 1130533259983028262) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 128107132035269) (lf 1153056760913526968) (lf 117658348077086))) (node (node (node (lf 4764852231) (lf 7822320306140008218676) (lf 4764852231) (lf 4764852231)) (node (lf 167129056133136) (lf 8559964864919107715080) (lf 167129056133136) (lf 167129056133136)) (lf 15101239497) (lf 3522881)) (node (node (lf 96217938911367) (lf 828747552983023628) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639157) (lf 129752305074196) (lf 12416639157) (lf 12416639157)) (lf 1876069) (lf 9371648630159615164432)) (node (node (lf 1237015) (lf 1107970730551590934) (lf 1237015) (lf 1237015)) (node (lf 141300197744817) (lf 127557308317776) (lf 141300197744817) (lf 141300197744817)) (lf 1144045712696983726) (lf 98966247473176)) (node (node (lf 999903581552459926) (lf 891813891691561016) (lf 999903581552459926) (lf 999903581552459926)) (lf 7315529741) (lf 17248821441) (lf 7822284265248361283614))) (node (node (node (lf 40133852274697) (lf 9371909865326282195008) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864371) (lf 8707610875103090622472) (lf 64325255864371) (lf 64325255864371)) (lf 1827019) (lf 3440987)) (node (node (lf 97316511015053) (lf 1130485979371716622) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564851) (lf 114359276273686) (lf 1564851) (lf 1564851)) (lf 16443547845) (lf 6715398548333900709904)) (node (node (lf 118208171532435) (lf 16846225512) (lf 118208171532435) (lf 118208171532435)) (node (lf 125358554259588) (lf 8560172056890246201400) (lf 125358554259588) (lf 125358554259588)) (lf 2023543) (lf 100066027552796)) (node (node (lf 127005875364007) (lf 1130537660042870852) (lf 127005875364007) (lf 127005875364007)) (lf 1071978771065127054) (lf 3211529) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 1638472) (lf 1089541) (lf 1089541)) (node (lf 15906349221) (lf 140751448268880) (lf 15906349221) (lf 15906349221)) (lf 14295916741) (lf 3490079)) (node (node (lf 1946263563) (lf 792718755695558664) (lf 1946263563) (lf 1946263563)) (node (lf 65424767508531) (lf 1153049057083326472) (lf 65424767508531) (lf 65424767508531)) (lf 17114603743) (lf 3342703)) (node (node (lf 14161207443) (lf 16845537300) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 114360215797796) (lf 12685058205) (lf 12685058205)) (lf 16577781959) (lf 85772107743256)) (node (node (lf 12416393367) (lf 1130537657895387172) (lf 12416393367) (lf 12416393367)) (node (lf 57729796874249) (lf 9003074085033454960744) (lf 57729796874249) (lf 57729796874249)) (lf 2023657) (lf 9371810766343270563868))) (node (node (node (lf 11074117765) (lf 9371765740242601426990) (lf 11074117765) (lf 11074117765)) (node (lf 105015240155303) (lf 8707502788712033533960) (lf 105015240155303) (lf 105015240155303)) (lf 14967038151) (lf 3424565)) (node (node (lf 9961448974183116652550) (lf 140747891343368) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 135249460641806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17248821469) (lf 3441023)) (node (node (lf 86321931657349) (lf 16845553686) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819292335) (lf 135252279214136) (lf 12819292335) (lf 12819292335)) (lf 16040943819) (lf 109961363914776)) (node (node (lf 990878240020267148) (lf 140748629696550) (lf 990878240020267148) (lf 990878240020267148)) (lf 128106595131529) (lf 25502318652) (lf 7084333437505344225310))) (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (node (lf 12953460881) (lf 96766150443016) (lf 12953460881) (lf 12953460881)) (lf 1745049) (lf 3342661)) (node (node (lf 1187857) (lf 936833944040112140) (lf 1187857) (lf 1187857)) (node (lf 106115288703129) (lf 1153022669609173012) (lf 106115288703129) (lf 106115288703129)) (lf 7047258149) (lf 6715326490739862650896)) (node (node (lf 30238650327059) (lf 16845668388) (lf 30238650327059) (lf 30238650327059)) (node (lf 1153027620231151792) (lf 130857453863016) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443662547) (lf 9371810764144247308312)) (node (node (lf 160535408967717) (lf 1071957876786708536) (lf 160535408967717) (lf 160535408967717)) (lf 14966988999) (lf 3195139) (lf 109961766567966))) (node (node (node (lf 9740205143286557491204) (lf 123158724870216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 8560117987306438590472) (lf 64325255864341) (lf 64325255864341)) (lf 2056403) (lf 3440993)) (node (node (lf 114910844559503) (lf 792718756098211854) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466539) (lf 17181098006) (lf 1466539) (lf 1466539)) (lf 7449944167) (lf 7084360451406527102992)) (node (node (lf 6715326495144419672198) (lf 16846274670) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14430052551) (lf 7674737355146901635140) (lf 14430052551) (lf 14430052551)) (lf 13798700558169410289718) (lf 117658213859356)) (node (node (lf 126456052375686) (lf 140754334285892) (lf 126456052375686) (lf 126456052375686)) (lf 5436416017) (lf 3326217) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 1753174) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280492531852) (lf 1130534363923857512) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 16443416773) (lf 3227941)) (node (node (lf 9731940491) (lf 1130511267736879112) (lf 9731940491) (lf 9731940491)) (node (lf 65424633159703) (lf 78074720927756) (lf 65424633159703) (lf 65424633159703)) (lf 14967038111) (lf 3449251)) (node (node (lf 29139004497941) (lf 1130504671472320532) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592303) (lf 135251071254566) (lf 4362592303) (lf 4362592303)) (lf 1908841) (lf 7379400274593406222360)) (node (node (lf 1269787) (lf 882796796832153638) (lf 1269787) (lf 1269787)) (lf 110514274869385) (lf 2105589) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 9371810776238875213870) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 7674512142180183867400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 118211661586583) (lf 3277113)) (node (node (lf 87420906365063) (lf 1130484879725854732) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 82473304375316) (lf 1515577) (lf 1515577)) (lf 1594336947366314084) (lf 83572547584016)) (node (node (lf 117110136316053) (lf 1130511268676403222) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325167) (lf 129755526299716) (lf 17114325167) (lf 17114325167)) (lf 15906717924) (lf 6641611576436974796824)) (node (node (lf 1302559) (lf 936845489918836784) (lf 1302559) (lf 1302559)) (lf 8560226109437932765320) (lf 1720444884563509310) (lf 6715425577628246376478))) (node (node (node (lf 10134610055) (lf 116560447045686) (lf 10134610055) (lf 10134610055)) (node (lf 11289920813158069854226) (lf 114358336749576) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 778323) (lf 3293511)) (node (node (lf 26939175854089) (lf 1071941932861472780) (lf 26939175854089) (lf 26939175854089)) (node (lf 516157) (lf 7674737328758622568468) (lf 516157) (lf 516157)) (lf 7852564517) (lf 95667175669776)) (node (node (lf 84023517546404981246148614) (lf 12349300792) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5704851525) (lf 17181802604) (lf 5704851525) (lf 5704851525)) (lf 2007157) (lf 139648178307096)) (node (node (lf 15369412773) (lf 936856485035114564) (lf 15369412773) (lf 15369412773)) (lf 16040681671) (lf 3293443) (lf 139648580960286))) (node (node (node (lf 84122371432581) (lf 138004547862555) (lf 84122371432581) (lf 84122371432581)) (node (lf 103916265447589) (lf 7674728314962298044424) (lf 103916265447589) (lf 103916265447589)) (lf 9224371956932425629850) (lf 3162467)) (node (node (lf 114910844559497) (lf 1130512367651176462) (lf 114910844559497) (lf 114910844559497)) (node (lf 2056363) (lf 7674728322658879438870) (lf 2056363) (lf 2056363)) (lf 7986864231) (lf 7084369458605781860368)) (node (node (lf 7896026205551489900678) (lf 2097307) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15503777927) (lf 1153035866970128452) (lf 15503777927) (lf 15503777927)) (lf 17114783927) (lf 6715398554930970476572)) (node (node (lf 1925291) (lf 1130531063107223622) (lf 1925291) (lf 1925291)) (lf 15101206673) (lf 3195157) (lf 109963377180726))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116561118134336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15906201765) (lf 1130538759688732742) (lf 15906201765) (lf 15906201765)) (lf 14430134419) (lf 3375389)) (node (node (lf 900803498022609030) (lf 1130484879457419272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 9002857885867424759972) (lf 8560181037701221892104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510338135) (lf 3228009)) (node (node (lf 936845489248256136) (lf 1071941932995690510) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094074909) (lf 8781587010278994346006) (lf 4094074909) (lf 4094074909)) (lf 6912794663) (lf 105562780467216)) (node (node (lf 31337759301641) (lf 1130504672546062372) (lf 31337759301641) (lf 31337759301641)) (node (lf 40136939708425) (lf 8707908146763358076998) (lf 40136939708425) (lf 40136939708425)) (lf 140204310192311) (lf 9371756723147742019612))) (node (node (node (lf 4630683653) (lf 6715425586424339398702) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349391) (lf 1130537662727225452) (lf 26941189349391) (lf 26941189349391)) (lf 1761367) (lf 3211559)) (node (node (lf 10537246853) (lf 1044920334828765192) (lf 10537246853) (lf 10537246853)) (node (lf 101717107859607) (lf 135249326424076) (lf 101717107859607) (lf 101717107859607)) (lf 193520556818512) (lf 3416479)) (node (node (lf 83417800140907063963435012) (lf 936833944576983060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243487) (lf 135251742343216) (lf 4228243487) (lf 4228243487)) (lf 197919140266056) (lf 6420178589958019465240)) (node (node (lf 1269907) (lf 1130517866820010022) (lf 1269907) (lf 1269907)) (lf 13490512009) (lf 17248886969) (lf 105563719991326))) (node (node (node (lf 4764803079) (lf 7896071253637961613364) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 7231799291609604079624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843415) (lf 3375425)) (node (node (lf 96217938911371) (lf 738675560435449868) (lf 96217938911371) (lf 96217938911371)) (node (lf 1405154423445291032) (lf 108861583835156) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1990887) (lf 7084252365015470014480)) (node (node (lf 7822230220957885309074) (lf 1130531059885998102) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1441187619047702576) (lf 129755660517446) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040943791) (lf 95667712540696)) (node (node (lf 105014031999119) (lf 1071953478740197424) (lf 105014031999119) (lf 105014031999119)) (lf 5436432453) (lf 9408965512754617893054) (lf 7379517371482252951582))) (node (node (node (lf 13356032135) (lf 7896161332227578953792) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177462849682) (lf 135249057988616) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 2056413) (lf 3424599)) (node (node (lf 44533509398541) (lf 140754333827084) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548459) (lf 101165136543766) (lf 1548459) (lf 1548459)) (lf 16443613413) (lf 116557896908816)) (node (node (lf 118208171548823) (lf 16845946950) (lf 118208171548823) (lf 118208171548823)) (node (lf 116561655931012) (lf 8707800042780114944038) (lf 116561655931012) (lf 116561655931012)) (lf 13724904574675183108148) (lf 86871887822876)) (node (node (lf 1324114368627269638) (lf 1071964473856475204) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 999913480043151502) (lf 3514795) (lf 117659421818926)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (node (lf 12685025421) (lf 1071971070926241872) (lf 12685025421) (lf 12685025421)) (lf 1531287650685304900) (lf 3359007)) (node (node (lf 9597722763) (lf 1130493675550572552) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 8707800026287440527368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6376054815) (lf 3244399)) (node (node (lf 10134659219) (lf 140754333843470) (lf 10134659219) (lf 10134659219)) (node (lf 1581245) (lf 8707908120375079010326) (lf 1581245) (lf 1581245)) (lf 15638257831) (lf 9371900831738748370960)) (node (node (lf 101715094462613) (lf 1044925283906158628) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729796874309) (lf 8781713142954398154832) (lf 57729796874309) (lf 57729796874309)) (lf 2023669) (lf 7822284264148849655836))) (node (node (node (lf 11074084997) (lf 7379517380278345973806) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 140754334629998) (lf 61026184060943) (lf 61026184060943)) (lf 12618104422856248672278) (lf 3244337)) (node (node (lf 25840603766799) (lf 1130534357481406472) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968320663) (lf 96766553096206) (lf 135801968320663) (lf 135801968320663)) (lf 23623114832) (lf 3359103)) (node (node (lf 117108257235091) (lf 1071941933398343700) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575599) (lf 114361557975096) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 98966247473176)) (node (node (lf 1279055281468424212) (lf 1071947981182058534) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 114912455598217) (lf 2089211) (lf 1294366))) (node (node (node (lf 2617434119) (lf 109963242962996) (lf 2617434119) (lf 2617434119)) (node (lf 12953460911) (lf 1153003977105915912) (lf 12953460911) (lf 12953460911)) (lf 1843413) (lf 3547567)) (node (node (lf 10671480967) (lf 882790748511567884) (lf 10671480967) (lf 10671480967)) (node (lf 106115288719513) (lf 135249863294996) (lf 106115288719513) (lf 106115288719513)) (lf 7315726437) (lf 86871082516496)) (node (node (lf 30238650343447) (lf 1130538756467507222) (lf 30238650343447) (lf 30238650343447)) (node (lf 869299194305118384) (lf 129756331606096) (lf 869299194305118384) (lf 869299194305118384)) (lf 7986913395) (lf 7084369463003828371480)) (node (node (lf 999903581552459918) (lf 1130512370469748792) (lf 999903581552459918) (lf 999903581552459918)) (lf 7315431437) (lf 141304291655872) (lf 7896071241543333707806))) (node (node (node (lf 9739988966106397196292) (lf 139650862661696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64324987412501) (lf 7231952413996934955016) (lf 64324987412501) (lf 64324987412501)) (lf 2056415) (lf 3318163)) (node (node (lf 114908697059469) (lf 10403037198) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564843) (lf 127553416003606) (lf 1564843) (lf 1564843)) (lf 16443547813) (lf 7084333429808762830864)) (node (node (lf 100615985488007) (lf 15838961772) (lf 100615985488007) (lf 100615985488007)) (node (lf 1630279) (lf 8707746009480191049784) (lf 1630279) (lf 1630279)) (lf 69826975260759) (lf 105563585773596)) (node (node (lf 100067236438150) (lf 1107993270875504708) (lf 100067236438150) (lf 100067236438150)) (lf 1071978770662473870) (lf 3227913) (lf 105565196386356)))) (node (node (node (node (lf 872488965) (lf 139651399532616) (lf 872488965) (lf 872488965)) (node (lf 15906152589) (lf 140754334384208) (lf 15906152589) (lf 15906152589)) (lf 134704470319301) (lf 3522847)) (node (node (lf 1946296333) (lf 1130500272620437512) (lf 1946296333) (lf 1946296333)) (node (lf 31339772698647) (lf 8781713103371979554824) (lf 31339772698647) (lf 31339772698647)) (lf 15101321375) (lf 3309941)) (node (node (lf 7748434236364146507923) (lf 738675560972320788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548445) (lf 135250937036836) (lf 1548445) (lf 1548445)) (lf 16577781927) (lf 6420169582758764707864)) (node (node (lf 10268876937) (lf 1107975678689460260) (lf 10268876937) (lf 10268876937)) (lf 114912455614661) (lf 16577798329) (lf 7822320292945868685340))) (node (node (node (lf 13221601413) (lf 7822284274044454305838) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 81372987424776) (lf 97318524477583) (lf 97318524477583)) (lf 16577650887) (lf 3424567)) (node (node (lf 87420906365067) (lf 140754333794312) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076626847213796245654) (lf 17181032462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17248821457) (lf 3506559)) (node (node (lf 99516339658901) (lf 738675561106538518) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292319) (lf 108864805060676) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 123155503644696)) (node (node (lf 990895282651873428) (lf 882802294390292528) (lf 990895282651873428) (lf 990895282651873428)) (lf 15638077641) (lf 25502253116) (lf 7822203200455068467230))) (node (node (node (lf 10134560903) (lf 9371810780636921724982) (lf 10134560903) (lf 10134560903)) (node (lf 105564995960976) (lf 101164197019656) (lf 105564995960976) (lf 105564995960976)) (lf 1843401) (lf 3162439)) (node (node (lf 9346855575561) (lf 1044920335097200652) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526453) (lf 7305793440084505690132) (lf 12953526453) (lf 12953526453)) (lf 7852630117) (lf 7084261372214724771856)) (node (node (lf 47830836371475) (lf 11141341222) (lf 47830836371475) (lf 47830836371475)) (node (lf 1153027620231119024) (lf 135255500439656) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577880275) (lf 7822320290746845429784)) (node (node (lf 160535408844804) (lf 1130537659237564472) (lf 160535408844804) (lf 160535408844804)) (lf 16040730823) (lf 3219847) (lf 116558836432926))) (node (node (node (lf 9740205143287027277830) (lf 139651399532616) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64324987297813) (lf 8707691939896383438856) (lf 64324987297813) (lf 64324987297813)) (lf 1728667) (lf 3490145)) (node (node (lf 97316510998665) (lf 882790748645785614) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466523) (lf 7305739397988488773654) (lf 1466523) (lf 1466523)) (lf 7986815079) (lf 7822230214356251344912)) (node (node (lf 7895918115861830975622) (lf 16846323828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13490512007) (lf 8560181070686570725444) (lf 13490512007) (lf 13490512007)) (lf 17114783987) (lf 123155772080156)) (node (node (lf 1035927981531652230) (lf 936857584546742342) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510223377) (lf 3162383) (lf 1474612)))) (node (node (node (node (lf 1409392645) (lf 139652339056726) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965000844) (lf 1130537662458789992) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 14295802005) (lf 3260709)) (node (node (lf 10537246859) (lf 891797947497889800) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 96766418878476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2089183) (lf 3187075)) (node (node (lf 46731190542357) (lf 882790749048438804) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592287) (lf 17181229094) (lf 4362592287) (lf 4362592287)) (lf 1621353597059760200) (lf 7822122132363240767512)) (node (node (lf 237595) (lf 1130511269750145062) (lf 237595) (lf 237595)) (lf 14027399367) (lf 2007273) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 109962840309806) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 8559955857719852957704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135804116066455) (lf 3359035)) (node (node (lf 9731956871) (lf 698140415009931276) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 7674521155976508391444) (lf 35737953558581) (lf 35737953558581)) (lf 1892581) (lf 7084234350616960499728)) (node (node (lf 99516339626117) (lf 891797948437413910) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325151) (lf 135253084520516) (lf 17114325151) (lf 17114325151)) (lf 1957999) (lf 6715398552731947221016)) (node (node (lf 10551960965571011592206) (lf 1130517867491098672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 876619) (lf 1720444884026638398) (lf 7084360459103108497438))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 127552476479496) (lf 12282405043) (lf 12282405043)) (lf 1558297153620230170) (lf 3342663)) (node (node (lf 44531361898505) (lf 1130534357749841932) (lf 44531361898505) (lf 44531361898505)) (node (lf 516147) (lf 8560181044298291658772) (lf 516147) (lf 516147)) (lf 6778560549) (lf 98965710602256)) (node (node (lf 87421443301523) (lf 16845832248) (lf 87421443301523) (lf 87421443301523)) (node (lf 6778691653) (lf 135255903092846) (lf 6778691653) (lf 6778691653)) (lf 7852679253) (lf 86871887822876)) (node (node (lf 125356406513796) (lf 1130517868833275972) (lf 125356406513796) (lf 125356406513796)) (lf 13624729743) (lf 3318163) (lf 98967723868206))) (node (node (node (lf 684626317392527492) (lf 698134917183275016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101716973625493) (lf 8560172030501967134728) (lf 101716973625493) (lf 101716973625493)) (lf 15101305045) (lf 3195235)) (node (node (lf 792713258540826760) (lf 936833944174329870) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9224227824150015983770) (lf 8560172038198548529174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449927751) (lf 7822239221555506102288)) (node (node (lf 7896026205551422750854) (lf 2097403) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1035945575462789254) (lf 8707908145663846449220) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781943) (lf 7084333436405832597532)) (node (node (lf 11745452171) (lf 1130533262130511942) (lf 11745452171) (lf 11745452171)) (lf 123159329702032) (lf 3277077) (lf 116560447045686))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (node (lf 12685025445) (lf 1044949473161969744) (lf 12685025445) (lf 12685025445)) (lf 1089988771796639890) (lf 3391773)) (node (node (lf 900803498022609028) (lf 10402988040) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9002857885867424759956) (lf 8707754990291166740488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523620447) (lf 3309929)) (node (node (lf 936845489248239752) (lf 1130534357884059662) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 499765) (lf 9002947939163911618582) (lf 499765) (lf 499765)) (lf 16040927463) (lf 9371810759746200797200)) (node (node (lf 31337759285257) (lf 882795697320525860) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874311) (lf 1153049061244076102) (lf 57729796874311) (lf 57729796874311)) (lf 135805189939383) (lf 7084369465202851627036))) (node (node (node (lf 4630814725) (lf 7084360467899201519662) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060971) (lf 140754334613612) (lf 61026184060971) (lf 61026184060971)) (lf 65426781003847) (lf 3309863)) (node (node (lf 702640716170477700) (lf 1130531058946473992) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669463) (lf 7674584201973245181964) (lf 135802102669463) (lf 135802102669463)) (lf 193520556818512) (lf 3441021)) (node (node (lf 83418980840614172431630340) (lf 1130517865612050452) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341871) (lf 17181311024) (lf 8523341871) (lf 8523341871)) (lf 197919140249672) (lf 7084261376612771282968)) (node (node (lf 1269899) (lf 1044926383417786406) (lf 1269899) (lf 1269899)) (lf 128106595147913) (lf 2105529) (lf 109961766567966))) (node (node (node (lf 1543626759) (lf 105565196386356) (lf 1543626759) (lf 1543626759)) (node (lf 1450033) (lf 7305586267904576503816) (lf 1450033) (lf 1450033)) (lf 1761481) (lf 3408193)) (node (node (lf 10671480971) (lf 747682759690207244) (lf 10671480971) (lf 10671480971)) (node (lf 1405158271937331224) (lf 114359142055956) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1990891) (lf 7822122127965194256400)) (node (node (lf 7822230218758660702340) (lf 1130533258909286422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1441187619047669808) (lf 135253218738246) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040911023) (lf 9371729699350954491928)) (node (node (lf 855771350710796430) (lf 882806692436803640) (lf 855771350710796430) (lf 855771350710796430)) (lf 7315529797) (lf 17249067233) (lf 100066161770526))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 17180983304) (lf 1482805) (lf 1482805)) (lf 1810587) (lf 3359067)) (node (node (lf 44533509398537) (lf 698139315632504846) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548443) (lf 107762206408726) (lf 1548443) (lf 1548443)) (lf 15906676933) (lf 117657408552976)) (node (node (lf 118209782161559) (lf 16846028880) (lf 118209782161559) (lf 118209782161559)) (node (lf 125357748953220) (lf 8707908129171172032550) (lf 125357748953220) (lf 125357748953220)) (lf 16443547829) (lf 95667980976156)) (node (node (lf 1324114369164140550) (lf 1130534361507938372) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1071971074081079438) (lf 3547567) (lf 1425454)))) (node (node (node (node (lf 1204363) (lf 116561655005256) (lf 1204363) (lf 1204363)) (node (lf 15906250893) (lf 1130534362313244752) (lf 15906250893) (lf 15906250893)) (lf 1531270608053633044) (lf 3408159)) (node (node (lf 7453250302387237781643) (lf 747682759421771784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 1153035862943596552) (lf 1499191) (lf 1499191)) (lf 8523603999) (lf 3285391)) (node (node (lf 14161191059) (lf 698140415546802196) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 1153049058022850582) (lf 12953559197) (lf 12953559197)) (lf 16040911047) (lf 117657408552976)) (node (node (lf 10268893333) (lf 1071946881670430756) (lf 10268893333) (lf 10268893333)) (node (lf 44535120437257) (lf 9003074071839315427408) (lf 44535120437257) (lf 44535120437257)) (lf 16577896633) (lf 7896071240443822080028))) (node (node (node (lf 13221568645) (lf 7822239238048180518958) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 76974940848136) (lf 61026049777679) (lf 61026049777679)) (lf 14430134471) (lf 3195187)) (node (node (lf 25840603750407) (lf 1130537656016338952) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 108861181181966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321425) (lf 3383707)) (node (node (lf 99516339626131) (lf 1130537656821645332) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575583) (lf 127555697705016) (lf 12953575583) (lf 12953575583)) (lf 7449960523) (lf 100065759117336)) (node (node (lf 1279055281468424204) (lf 1098969578946330662) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 15638012101) (lf 2056435) (lf 139648580960286))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (node (lf 11879702673) (lf 90169080578056) (lf 11879702673) (lf 11879702673)) (lf 15101239449) (lf 3195205)) (node (node (lf 11745353871) (lf 1130511268005314572) (lf 11745353871) (lf 11745353871)) (node (lf 12953526455) (lf 17181081620) (lf 12953526455) (lf 12953526455)) (lf 7852597349) (lf 6420178585559972954128)) (node (node (lf 47830836387863) (lf 140754333909014) (lf 47830836387863) (lf 47830836387863)) (node (lf 9445602264933595545776) (lf 135253889826896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7852679219) (lf 100065759117336)) (node (node (lf 8191210140077751713934) (lf 1130517868027969592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14027415751) (lf 3162371) (lf 105563719991326))) (node (node (node (lf 79791760533807327459983364) (lf 116561655005256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339638464533) (lf 7305739390291907379208) (lf 31339638464533) (lf 31339638464533)) (lf 1826971) (lf 3375457)) (node (node (lf 97316511015049) (lf 738675560569667598) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564827) (lf 129752439291926) (lf 1564827) (lf 1564827)) (lf 15369543845) (lf 7895990169053459496976)) (node (node (lf 118208171532423) (lf 16846258284) (lf 118208171532423) (lf 118208171532423)) (node (lf 1468229558448218118) (lf 8560226100085774745656) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 69826975162455) (lf 109961632350236)) (node (node (lf 126456052433063) (lf 1130538759554515012) (lf 126456052433063) (lf 126456052433063)) (lf 1712209) (lf 3260681) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 1736788) (lf 1409359877) (lf 1409359877)) (node (lf 846773498378748044) (lf 1130533264412213352) (lf 846773498378748044) (lf 846773498378748044)) (lf 117112149942421) (lf 3178789)) (node (node (lf 1946263557) (lf 1130504670667014152) (lf 1946263557) (lf 1946263557)) (node (lf 65424767508519) (lf 9003074032256896827400) (lf 65424767508519) (lf 65424767508519)) (lf 1827031) (lf 3211639)) (node (node (lf 1220629) (lf 1130493676355878932) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 108862791794726) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 6715317487938654404632)) (node (node (lf 12416393353) (lf 792724804284579878) (lf 12416393353) (lf 12416393353)) (lf 13490512069) (lf 2023609) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 7896071250339426730030) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 7231790284410349322248) (lf 131403519221927) (lf 131403519221927)) (lf 14430036119) (lf 3178809)) (node (node (lf 96216999387275) (lf 698136016963354636) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651826838) (lf 8707800029585975410702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564942032) (lf 3539327)) (node (node (lf 117108525703317) (lf 747682760361295894) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325175) (lf 114362363281476) (lf 17114325175) (lf 17114325175)) (lf 893035) (lf 1245208)) (node (node (lf 990895282651873420) (lf 1130511270421233712) (lf 990895282651873420) (lf 990895282651873420)) (lf 14027399305) (lf 69826975227999) (lf 95668115193886))) (node (node (node (lf 11208302727) (lf 7896107283534492270646) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 107761266884616) (lf 1466419) (lf 1466419)) (lf 1843353) (lf 3211591)) (node (node (lf 26939175854093) (lf 1130531059214909452) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 7674728321559367811092) (lf 12416622745) (lf 12416622745)) (lf 7315693605) (lf 86871082516496)) (node (node (lf 47830836371463) (lf 16845684774) (lf 47830836371463) (lf 47830836371463)) (node (lf 1153027620096901296) (lf 17181769832) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16577880243) (lf 109961363914776)) (node (node (lf 1315106070263537668) (lf 891820488761327684) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 14027382927) (lf 3227907) (lf 117658348077086))) (node (node (node (lf 9740205143287027277828) (lf 139652204838996) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93091568025198314593337364) (lf 1153022668803866632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 2056395) (lf 3514795)) (node (node (lf 114908697043081) (lf 1130511268139532302) (lf 114908697043081) (lf 114908697043081)) (node (lf 2056371) (lf 7674674279463350894614) (lf 2056371) (lf 2056371)) (lf 7047274567) (lf 98965710602256)) (node (node (lf 7896026205551489900690) (lf 16510050422) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 15503909063) (lf 1153030369411907652) (lf 15503909063) (lf 15503909063)) (lf 16577880247) (lf 1277980)) (node (node (lf 1433771) (lf 1130517868967493702) (lf 1433771) (lf 1433771)) (lf 1513262256791027728) (lf 3244303) (lf 139650057355316)))) (node (node (node (node (lf 2483134469) (lf 1835104) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877562298508) (lf 1130538761970434152) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 134705007206597) (lf 3309861)) (node (node (lf 86321394720901) (lf 1130512367248523272) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957927) (lf 107761535320076) (lf 101717107957927) (lf 101717107957927)) (lf 1826975) (lf 3219847)) (node (node (lf 46732801155093) (lf 1130511268542185492) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523358271) (lf 101166881374256) (lf 8523358271) (lf 8523358271)) (lf 197919140266084) (lf 85772107743256)) (node (node (lf 253979) (lf 891803996086911014) (lf 253979) (lf 253979)) (lf 128107132035271) (lf 16443580601) (lf 95668115193886))) (node (node (node (lf 1006706695) (lf 116559910174766) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 8707529810309797806088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076798001593970114710) (lf 3391803)) (node (node (lf 96217938927759) (lf 1130485979237498892) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772813337) (lf 1153003977911222292) (lf 31339772813337) (lf 31339772813337)) (lf 1925349) (lf 7822104113566684741648)) (node (node (lf 117108525670533) (lf 1130512368188047382) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 17181474884) (lf 1581121) (lf 1581121)) (lf 69826438324271) (lf 7084333434206809341976)) (node (node (lf 10551960982613777399830) (lf 1044931880975925296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 614411) (lf 14093884494345342271550) (lf 7822230222052832739358))) (node (node (node (lf 13355835527) (lf 139650191573046) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 129751499767816) (lf 12148170899) (lf 12148170899)) (lf 1827037) (lf 3244369)) (node (node (lf 44533509398543) (lf 1098963530625744908) (lf 44533509398543) (lf 44533509398543)) (node (lf 11584834534455200006170) (lf 8560226080294565445652) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15906709733) (lf 100065222246416)) (node (node (lf 100615582834835) (lf 13154607172) (lf 100615582834835) (lf 100615582834835)) (node (lf 5704818693) (lf 135256305746036) (lf 5704818693) (lf 5704818693)) (lf 7852679221) (lf 6641539521041959993372)) (node (node (lf 1368103) (lf 1044942876092203076) (lf 1368103) (lf 1368103)) (lf 14966907023) (lf 3350935) (lf 100067235512366))) (node (node (node (lf 7379382255801213173892) (lf 1130480481410842632) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702591025317) (lf 8707745983091911983112) (lf 134702591025317) (lf 134702591025317)) (lf 15101304989) (lf 3309923)) (node (node (lf 936828446616682632) (lf 1044920335231418382) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362575925) (lf 8707745990788493377558) (lf 4362575925) (lf 4362575925)) (lf 7449927719) (lf 100065222246416)) (node (node (lf 1253401) (lf 747687708499165220) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 8560226107782356140102) (lf 1646665) (lf 1646665)) (lf 16577650871) (lf 95667980976156)) (node (node (lf 11879669925) (lf 1071965573368102982) (lf 11879669925) (lf 11879669925)) (lf 5839167571) (lf 3162391) (lf 117659958689846))))))
set_option maxRecDepth 524288 in
private def p19577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de03b8bf997f2148a5e8c2ad17a13216238843e90af0a6421488568cc307cc0f8829f046110863528660882f108420b469b845e079232ac4f70ca919ae06a80708ccb13dc1b7442b88561174332869b0cd5320e1528bc6990313e462e4c7f89a213cc2904c7d8a6214ea614c5f31852148263dcc290be50aae2a482aa98f33014036441f80c6107a1efc3df08f510f6031843d06f91a2e296867d8a8612ec345869f0cf92abe18f8697890e2aba2b9c4fb0a5a0fae2b986510d2d0f9e1f3846b07d5159626c840b0ac917d634e85f48d1b1a6434646238c46092a638c19518e131de2a186290c861a4a1d7c4e1083a0eba31ec6af0c7a0b7a63ac195005601fa62dc05118b6317a639c18b0105316e62d862898e300ac0414c6f86de18ae05985f70cb1188e31586228bff1a742ff4c6d806a0d9a629c10902b5107e28583a3083d0a6e14d8c4518be314c32d4c6b89be00d4634c39906cd319e27e836e98cb01141b74c6389722fda60cc3990a55194634f867d097510ee21d865080ef140c60c407580ea000403b468f80360d820c6c18d0d1d31862828bf697ff181c307464f97fe193a1d7c039075d317e28281e6875f0ebc1b44c07830a0a54603807498bb08a40f24c5b8c86197460a4c5980622c5a62bc1970109315619e84a102911a26344862898670a5413986371865083620e81428403083410082fc98a719b43134c51899a148a627c523189b2ef43404c4b845607925f7c39b17dd3126275841b17e1311e14d8c328d13190c344851e954f006400a8aa6988b14042148370988730bc022868700e617c633685f09883064461fc055010530f628982b780b20df215ac2b505d60ada61dc17902ee0024060807e8bef1a642fb4c39898a107a61bc009000e05ca61ac00702e930ce27c804d03cd0a361dc808485130a341718288978f01945e345c3892212da0bdc33b0b8505de0bd800d02ed30c618e848906a930be27b8522882f105c23d4c2d818e0042615c10d02e912fe25e84bf0a9530a63218688984f148c2e8c5d10d01309600f81d4984704340a34c21892e11ea326c45f08c60f8a320c2df0c9a190260fc29d0d6618d634d8634839b0ce40e641b7834206da60ec1a70342029a60dc1f900212fde0228bf698330a5c0f34c17865a0d3232ac5e90ba3174432a836e982b14141b74c1380a20dc2608c25d05f9303e0c88ab0981b0b9c17c8216981700e40a14c098a221322603c1e7180b2ea42f44431822610c42034c038a22015c0f84c0180e2186630c8bff8d3e17aa342c6850c5b1a643164bfd8a422fee0f28bf997521a02315c69d0c552fde1b78bf580e22fce32a869d0bd127561c98387113d24be4ea826f125d198e34d866297e30ec45f7c02f06d11a8e00286170d3a173a2f0c6a30bc22fae33884a897cb0c041a14be38c2e2ef634e865496570a5c3fd4b2380a601641f245538b5e154c23d4b2184de134c01181d69633013414a81e50c6f0b14311869d0c6d2c5e086814286ab0d542544b11833e0c840a681be95d70c6c5f24ae9860612141abc4ab06ab0d140e5c6750cee19220a4c1a3039505160a280090291021e1ab82e106a90216043800701092ac602a80848bab00e41b245d3800a17542e94aaf89562aa62de86398d5a19ba301c24d17790b1e34d860285570cec2e242a989c20d8a12ac4f30a4901a60208043008a00fc069806901c22f8c5548aaf15d22c8458b803d046a2fac5a181ed054a0aac1548b2b12ca258c0008255067e0c3416382fd0c7207fc2ea8b110c322aae26981d49553038c020803f15562bac1eb8aa8955703840718043007e00f45558b2315622c6411a8bed8a2e07c2555c043007e2aac01e85170c41107e21b837c882b105420f847a97d714340f84bd780022f5a5f4c25d05612f9e01c814697cb0c0c1a2468f821a05e22e2c5ad0b8918ee347863a97c72f8c14780e10086011401f803d155e2c8458b823503d92f8e0718043007e2f8c58c8aab87ae2aaa5f1c03d051e2f1a5f0c03b00211a5627383628bf72f7c29145dd8d3e17ea21dc5dd0d290f4e1e783d3087611ea483c907120a11ea5efcbdb0d052f76277803b06cd2f6e34f861897b30af43964621886e0e741be45df8bbe1882047c1a7011d08c6119823105f92f5e2688523179b2f041b0461587ae0f5412045e78c2a12ac2f386788c1b2f343064bd58a7a09025e9c66f09552f4628a81f28bcb11fc2f24bcf862a04da5e6c6af0cdd04c609f8131002104de2408136839b127c0d180cf0399170e2d6849d0a92170a5e5c51703e917f634785fc97931a7c3274bc78a2e07ca5e2c6070ce12f0e5d186708bc7178c3324bc18c9e1a7c34146338c661a6c35341b5836a1aa25dfc0910a6a2eea5dec30d06992eee0fb821c9773191c303c6a50c0d10b61ff842c976f09745dac1f706220bf20d6c19d03592ece5d1864697630c4c09a8348975f06dc0d98313028d2eb627583689757185c5d4c69d0c45192e2f3864a8cf7174433d84ba974f04340084ba5834607325d1c6a50d452e863228b9f8d5e18325cec6b50c2719dc30946ad8d5e1ab25cdc09104392e66185834c8c171ab435786448bcb0c540db41b58bca182a09bc1a1026e06d21a4c1a103690d1e1a482db068d2e5e0ce830103592e560cf8489063a06fa1e0c3c107c5) (ReplayFast.packedGroup 6 0xe145bf4da58152040a6d1c49d0b8136862c882b4848715e424c85c0847f090c176823e9b2f0c4c6cb4d9f8af20aaa6cec30b05a60d42353c05d03d9104620886a69b370ca424785bc9b330f0c0474d97826a06c26b8c1171ae115562aa840697ab02a45ea4d9585aa0d426c9c5c902f51046331841081730f0c05c4d91863e16ea66ec32b19b9363e18385630b6535e618a80a3036204a40998d6308c601e40088c1b1af203bc0474d8b8142362a6c6c1f7049e030c2a4833b0481362e04d8010817302e40474d8984ba0a1a6c3c56b02960ad26c2cbb30b6909de18382770b65360e31a86109b030c5423f8d629aff0b641a64d79814606c46bc821c9afb0cc42e4830d1af70b641a84d79842e04cc6bbc4e903b935d618485350b6935ce09a82869ae3156c14344c78982131a6b7c6a91adb190c25243538b920d4a6b5c32b059e0d426b3c3391acd18ce08d81ac84ef18cc13b414182820d226b4c5710b75359e05f8c3a9acb00b40414d63814606da263c4c70a75358619582c91731357e0a58d5d8ad60aca6adc00703e1356623f81b69aaf13746124caf874e32ba6aac03f01b601b25d3c05b174d354e28281e49aa330940708c009a9f00640708c011a6501a6039806900e9353627c8ce6998b102c6624d4b89de0ea46364ce380ba338a6a4c4f90a45351e04581e11a8b02c40a985d29a8700646a0c5eb17b62aaa1a5c34b05f934fe283852a9833138460c4d2389de348a68bc0371a2d324626e8c909a7b13bc01d8cfa9a7707c45db81f2850300dc276828103b910ae24283ff085534e601a836499870e5c6614d3781b62fda69ac017030e19b2699c4d3184934c6277803b06d534be0388c218be23082696c4f707160064695c4d3086534a623d810f080d349e26984f30bf63092335c015007e19aa692c437072e19fa13fc27f03b9348e01d8368886730a4038442f886610bc23d4d21845e329268fc39518d9347620e85d4984f13cc6134d1b89ba075268cc4e1075631b25d6c03917590f7e1ee83de989713fc6254d1789c609f613e81dc9a2b09c468a466189fe005406a86609a2b136c0eb4d1389fa00540718bf69a2309741594661845e01c460281e48463081c33084bd03ba09e40ff823105fa0a8c0f64bf383fe0bf2037c03f18ce2fcc0374d0f870e1482686c3b9005a3102685c04d052a079a684c4ed03b9340601383831a02075a679ccf30d05341e12e833305651a1612586850a4934161888bba9a0708a43f14d0197b61a0c6174c218d0e1492200c4011841177e32985df03ad33fe665861699fb01540404cfb83e607c45db81dc99f313bc0ee4cf7861a0d34176821c99eb00bc0404cf397b6075a678c49f029133be01783b3010133b61d0808099d7009c674c4d30a421a0c5ed81d499cf134c2914ce589f2328a648c02706c2075c2048c908c531414028822b0c51338e11c86ae99c300440b480d099bf0cd41594cdd859a0d32317c4a90c5e19c2315c04b18ce08b43154cdb821a2f9a66cc25d0505335e28a81f099ab11bc23c83e48847108c1b54cd3898614ea668c32f06a5333e19b82fc8a4f32045d48526999b1a04665cbbd1829313e27b836f09a2313a664cc1509a22ef43408c2e998f133c2914cc589b20d823e2c151029e1f12661c41d06d1001631d80048baf175c0594cc1805e17da65fc46b096d32f619a81c698b70a5462d4cbb84be045265cc029010132de02b8080996b14440f9801104c204522fbc4e106cd175e2fb85d6996708dc60145278d02149629384b90a4932c6340851c975b108c5d64caf80b219da656c4a1039d32ae4c4898b08f532a624f81c8994f137c2954bcd994613440128bcc990301246404ca589f20792651c4d10a413236287837c8cbb012c32e46298c523052621c4e706cd11a6234847107c930ee24a8ba4836711fc0d9465d982a141411486298cba18a40f24baf846e1abe28881f08d4b127c19e8ba48d3f17f4002469d82ea05e419a8699893e2e9233fc51706f919de285837c8ceb016c61d466d8716310a334c1a1175d199e27c8c8c80ef13e403b465f807e320232dc04318b90a6e028829a8383067c0e041af833a06ba0d5c19d0355070e0cf81c2837f067c0df41bd833e06f2321c6770ce917e632185f88be7190c2f945db8cda176a31fc66d0cb518be352862e85bf1a9416f445d8d5e1172318c6990cbd176634f85d88b9f1a742e744bb8cfe12ea22ec66708b918be334845c85bf18fc16f425b8c62096a2ecc62f04b500162ec80048baf175c00245cf8b9e00122edc5db0009319e0258c669873018c61c428d832e0a3262fc05118bd30560288c148c070cb4301462180c618822f2c1a10bc904560d281148ab316bc2ac45c18b5a17020d8c1a1036106ce0d081b2837306840dc41c9834607220e7c1a3039d071e0d181c697a30c242d9451380c22f42155c49d055510f6289843c979701945e54ca185e60bb41584ab181de2ac264fc15d002102d605a8010993b13e45fc81e68443015c11a81f08437086c17282209937118c1f44c9981de315a61ec3a5086a30f264bc45f08c60f9264ac4e718d92ede1998bb6992700bc0414c9184ce051a314c6430c51323e0ca802b190d0a7e14f82fc97f709541158bfa991b08ac5fe4c8b805e0ec46204c8989ee1742643c0570105)) (q (ReplayFast.packedGroup 6 0x228443e83c91131165626f82f508ea14c4264859f0b2a1562466c95907ee37e45018dd509be28a44638043119a306438780710bd22ea46258c7d11b52a9e0388c051895233651483f711a60e3c60c88cc945328a4501850b154d3066501850b18312a9e1bf8aa698cb010c63c8c4a954f329c6ea4a2992b20fdc6fc8a031baa137c5158c7d002a06940d38aa7002200dc632804300e217ac2f48bc91752312c4f2892d198a16745144aa7954e31964d18bf58792266a553c015008601c42f585e917b62ea4625898f1aae2792515c2f9034a0b9c0d3825494070fdc03482f9034a0b9c0d388d5140e0f2412a89de918b08ac3118c4a8d5f18b4125461581fa1b6a1fbc06912d20fdc2d188b287ef1abc1fb847908de185428583ec8c2b1abc1fb8dd509be231430a4935918e26b44cf8de911e123161cf852a8d5f3754357888b86fe220626f8cd30a551c3e00a801b11991abe1eb81a7034a0b9c17c821717c20fdc4ac895f12c6230400d804501c22fd44b883d712c613f4632463192be0e144b1461588f211bc1f645ed89fa2fda1fbcdd50a620b9c17c8217033713a429d406985f2069417381a700d2066c1fb8255086b0f5421a8391071636c221ac89d070622621fbc06905f2069417381a7078a09565f08216833701a40d281a7033609545f083c5878a0e441c989da878b22841c6889884ab066c0348959034e068c12a887d1156222c4508d3301ca186c3168dbf04962204111810701a109560d281a707220e4c1c58df913b6234c5538a0d162627d4699861b0c3e18b42f8824b0456268c6928011128200e46eb892483370be4173821700d2256417c81a505de069c5f08255115622641c1889d07ae2204120819a84ab069c0d28be112b20e441c589d707ae279417c82ef048223d40cdc22d0fcd01a64ac88870336303412a801501c20f140348db507ed01a61e2888712b2066c6068255034e06945f08011006e038417c82ef07ae185403485e90be22ea42ff8687073a17b4482803f0cbe26b428b867f0c42109421a45ed98fe20f411688f4886b241449689490cbe04240c089ad02b60a3c0fa442b807e010431088e880d30054034866b00e205fc0208de311d10fde0708015034e06945f081a313fe275c63f84d10d061a1c5e485f106c201a4038840902fe010c0208de7133e24f44908173030e372a1e2c88712b2066c606825501c20f141ec83d511f2022c01f866b0bd22ea42fa865f0166267c11186ae878b221c4ac819b181a09540708df684ab069c0d28be112b2233412a83c511b509560d381a517c2233400d84d109e631fc12a868111a22ef463243c580360f544688db51b9e37ba12ac95907aa236c6f884f301a6148463d8a2a833725644438dd5033637e412a88d31bea37ec1b688c509a6006451585eb0bda17c45e486310d0e148427984f511b6280c21a8c8d072e0f8446683f702020d841e2842b0e1d09564ac88871a4e24d46938dd509d231f44ac88871bf209546934dfd9bc624e2693c959110e37e46fb8d271bfa2542693c47908de119c23a8cab1a9e349c021803f13fe267c67188f8926b00546fc81a5034e2f8449a8db513ad24d600a83c913ea13dc0228dc284ab37f40d281a717c2004401b8e0113ca247412a80150d0e17c40348dd702fe378c49a4e01802a380c34385f11c020f240348dd702fe378c4a04e0398fe0f245064e01834a069c5f08011006e24941e4891c926b06940d3893512822f846ffc3c9127137f600a8d331a9e349c30f803f008217c4034817f1bc625241f088e8945728ac038817f008237f26fdcdf5034a069c2748be1002223340098037117237ec5158dd702fe37f66f188bc9bf717ac2f88bc90d0e331463f8ca311be236c27a84f90a62238c4638551181137d60d281a711a237d427b804517c2233400d8dc39b86328a6fcc0e701c2234a6fbc0151b6937d646288d11a5b01146964df380e201144b14df187ae0e744ac86e31bdf036c07088b69bdb11e423783e29bd701443334de98116035c3154c6f809631ba6d8c3d513ad28ae6d88de89407238c4ca8d4f1a4e011401f8a2b14060f844844de980ea01a407388d286e301141b84de7834a068401b81429bcb14c46044de3834a068c21b81749bc313d42914ddf89ce0ea41b34ddd89be0ed42954ddb834a069c0084dd98a0e142c1f142978a1a14aa0c9c2970fd505f60d282ef05ea068c0ba817d03260ac26ebc041030201b26eac2e705f208726e9c963070625a26e8c383185d373e07383d911a5373602284cd071613dc2194dcb854a272a6e4c39307c227e2327c64f00e1371e1528c369b8b0f5c5064983834a068c0bf81870302260c49a82a502e5370e63d80709b8312246d34c53884a0a3c020818118a536fe11680d7049536f621a82b298ef31dc0f24dbb9b7608b411489ac9b7711e4237846708ea23c411589069b7330140384db7863a0d0a6dac4f717ed36ce5ed86830a3d36c60398d55008a22dc1eb88d0837b053c0de4d3d8a2e019469e45338b6214cc23d416f82d605bc0084daf866a126c0b8814890d71214243886a9b5b0cd40b181c682cb126c0b281c89b57126c0b281489b530cd40b681c69b4f0704642c60d09512dfe3568b9f0652366c0e0853d01520fb25bcc497190a0fb23e8c48709121f42545cb791516) (q (ReplayFast.packedGroup 6 0x194c6f1890e8ca723544c145f38346261c48e84d313ca13cc29086830d0e2f6c2f88b2100ea375c4e3817f1b8e24e22a8c0350ba200cc018896d0be6261c48e88f509a600fc03885eb0be22f6c34381d70a4209d427a84f313d227b42a889e48be700d42e88033006225b42f986530bd617c45ed8687155631fc651891509ea3314464465380e200fc47645f38346194c5e485f30d0601c403a8ca3007e01040bf84f511d224241568c3691ab047c0eb48c9931e26544c885518a6215442728c088ba3039c06e89b511e60f844e284f319461744341462b86de001c11c862b01a6039c06e83f711e518ae1b780070a4e08e4315807100ea010c020817f1bc624da315c10106de00cc01880350a4e08e42f886870c5623240218d4c919317c434385eb179225b44cd8375123214c42878cc5194626bc27a84e513621544264462b930e33944bf436f847230042938101183a034c1b78aab0c3e17c4038804312a90dbe60e80d312da0854600898112fe010c4628071131e17a45d4865f06dd149e11c810112da0004009801911923004073821512fe231446f852706df0f8446a429b842a261a11cc10112da0a6c1b782390026006c00c8017042a261c48a84e7083a0daa11cc1a1034e08e431580d3014d18ae31582391b6a25b44fa8c1d01da23e410a803f1312238e6a080708c57039c31585eb1be518ae073896d08f211bc233847517b608545558db5195508e60198007014208e45ed8aab12a108e611c86570cca258a11cc1a703460114021803f133e23e411c80d086df25b44dc804506de232403885eb0ba32f6c4b68215155626021b7c0450342069c069836f0026029a1b7c0d30342069c1b780a6853704042e8829a86df13dc019836f13011746069862b008a13dc2e88c1d002600cc4c7836f95562f8c1b745d189ee174460e8013006a00cc67489868ba313dc02285d118fd18ae4ff8c1d1b96004c01989d7131231fc2c7cbdf15550a6e08081a50342068c14d858f0c5636d44ff84f311c631fc26886830d0e2f242f8836100e201d4204803d008205fc49e8173054a272c0c38c591241238e4b681a5034e275c01a801111c600f469548ef842a2c4a315c96d034a069c00980030032237c471862b11aa017400848e388f211bc2338475042a32aa46fc215131d235610a88ee8b1f04044b688c912810a6e080896d053613e42c789b917ee232600c82151301163e14d897109f2010c5fd429b820225b44cf8d2d042a25fa080c96d00d227c4003803d020223fc02e88e313be0a6c463899f135a00546898071134617c43438ddf06e90a6e03488ff00ba238c4b6810113be235402d803d13e213e44d380151192234445e829b11b637ac60384cf1196163c46f49a789f201a401e89f100e217a45d48ca5134e08ac5fb89b8934f13e44f88bf713fd2356034803d13e226fc46a89a71432005455349df80d2001c6068a0713be27e2503c38b17d9238e47f83d900d223fc02e810113e2238c50389f911aa269c00a8c60940f040447f88e312da14c44f88a0709ee2fdc38784e70a75281e0808069007a27c469748e3999a281c1c589f48537235445e88c711c60e2c14d4d2f93f223444fa8015072634ba5f6c37f07222f744eb49df93be0e2450349df87160e146ef89de978723bc633898e92832fb44dc89bf138a13cc5fb48ff93e2019c07e86e88203040460648d3872a310a460c9bf072226d2371c4ff18960794330c22f11e50dd64d389ad18fe266a058c8fd1282234c4d18375002a022c11480b086eb19ac460410180d2017c4f8806706ea26fc33089bb07d20e4c0804661919201a402f88f300ca265c01e86e30cc20f544e246e386fe0e445ee89b48c2b2f0c2da437580d2017c03289f100ce185447f8dbb1bce040602f837507aa04043714de79b760e4c1ea89a3045223f230ac2ef00d2017c17c8065047627c403386149bab0dfc5ee4935926a265a2b2c2cb05ae05da106c039041910ee21d8564846b08d41f64dd381d203bc0344dcf80a63352591c47908de2c8c034427f89da09fa602c5a9050d02c605885e883c308a40c282951aaa30140f046198c322c826e5c0351839372617c82e70342069c05380330431370e1c2836e997303dc65c4c01834a069c032801082a713740138c0103a902c62fa8ba903c202c40a985ce9a9b0e4c27c8d2a9a4f123c0e04ccd8712372263cc3c51b86276a631c3090b69252e0ac8571129530665d0834297db26fc1c589b8945701945f6420d834a068410643e988f211bc1f44a298712344a509c4df1a7d280e15782950fbd1a7e34f812693e301a44ac88c101ae03844768053110d274e273802f075a0d9a4c6cdd312bd24b669986af8d5e186a0b3c2d102ce2332034c2f905ce01a410b48ff91fe08a44d348b392fe08a4477487d999a3532034c069034e0694016801087ef0be417781a7034603441f0823c84ab0db46f640699baa256403483f704aa21f426f8c7d1bd922964c789d31a2e24b243ec8d5114a281c4fc8df9008a0e2400a81a5034e0f244ef8be1131a318c6a8425580d225a46ea82550b3f137c63e42558b4628ac12a83f7116627c41c78a1284ab0e8c1fb8a2b0b3e0fdc237847907d209544ac8df910f923362bf82b290fb2fb406186e284ab23341fb82f9034a0b9c0d382550b3f) (ReplayFast.packedGroup 6 0xa642dd44df8672033c0e744b9890e12a223cc0a31b2d11d60a68b9488df15ec1594467890a12a20b8c171197910d6045801d0d3d10ae246814f037d108e06080fe87ef127c1f4c0c117490f1625483b58c7216ea1d5c4a1067a17021d3c1cb09550e8e18481ae873f02540d74375867a32b21b7c4e51bc90d6600c84d30cd90a6e0218ca4852f0e8465c425597922f6c64842398072108a0ebc3a7198105f602a810d031605e2076c27503ad02c6031843702f901b614a8c9c80d3137401380ec802708e40098059047a376a009c013110e08f403680b104aa01a423c846f07ca030c60e4255834611e423781a707ca374c06840b19b9e01b611e80b100da25b417c82ef13a60954034805700a608ec14d829712b10a6e02988ec852f015c4c68d0312a902c611c83b7016208f6003802900d102c65918c1d08f211bc05840ed998a09d42ef40b181d20f92036c01300da0ee4443406d92da137c14b896d09be34fc4b6801305f211bc17782f508ea08f4076806d0472014c02a8dbb194e14242d485c5056210fc058425581ee307211cc013110d04660138d1a80db004c4b680ed00d232546ed802906de01b2076c47908de224c1ac847908de014c1f640b183461e7c3f487e512961f7a036c89d114222ac44c888f070218a2009c96d00da02c41bf84df1a7e04646f6896d002602c408c806d06ea18c2058c959002625b403681a5034e02c41ba823901da30041cf83d707aa004401e806304aa307406982150789095617782f9047636ec17a89f100e217ac2f48ba90bea095437188c711e224dc4d983b50b4a0abc416425588f211bc233847511b626b44838d47129102c605880ed81da258a058c013034e069400880b100da25b463580131802256417c82ef007a017c11d8255042a0a6a12ac50b09be095214dc3f70536263c0a989e4853723144bf8153133502c6058895901da01a44f8803d12da01b426f88d1002a01c42f48ba919aa01744cf8c4b18fa27fa058c01312b203b403489f1016200f44b6806d09be142c600806300be31a438783ab0536231c45e88b703c2232a14dcbf507460a6c6ff43ab92da16541f443a38792271a14dc1e1079223d2058c03d13ea3004031805f01610956298854b07461322076c06d04aa03b400a801711720ebc387425581da00644a8821512d908e600c801b06ea0a6c38740ed808a004c036896d075608e412a8375183a03b4069821500e217a45de8bc302a623d463389e484ab08e412a43f781ce18aa1e2c95f02a625421d5c96d00da167c1d543b5811635121d5c04513e201c42f7863b0bd22ef45d485eb00d22564009896d00da137c23c82f908de0bbc2338475075609041da850d00c22fdc25c84fd11b6241c4a48d5101162f0c2e981dd021207bc13388a5051e061416243b586da24d46dd8d52875701144f880710bd22ea4034805d12e2312c4aa43a388de0bbc17a84750aea17042cc855886eb0eac621401392b225b40368119002608e423c846f07c614346ee423992da167c036401386ea04644b6806d0b3e001c03480351336267c1c28013135a08e427e8d3711e10dd608c896d00da222c2cf81df0026001c11c837511f218a448243758086036c03885e917522ef46258c1513fd0dbe1da888086b30fb411cc2f905de08f403481a7034637b407680d0823301b44b6850b0746329a080c6170bfe056a036c06712da0be40d082ef020208e41bf8c95118225a41c58391078a275c1ac8007002600c40198435123a261c4f283d70482134c47a803f01b608b43bf836f00da31942f585e913362f6c2ff85170cfe2f2c0eb8621084a0a3c08c815b12710dbe0bf81811bf90d664b68c01183a266c076821509f223d44c3865b00322eac555423992d204044b6823906de0d6400d80190536149c477435986de08e4080835906ea197c1b68c01006a36c44ed4375820208e41b7835906ea300401a80310066276c4da85f301b60f5c47a4375820208e41b78359085625b40d281a706ea2f842938b13141a26ec4d184d30aa10dd64cd83f7008626d447a80db06ea01c2293c4e71a3d0dd64da8dbb06e910ae4b68007007a019402f8c1d0ca6085406988d311c6261a1acc36f047204044b683590856149c003803d00be194c1ea8c1d01a608540388153130222cc1ba46539376194c4d1452788560dbc11c85270cbf0f544d1804311aa0f541f0865391fa036c6dc865e8a4f10ac268835906de08e408082f905de08f42938997137627141ce83d70cc21f8a293c3f71b76149c01f83750ba3036c03843758bd217c45d48687194a0dd2293c8f10a4e1546021866687ef019c05483f70a4e034c07684f31346010c63c442b86de08e40808c01006217444ac80db085624941eb88e68857232460080330a2e019426880db0a4e154427986830d0e2f345ed85f10ca601cc21583d711bd23261f083d5137618ae06d88fc8ba308e46008101006200cc26888c906de17442f58bdb0c560f5446fcaab162523561ea89ba8c570be4177862b048228aa315c0a90aa11746600803100661344464851700e200fc21583e10aa331fc293442b807e10ac47e452788f211bc23384751b8a241a1b7c2390202149c1b78035006200cc31585d10aa20f842f984d10a4a232600386830d0e2f245ed85f106c201c403a804102fe)))) (q (q (ReplayFast.packedGroup 6 0x3382604c0c102092aa62438aa90951301e21b8be297f70a145d6828297eb121c24487ae8c2b185425447d9890e122424287d897e702b44f44be5863a10aa179c60707460244188821d05e615425cdc55107460bcc5cd46ef863a2f92367c6ef0d9d2fb6415883b124a20da464c0ad11912f8e031837c9537145c2644a2f891218143038b9f0ce2070406f84aa8aaf155c5178a3101c22a6a5f0c48706ad2f561808356978712f41be4bbf9ada1ad21dac3b509552ed624384b9063e2aa24aac9550dc12a861e68aa097670c2c60b4881834622025d0c301035d261e1818986973b011432d46a78d4e335c688428997ba0d8c2ea84eb05112c8e5918364812b1e4c04a8706878b121c1e24b23862604f401a81b08b070c4c2c188bd050d2ab61818db6954f052c44e4a9d864a22723f0c3250fc11bbe375882d0ddd2a0e3be839f0dd9228627388a0945f036c06b8a2e94a7056444e4a1980b228360168080913b122464281be84f709ec44e4a078b5a0974667406d809a01b2095c139025603324ffc37d098a101a49ec05b00ba24f24fcc6cd0f4a27d6124879e93e3122418e860d895618340e049e9864a37024f2c489063a369a4aac2c10dbd236e3568b9f03ee093c19988da8c2312042ef4165818205921f4c33507ed0eae06086a4854f0c243038ba3074616d404889e4831b06344f44265893e0cbc1f4417386421842068c0d102e508060528133036106361d5830f12aa0cf42508149054e24e40d085ad04ca08040d882430319155e54e8a5301aa2ab2068c00f001a0342132c1110aae099214ec25906420a7209fc481062a029409f49ed865e35ea4b1c32f19e10d3e195834e92130c0c2da4635819a258c00846118c2218d448449e9861e3342484c259057e24224f2c535043526be126832d061a26ba4efc45f1935276e1d0807e93af1adc2de49cb973e1ab446d42778ac6047c13b41b5934606d46c746b786121ada4e3c2c312d218aa35bc6b10d6e222e4d6888a869f0b3c1a749c5865e35fa4dcc151137109165cf86ad119a366c054853d048923ce19b88f2937f142c26445c18b9217024ddc3370af617246d149ad861226b24dcc3230ae2307c28449b189d226c24dac1e9047526ce27181dc936300b40ee49af83ee266c358860f11b526b63038ba3035a269e1398bd093470c1409181ac933f0c641a1499b8612181c5d1899a91b70ca446d482d864220b24cdc3a3177e16d24cbc03b19f10a760ac848d053a360c0df4033806600c41414143800e050a4cac287006e0a124c8c48f065206fa272c32909c9263e0148cb6919b0ca46934547829623320fec1fd1b3115162a28547099126360b68169002125664ac8061047525664ac824091c7123c1948b9f0d5a238a4c4c56b087d23c624f88f0910309744404987863e0d120b9c05b02e5260e2e48d9c93032ecc5e8497f865e2e924b8ca2b07cd25a65dc834292c70584654495f860204740d649598a8e07cc11d4955865e0d424a8c5110a9511ae235894b813a023a4a4c309073d239e194848f11ce366a4a0c383150515261848548927b097415749398292016c5d24937862204f405281b0926b00a403f4925891a0ca4284815911cd23be24f814911de2e92490c31103b204f4141491d84ba15ec158491980aa05e248ac029042d243e02b81f29213053414e4907879616d2482c5351b911f8e12e8567176e16bc3f148ff86320b041a148fd899a147a12fc17904be043414148f984be0a1247ac3030b6523ce2c285c491e30bac12f80cd17491f8e12e8bb7066616c43f148ef82ba0332476c301073d23a61b983e691cf2e740df48e38ab2357c0df48df8c8e0d1246dcd9b17aa349a46ac1b5074515265d18607074616d404885351a09033e2a480ce83f716c40fd82fc8acf0c440ed85670509234e0b08c9e91a3014c04048cb917206b2066c0cd1859232619281c09183069412f8bb481970c2446081ac818b032c06248c783b204e414448c1836a2f4245ec12f027a004245ccbb9068922de5d0834491672e840e048ab83b60a0a289c0910745137e288806103e10b9617982e5050903160628010887710ec2f540cf867622640fb80cf09be144c122458384be00422c0c5830b01229660c8b1086832e841a04279862209e45f948a1806a0daa44ec27905f92266250833d0b89224e1248aea8b0316042644131890204c2447c57b0555222e325834291030cd417e414186260502416c159091a06fa3f1c4c90aee07ac15845778aee15f4264470f84ba337a371c4791af11a7e1c08c8883c3010c0f0467f89f23142336c387184d198626e8d008cbf13dc687465b8706313a329c4eb06c518ee242842c89b7133c6f040ed89b603b231cc0451b8506f624681bc8c67005c6eb4631862635ca315c3050c6518860218d208beb012462e45f3830630ca2acc48f0ab114261918508852f016414b45ef80c6378a2f5c0251989177e18a8d62828312040a045d38072330a2d2c0631a49167e0278c448b330cbc61d44fd89fa08b42968542826f0c3c09b44df893e137a11cc4eb047116561d98cc08aeb019433f41b9865e36aa098c349036e0234098413f827e06e22acc3290b7515461848607174606b46b88bd08a630474293c309035914262458d688927124c19b85c089cb123c5cf86ad037e) (ReplayFast.packedGroup 6 0x11cc4f08a1b0b4e274421381c3128a10fc1598856884f2744280856b05e20bdc453801b084e26a41588b2a884f109c45343cd8a461a045de83cc899726744e4807780a201da21dc1250b5a12d42e685a708b2111c228843b05d2119440f87371036205c6228777041206da213cce304fa240469b89c0879b01542cf8665008a012c44181c311d509f62d885ad046e25420e1c02d076e3102092c05b0a0214a402a8a21145a27cc268851d0d022ef41ec866500962432079c5b1033502de01b827c80b70db4294805b097a0dc405b856b0a7a146428080550b6227cc268851d0d022ef42cf894f0a76018451383cd11ca04945ce88b4816f0dc428083ef00aa11b42d684b50b3617342d38c73016e10ec28e8681177a167c633842710e621d42db84a50cde2e7c0e187d312fe03cc1fe44278a0231cc28e868107de111c28085ad1046207c40d85b7094a109c2b6866f0cf614b4297887b08b910ee17482f106990dc6294896a816f0ba417880b680b7016c2d785b109910d8607d808480b714a427684e90996140402a82e908ca0dc450b89e3144a1474341868117922ef4651859f18ce24ac4a38903006e063c086805b0022023446c802106c210240db8b1686e301541b8844710250dc629684ed099614042b5852900aa0dc450e854d1442169c4e8843b006e15a432886568ad315ac17882f70b3e319c4a2890100b6063c0868c2b02f203140f882b086e314b428085ad0a3a1a045de867b0a9a0dc42b6882286e321c41b883b7115d14a614b84e30b6216bc29484c8852f204c02ac63700aa265c1bf8d23075e15a202ac055052e2594444838512c115a617482f70ad2301231bc63712d51a9e64d889f0706226a31bc29700aa0a564b2838b111102de105834c80f32754451838b13ed015614b837f05f60ba401680b70c6e26cc4cb81dd1a1213a435389fb1402277402a808501ee2f0202ac05718fe015449f89a100a623ec23682f105ee05fc03c8197032a273414a89228d4f18dc4cb802d136602dc029805500ae0a5c1bf86a70dbe22b407b808512c20bc417d823b0706270448089a90452065c46246df852e18dc4cb802d13661a9c68480b700a6015402b80fb0dbe0e0c4b546df86fe02140bf846d05e20bdc4f0899d11ee24ec4f58c7f18ae06544e4891f052b09cc14a4637816e014c236829708ee18dc1f246a793ba1a9a31bc29706fe0bec1748637010a03dc07d89650dbe0e0c4b089d304391b7e14b80b700a611b42d884770b5e22544b54637816e014c23682970b6211dc2d786370dbe27ec44ac4e31286132236fc0b700aa0a5c49f80571342014c47d807902fe099c23682f105ee31fc14a819713990a560e782bb052a0abc36f87a3015a2c6231bc0b702fe099c02a8057112a0e0c4de82bb140618dc17482f7134a24ea501c2e905ee26744d2c195134918de14a8636937b0ba417b8197032a27244d2cc49050d0fb6236847707d9225605b805308da0a5c23b889512d6250e28383ec918b25144d482f105ee280c4e848958b6216bc0ed84c8912327ec353c9e10702282205bc37f005a020c17482f7016e22444cb40b786fe00b40408895001e362c016837f01060a5c23b82fb010222544a1819718e231044ee80d30b6216bc17482f105ee023c07780b7115a1a9c45584c9118a25841c08964918b28244de89a5190a141c4628a0e928732e4078808e912b00b41bf82f708e6225400848ad85f60ba40ee84e9043922566208c7102290a5e14b8dd512c122466248942852f16c42d7829709920dec2d785b1052e132428784f108722a6c1c6839109a20dfc61088a3112222b41eb8883045e012463b8895194b1a246404c77841622a42968c7698430bec17b8473005a28646208c71022a00444e7cd8b0171250e6388197050d0a5e54d838d07220dfc17882f709da0a5c4518a11005a01640418c4118e2065c4a189271252273c2f989a4852f13a444482fb05d2286414b8bc181f6087254dc96b143f138c4df4929978e36f42ba45eb978217aa28acc2100e910ee50e89e1143e24a42a6843a887316c42d78a9a855b10e42d785ad0a2a0ab42c44ca3870617aa64fc63f0cc931ee2908c7b183d26fe2d885af137d005600a80e300e132261c580431911326e1c5839113b13246267851e93bb27741c3838d13b127764fb838313b932164d2805113ed19d61d28437032219d263fc4f709f2268263cc9fb13c20e144534c7389a2133c4f54c6b8a0a17d45d5811897fb01241148bfc941b015c506442f896210ba634c4d11ba1317e18781b0887709cc21d4bfd89f22ff262ec4b90396267a62cc31d09120d5a628c649189f190c2544983867a260a622c11d0a4e30ee5e284668b830cc42e04495892a0cbc0a44125876e32e2012c183021200940924c3780aa00ac63946378c6e317a619c37f06cd30b6029807e984f00640384c1f808601c2609c5051825232e18188ca977f121c5df8d908e130fd41f88708983b121c1da4143801a050a60bc8130e6e01ac3744c1586560b3c1a64321829a0c8444e4bff8a4e2ffc0df442b8c562ffc21549b984b226e22b1c1cb095910466c785630821070e19481c2931f0c9c1e243478c960d1a48ec2cb123907f607a898e81db008c07640c9819207f217cc2f9002614d4173821c96ff123c5bf4c0d80b6)) (q (ReplayFast.packedGroup 6 0x226c03c82f705e20ac402a82e90b360a144ab895312ba25e413881928387121c30a407980f208d444d88bf05e20bdc0e18057196609541f681911561070e44d81f5052a25f413a88bf0b3609cc1ac82ad03850d6602a82f705d20a0c0cc89330e9222240c08912838701540e189cd1316280450289231176136a0e1c8ad00aa30bc341868117b62ef40e1888d112e2c8444241f592fa226c02a82e905ee323c0fa82fb8b360a120fac97d113609d411a81f50b3622fc02a896512a62584138866083eb22fc17882f7007210741b484bd05f62f9c006810d03ea164415942fb80aa05fc4b2895306b2222214ac235113609d445f851b05f60a5417882f700ae09540c88c8b06c2224217dc2fb00ae25f444d8275117e146c23684b508ae324c448446d85d2226c178834d12fa16b42e642fb92fa226c13a88bf0a36015417482f7118a18da11ac89b117e11dc2368079046e08d203cc97d113622fc17482f10b5a0d3417d85cd00aa0bdc174889b12fa166c1428275096a115c222844d00f21ccc408880f0cb61fba467c3ff082123162cd8285118a347413948c584ea0a543f742fb85e2226c174834d12fa015c17d48c385d206aa17dc05505f60ba42d685cd08ae245404148c1805e0d9245fc2f705e2145c603892884ab335c15981ec831704340c5802b04a922ee5ef8b20916b36cc59048b1857a267a44fc89f04e309c44ae427592d6168c4be427184e225d2139c05504ea26144c98273122d09d6497827104ea246a457c043184d03d607a8c56915b015426984cf132522464ee8890914f13dc67348a381ce34b244fc05512a5226e2d3897c912b03dc49a488381ae24b243fc31d060206bc3038a2f11bd00ce19981f704ba2edc46081a705f200cc008893d136921ee1bb8b7890e72b9452a818115810e861d0837089d313a46f2400398de000c5fb4871801230d242bc0bf1b5920561fa8562839712e40e584268ff707dc12782408fe30bfc16183428f8b2794618822d1551109e18084268d3f0cac34f46df85922fa2353cb1b16ba08bc55946a58146085a351c48709b11a7e1648d108d27168c5b0468f93962f4a342c30f19b906ae17d81aa8cc70e1c1c98a788cb70ffc08f8410859b0b34301434186822f92280c5010c5519461e483c715450d462cb83508c9f0c6c1a24219966e2a845a641ab80aa086208bc117012206aa31bc6a718f11826187834c8bf302fc35245eb8cde12a2056c489015a0c9430645e7860231622dbc30318b116c61c58a7a8b3f179c5f2458d83960d0a2b4c4a7178a18aa294c05519f511be12e833708dd14761c28a5c8a332ee40d6450d860623fa157c25d05920cac1574507865e3652280cbc5095913b63388ba31b1d138e19b891c89b30fd425544d785a62eca059c6930bf202ca265c4d703a9132622f834888e713cc47e443b98b62cca21cc3911281103e3048663081d109e18f834288170f2c59d43cd86120ee63038ba3120e0e8a151c8d518c50a7e151829e8743047c08d877086e31fc43b4811d0e590a5e08486a284fb00ec02a8c011a7904ee20e8d3081e70e6c5ee405580aa0a5c2288d3080b713e40738c7a80ab04ec02d8055143e276407983c713f9015602d896504fa0dc402a83a112de04ec2d885af042a13a4264850f079223721d0c5b10b5e278c4f384e90a1e132202ac13b00aa0e844f1821509d2082c4678439136e2674072822b0d090e8609d83c912de0854461437184fa04ec50b89e1042a0f2446b427d92c20f1c09dc967027609f214dc22b053509f602d896483370e8407d8a18827701541ce881280fb012c332405b92c204ec1e3807d00b6138a03ec13b00b601f41e38a0880fb04ec1e384f700fa016c02a827c8277016c2d8813b0336282a13ecbcd081628442cd8a14827704ec1e480f30876285a09dc07d027601541e48c690bd60ee209dc59b0792289c10a88e480fb132c1e484cb06e201f41e3813b0812015413e821511ae13dc5eb842684fb09f450b43b9944a0854470413b88120a0401b836d136604ec1e383b9079a13b410a84d914490ee668b805508da0bc42d682f708e60ee4686881518e21ccc2c9843f00a60acc40881cf0ff61f142b8894c89db01541e68215041222a44e1804500361a3c073864e89c7168c50a407d80fa132e02d896680fb0dc42d883c7079201f4271853b0877138c02a85b10b5e236410489c30992143428389ab0c52288a1e6c4e30b6214ec46c407d87920f1c03e83cd0876235c43f80450d3e31a21e6cc37079901f61e383c9006e016c1b683bb032a01f458b83cd887622fc027842680fb0f241e38037079a01f401e8427087708544b744278cb6235a1e6c4650bbd0dc602d892706e20f2445d4371842a0f1c495427d89ee2f5c32d4077851e10940be405b80ee0dc426784f700aa148c3408bbd00b6070e022866480b70a5c02d83b71169016e14b83b706e2016c2c889ef173a22c203bc97500b601da092c045002e061c03940778b1a25e202dc50100aa016c092842700ee279c2cd85a718e6132c67183cc80ef04942d384270876049402d805505d20bc42d681c312e612d42e6834d04fa01dc4cc8897191231a203bc4d100ee255a0e1c56b05e20bdc0e182b312ba01540e187fb053224ca213c43b024a016c2b5852906da015423682f105ee) (q (ReplayFast.packedGroup 6 0x2d72026c069156601dc532801f168e13fc1158c4b03c60134147867515e1062e00f815387ae2d1a034c01f168e01dc532805900d22a94014815301a6037c6768b4e82a708a4357811880d3012400f8b471aae185c5d483c9189601a203bc01f168e00640c58b3d02a60e3c5a783d700ee2aca0a9c18b167a0064021801f168e01dc55983d7169e039c0a9406980d22d720c5c043003e2d1c0c58b5509f207446258c8116ba0f8455941d1803218945d48bdb03ce34cc265837f154a32545ac418b803e2d1c1cc84e10a16010c0c58ab307ae0f845a78b5d01ce312c31385d3180e17c4566863315e1062e00f8b470732142c00c8c0715e207842d48b3280ef007c5a381190086185c30f8ba90be2312c1568b5d071e01a61ea8b4e80a30f545ae401f8426007c1bf805114ca00641c48385169e2cf468c84e1075e2a9456680e10b52299459981871a7e31945ae4051803e084c282805100d22cf40138381169e01dc1468b3303a218945ed8d150315074662585f516ba0f6455940698b2a084a00fc213048e07440ea8a65003e2d3c0348b3d13a6346410d406984260754532801f169e01dc1b680690421075600c8241169e075455280e118c1090600c823b81ce31820eac0190426346459e84dd1996185c0ea421396aa21f45aa850506fe0e2c1c3838314ca2d3c59e8077042600bc0408d3300a6185c5598ba90be9084e5aa8aa510fa0dfc1c5838314ca2cf403b80290102178469c8481062a10741a441e789a632c2078cc811565007e00f887d16a9007e32e8ab300a6007c5528ccb01d2185c08c8cef1679007e3148b5d07922cf41d98cff003e132c5098b5880ef141407b80f1154a2acc00f85f518d6189459e8bdb0b2a2aac5aa406980ee2b34034818b8b3a2d7a03bc50500a2062c312865703ce01dc6094211968e0a3421d8af0835701640bcc39b0101059e27980e7072617b42198b470082320c578415f8392071c22f8358825b00240038178800b0ccc12781f7047607a415182410ff606ac45b853d025a0be417e830d000a359c0b8815f1b5a084416282130e621cb40b38734858b1db45da87748427084c3f68bb50fe5084e21a862b101230ec40342118fee1de4410881d039f1ce461d862a82cf0c7c24389d682bf17e4002c333049e07dc11d81e9116e0a8c09682f905fa0c3412087fb035614f400287a50fda1db46c6880d11ce20340af87310652123c0a582b30ad616fc35886071346114c402415f8652123c08d842b17fe151c403400582be363418e8333049e07dc11d81e9116e0a8c12087fb035614f400287690ef2239c471814b0c8a0acc3f8856b0e26081422b8774800b093c19981f704761fec0f488b70a7a059c18e828f11ce366c47186b50d6e181432286130746149c21388cd0116042400e8183058a011c00241678666093c0fb823b0ff606ac3fb81b510320c7410984530e71057e199824f03ee08ec0f482a304821fec0d5875d049e07dc3d08333047607a445b87fb0a7a36343d7831f086a1adc39185bd02ce122c3d5412d8666093c0fb823b03d222dc1518d8b034a0bf418682110142026c12087fb035614f409687ad131a0dd415981cf0ad6120c3bb82a70d6216e4411412d90160c740f487770fea06d410988170e6e04b4201815f19690a8e17483330b5e124c048824f11861fec0fb823b06de14d402a86a50356227c1518768916f0ccc171826104c6362c24941ab862206aa046c055011922ce02a8d3c8a0f0c2c2834439871a10e236fc2bf137113d600484f48b8f0cac36f446f859611ba03ec38700f90bde2e382f684f3015413c47e385961f8a118c055046122b60a08b2284f7015413d424386621724121458d8b1a12a23f0c31d0fc10cee19d82fc8d4b0c54352489b919a08b46cd489786fa0f9a1a2c04d18962d746238b5281b30c0418e84890bce0d1406c88b291230c7c5f0439f860a0e7a446c41308610a2e14585a105050b7629a890884ef1aac16e827684b3096413b488993020d0a442c30112d2257a408c6ad0c7a089c2de480f8912232210fc53b043d1fbe18a83488d571aac6c747338e661fbc56d838f15a91fbe1c2838915ad1cce51c8a37070228ea355c6ab0c961fc214ec2bd0539090619981f70482068418a82fd04c2098c23b8661813a029400846378c6e292457b8187157918de31b8a3b030a2b4231bc183030229c230ac0c5048106ae12e80330b5e01540d5836f050917860058007014d176660c81be8ba30c7412488b7119116661168ab48b07053c44e4543818232a228dc339017e071a24ac30f08fe356424a83488a33127c098cba5127204c228ac48517d513d6007800d0b05125624a80310b3113a61818d850689136e24385e11b1d11de0fb8476892707dc3fd824f08ef08ec5dd84e9042d02ce059854288db0c0428c8426886b0c7c109c2ff138d081618f83c4811b081410982fc806302340188ba687db2e941acc2e1036d0bde2bd8492855b00fc2e840dd969e2acc06e8a648217042c14885d90c02056a14fc527086a0e8a0f7c511046e0a7c0f7429589f2010c2698019052a079c1568073057e33cc6a442ad89a630a214ac4f909a62fe213acd43115d09ce07888d084e300bc1cd836684ab03745fb423581ce14520fac4f51921064e20e818f19b501e64be859112fa) (ReplayFast.packedGroup 6 0x13dc00b8b150032338c5598077009f0ea45a7403f8276000201ec5f104721a1c6638b5e807700ec5d78b5c8077007c5a38023808a005c000841d07522d3c3368a29099a2a944508b58803f0e5c00bcd1d0001000e27780b68003007c5a3800300462bc4027803b002e2ccc0008b250d262d54566803d16be34d42f98a65163600bc6598cb716ba03ec3368b4e807b000c00f8b47002e2ccc3498b55159a312420d8a651a460e2c09286191629000e00f8b47002e2ccc3498b55159a0dfc1d88a65008a000a011c02300771a4c5aa84d3099e2c5406f8b5e8047007c5a3801716661a4c5aa8acd1a6a322c532401f872e038c00f801716661a4c5aa8acd09a622d200fc01716660004592869316aa2b344bb84f709f213cc5a38b1b16ba0e5c45985a50aea32cc11b8b1515e210945328bcb164201040c08109051e040200bc001164a1a4c5aa801709ee007c5a3401780022c943498b55159a25dc4bc8023163600fc532803d002e2c5401d8207116608c41048b4700ba018455281ff07162acc57881ef01aa0604037403f805e0ec40cb8c86807b00f42d08b5e807b0004592802316361a4c5aa8acd01da185c2ff803d00ca0dfc1c58b4719062f1c2ba8c5315e100f656680ed17b61a0c3498ce716a9008e566803f162a01a40118a65008600f401a8aa50b422d7c07686170c3e17c400a866b169e2acc6658152807b00fc58a869316aa01a42698acd007a2d7c2fd80ec807b13ac20d836a80472b340118001164a00bc1d88c491932065c645808301ea2d7c5598af1007a2a94076808b052d01a601f8b1500022c943498b5500d20196532802f00c901a63498b5500860e2c1c98b47169e1a4c5aa8acd0046077c5558617175207941ea83d70d4d00fe6ea803e80cb0dfc0cb808306c201645a78387168d00fe0008b25007613bc4bb81dd04f20824552827f16be1a4c5aa8acd007e29941d88812807f133c021801d0a4632743408687051e2ea42f881e500e601c4335822302fe06040698ab315e20714068401f89f213cc58d8b5d00ca2eba001c6550249000601f8b47003e000c58a803b00022acc3498b55076209cc5a783870d262d5400f8c4916be133c01f8b4709ee14840018b1509de007c5f8840907620004559805300762b3434185dd03ba020c0408c8b04ce05fc0748af1154a042400e8126807f007c00180f31629007e0018b1500022acc3498acd12ee25e45328017003e00fc5a3806906fe348c20c841307bd01a61eb8a651636010c5aa8b4f01ce01c42f48ba90536074201fca65003e2c6c3498b55159a005c1c5803f04762d3a01fc69316aa2b3400b8003162a00fc5ac8dcd01c201a201fc03b1bbd007e3498b55159a005c0018b15007e2d6400f8b471b9a039c0708b4f00d3352c552401f8d262d540348b5d09e600fc5ac84cd00022acc566807d07ae14845a786870be2007a034c00119c62aca01fc001156601a43498b5500062c5401f85f10d0e036a06fc41b1a45036e5ee837f0a4900fe3498b5500062c5401d8acd003e377c5a7401f802e0e4c07385ed0c6601d45a38af1030e320c599400380022acc3498b55159a008c001858f14ca2d5400f803f168d007e5328b5500fa0f8400f407d87260f5c5a7403f8716229a001cb5515562f6c3418003007e05e45a3403f96b22d541f0803e8007134c27389d3169e197c1388b4680031a4c5aa8001162a134c00180db14ca0e6c1d68b47169e01f4626865e81b7000c1bf8001162a1a4c5aa8acd00463504156401f96ba13cc673400380022c5400f8b1b0d262d5456680230006088c1168b5d01be2d646018a6501b604620bcc4d309ee147a08cc69316aa000458a8acd0046132c30f85f1003e2c6c3198d2d15e216945a340df80022c5400f8b1b0d262d545668023000608b45ae85110446139c6ad836680970f545a3400391062a9464a800316b22d1c265861b17b618b4341824b01be2d3c1ea803f88e62d72001c4f709a632545ac8db3099500063498b55159a13bc0018001003a005c5528a65007e2c6c64086270c7e03cc5a3807d169e0eb4636403f89de00ec4bb805704fa08542948b4716b214445ae84fd17ba1a441bf8c9e800713bc01d869316aa25dc0018a65007e015c13e8529168e14440258b5d17ba0dfc3328de90cb22a94346821509fa2d6201fc00314ca1a4c5aa8b1b1902189c31f80f3168e01f45a783ad17b9000e277803b0d262d5456680db007e061c0c08b3315e2000c58d8c810c4e17c46198c1e80070a94641806103da07cc5a3822309e20e2c001403f97ba0dfc01f8b47072a08d45a7403f97ba0dfc6aa85e9177a00fc33240e397ba2c52037c06f16b901de1c4825480d3338c5ae404d803e2c940268aa5006a03ac0348a6500a601dc1bf808080ef014c00f8b2501d600d427c84d30a421a046658179168d01a60268aa5003e2c941078b5900320e4c2c7867e809b0134532839301c609d2026c01f164a014c07783b119e9007e00f8b4700ee29940268b3d03ae2d540348ab307c22d74115811901a603a44968aa48233013459e807714ca007c5a3802f035501a603b8a65003e2d1c0268b3d03ae2d540348b4f0452320406f862280d301dc532801f168e013459e81d716aa13e4269818b194a2aca026c11900d22acc00f8b470c2e2ea402681d187c2))))) (q (q (q (ReplayFast.packedGroup 6 0x84e0c28a34842312f466942078982131429541ef895a19bc5cf81ef09122c444128045105d07be0f787b484031d0c39d84db0e8d07fe299854a83fb128c224844707fa1c240428c1714b507ce3f380ad0f59023e0088661011d07be3d880450e4907b602a830d03fe0d2a04ac793012a0e8a0f3c839101e1f3a0f2c4a9178a14c20f1c31f06321f220f0c2490c9d06d60da870c83bf121c62841dd8f7a1f2c022872683af1b144d186f2836b1b2c0da86f883ab07540eb83830a39075e5a1839114b1075659a8b390716295a0e8c81706e20e840918712838f16b40fb833a806f087410d803718350716244860c81a3126406841ab99c606aa0dbc4d50a9a0faa0d5c25d0571066e18f87f0823f2a2c21c85b116e5011608f8044832f363c433419588c6023a020c2ff0081063617f88b0831701644ed41898d5a156447a8909155a153426a84e50ae501fe181889080a701fc67e8053039105e615f825881ef306c07b417383022b4a0b5c67b0d01010e18080428063091c018416788b20ff20afc11f031103161658d0680cb19c433c89ad00c901f64a48bc50d4500ee19c81f7062a056c01d807d018a234c2358ba480770574094803a82b70c54100411585b2180a04ec09d08c218d4469811482a7093426b413b8bb612ea093c6071735013e18881a304ba058c19a8dad03f604ac027412583fe081c17e411d865e23bc052c133014a317a011c0230431046e4ef85c2823304745ff41019a7217540d940fb862a146207bc3c3129503d63388679135a0d1a072c2c11149036640a8892803f0c0c00f40d790fe036406b80e513e100861818249004103ce4cd867081e30cc42e48d9481d309742a8408d9776085c23b8263011901be2e4806e81cf0c3c1a94027926e2ec46cb813508c20274469802705d6045431a40e382e62c42070c009080d037e30786b10ab2264406ec56b02961a7a06dc5cb1ad50356302866f0d420e8c48384aa81a3161447983db087d0326202816b025e32ea05dc08902bd02de05180b5862a06c2044c0bb0169020619788ee80fb0ce406281c680ef02ec6d44075861e0cbc098407380b22f0c5f7407180b23232037c507031901b61658d1080d311fc2e1406784a63582032c64b084d01761b28363000e2f0a02dc1290c69015e08e840f12bd01463038948809f097416588ab0aee3442026cb9f0d5a226a025c6a3178a0e7a022cd8f08221aa422d8c4e804b017c33b402380460092021c8b9035d01061248356807f0c540db403d8ae20812018c3ef112100b601680310e36048c3aa40318236047c3ca402d8f021d2408e884a804f117c0a440258ca22a7a011c2190ca2102a010c3f51121007e24485d0800b1ab45cf848f000a06fa00ccd6f1b1d005e1888a06802b052c4c440059b0e1562001c0470116175a000c69316aa000459e8003071a2d3c1c18b47002e1344344869316aa000459e8003072229941c68b4f07062d1c00a8b1503362c9400f83d506fe006421b8af1068a2c6c28b8a0d07ae243c0028a2a80331a4c5aa8001167a000c1c68b4f07062d1c1bf857516360f5c0784015803e2ccc001837f00022cf43498b55071a2d3c1c18b47002e0e445328027004206440ca8af1159a0424590826f0c2e18745d485fd1a16009458d81a9002a0f5c5928ab30032011c55285cf005203dc04480a68043007c599800306fe000459e869316aa0e345a78383168e005c1c88a6500b222545528019164a005407d8b1b18ea01fc56680091642185c5d48d0b15e210dc1eb869c80331a4c5aa8001167a000c1c68b4f07062d1c1ea8b5d09a2006200fc69316aa000459e8003072229941c68b4f07062d1c1ea8b5d00b20dfc268819706c222545928aa51aca2c5400ccc250c3618b46df80188007000400f8b4f00062c9459e83c707922d641078aa4803f204c1ce8001167a008c532869300422d52001c001167a008c532801b0d262d5401686810d0e2ef42f882ad1566000c1ec83d716ba2d1c27986388007008c5328001167a006c01686870be20ab455980031636204c3498b5509a22d3c1dd80e707920f840388075154a2d74020816715e22ccc018801e807713240a4402d8d2614945aa400380022cf40118a6500361a4c5aa84d10086016c3338b4f16ba000c025402390261a4c5aa802309ee00b2011c001167a1a4c5aa8023169e0f1c1e48b59154a33ac10a8b14805b0e945a34023876e204a010cb9d168d007e0c38acc80330f5c55940178d262d542798050802b07f451580c90466088c5e3828f0a2e08845598575084a015c3498b55191e10dc5668af10212011c00a8b331252060c130815b002218040168bdb16422c5200ac1fd154a022c0008b3d0042315c06985d68007000459e869319922d52000c01700020ec453240018002000c1d78b548007005c1d48001169e000c20e8d311629000e0018b1b003e2d1c27b801900ee2acc02e803b11462c92001c03d002e0dfc0338003162a22bc1d48b4f009a0372001c0150006000200ac01706fe2ccc0118295164a2c5401e801504122a9201ec4f9002e0dfc01e8000802b010c1bf8015009d008e0118aa5002e0dfc00f8b47008a353c01f8b148047005c1bf800100ca007c011406596662c6c14a8b1505022d7c267806d17fa2bc40188ab2804700fc5a3802316ba) (ReplayFast.packedGroup 6 0x34606280dd0f9d031624484a9018a12240f240c5891212a4068831d000a19bc33c8b9f0c962e543f8814b0afe03143fa408d8666068418a81f70146093c04687fa81a3037400280d11b3e21b209fc31503ee028c127813f0d4a35dc5dd40d18912001425488db0cdd01b6002806d01a2078e6cf84b90fb503460028d9f00da001412780d1043619e432581e30fe21f6c113850d0ec1089e33c864b0ce2089c21382c10f75086e068806d000a093c06e86790c9619c425185cd0fb608ac4be819b00661d7a068c67100da001412780dd043500ce165803280db03740028d9f091212a412780d10afe01b2115c60712be18ac5d0809105f21f8c22187be8437181c3b1854904350346244866f0ce219e45cf86070c962c441158b9501a21daa115c1f710aa1e1c4e5817985c2266a036c333049e19bc3388679173e236c303864b02f20c745ca87f102960344036878482f3181c3c9862b13360c4442440dd800a0cb412880dd061e182460a82d50466110c40087c102f21f520f2c66f173e2c4440040dd800a094406e876504860cb40fb879d0912272c2f540dd83ca090c06e830d04a2266c5f54219859e238a06ac30901a9079624481e5048626bc2218876842f19bc3388b9f0c0e2c443158842842b0b2410c41ef8122085a04bc3f50de101fe1298c14800b07f400283f107de01fc0f7883d04ca1edc04b82431081025e194809683df00141f8807f048607bc223887483df001403f826507e207bc22387d283df0c9c1f883ef02760f340f78253014636944f441ef812e1e5a002c00503f906ee61181b081bb121c3ed4005888e0012033c8290c561dfa026c1bb045a1d12002c00500fe013413287b6800b01fc026824310821224255866f037601fc0268243000a019c22181ef05aa22b411587410e861cf41ad84e51651019e0dd80dc800b1224255866f065201fc1678004809b01fc0268067048608e2033c07f046e0b540268067095a19bc5cf8243131e0c9c11d8099115a050440087d30faa0d6c5948299042908ee338825317320c2c175832f0aa21d9211bc04d046e01fa11cc2650fb508de1328238809b019c03f8243046e094c026423784661d6a026c4ad0cde01344008b2709ca169c58f406780fe36bc11b806704731ca43e0804508861f5211bc07f04a601fc195857f059e2a740a582b305c6305200ac78b06421c82002c0051456005211ac10b159d08ce190880081bb1d14256866f0d5a2e7c3bf87b7045a14044c8855901ba20a200ac6ad173e125c5bf89910ab211c400a423190660c843dc422d8f6e08ae1908830811f306c047405b8266016a114c2c304ed078e18e81e2844307f440d4073873601ca078c30b01e108661268bb2842f180c0fb832d049a0be41868216836f0c044444189863a17620b8c3390c29042e0bf83a080670c4401940e5891a167a03fc07f0216111c0b883f10eae06243e9883d060603943e2887481cb0fc4072844310dd0396244830301ca2164355889d045221320b8c44700fe0fc408587570e1203040b8885905820eac43a830318b9062618d831d0f6d05be180858c827712245f5410b80fe111c057c3f110c502b618483b90ce1025e6e08aa90152086203fc16f084a042c03f8097015a1e7c3f48bbf155e13ec24484ab0cde2e7c58886711746109448488f50a6e06da056c7470e4a121c55784ab0cde19c433c8ba30c96062204bc07f1071024e5e8854d0746318c04b80930a6e14e409d407f815a02bc0b78221090e2abc255853f0a8219bc115804d00fd08ae24384ab0cf2192c3388ba3177e109422187a9121223d4286855d0a720faa113c311084e0aec09342218216208a068c301172e060c6db40ad845605bc08587d1095619bc5cf82211322052c1938697038a08bc05480af162202b460e856b0a7a19c45d184a30b9a1c1442980d110f62de403c8379044e211c6c7844310cd08ae085886c844f25ec69d8b1c837f0d7c1ae813a81a30dcc1fc8cd501a102be0b78751084a02bc391410b844e08ac244831d021612ac3378679173e192c0df814b0e8a11d43f887df08de20a2085c2270456042c24484ab0cf2192c18e866f173e11d40df814b0af227c40cf8801066e16dc1818aad044a190415d82570565042e21280af863a1224255866f173e06fc33c864b0ce22e8c4f880af033e16dc18185b3155a0894320854f04d6042a115c16f0f59089e11388388453052c237422782de089c3e78325091212ac3378b9f037e052c221846f091212ac3388ba3032e211a113c221091212ac3378b9f0ea22c44429422182de1f3a10dc7630c561ef20b7c1fd101603040b8816f07561d144208831090e0e9c286416f90160eac0b780c102e2128c2e6821b155e166403f421b8436217a0b7c3ab101603040b883030636128c2e6875b0e9e121c5578bbf00fe12ac113822d0cde19e4485864b0c7a0a4c1a1413d8a1a2002064c2bb013f091c09340998936032409e809f013202240b781c8827b126c064813d017605bc0448194827b0c4c09e81b08437158c2864195974a0bb40ca83ec8027004c48282f8824f2e8c09342198a7a23a2093cd75024d05ce0b98af8842f09ec10b420192921dda0ffccb312e1034624b820107ce0f94234843f01a2161c0ff420186e6325a0f7c1ef040108565fa81bf0f59)) (q (ReplayFast.packedGroup 6 0x16042e2405587f60304081404d82120a7a01fc30b1ad500ce0a8814f0f85005600280150c92190c00bc4671035005600a8033002e013406783ab027a00fc07d8055107e08a441440558af611bc27184df113100fe01f8aea809b00cc002881b090a12a43378b9f17ca1eb201fc2490dd1005e00a803300fe1214254866f0ce219e45cf8ba30c962f9447a850d0ab601341888055007e033c00b8830807f00fc3db4055895219c45d188f50ab619e4325850d06362bac1238141002e1eb2026c485095219c433c864b0cde2e7c5f2860700aa033c033831b0fe21fd201fc6070eca23b44cd824f0dad005e0d18017059601dc17240339016005401f806f0066034c11083f5090a06ba01fc033007e005403f804d00db05ec2c882aa809b0fd424284a70cde2e7c0f3403f861a00fc00a4045861e00fe198849d0b920d442e040338066202c0788014806700cc00a8005007e011418a804d090a12a433982c700ea1bec3798151064201b436a8703067a1284098407580ea3634072404d808a1b9c026807581460c5462a8611025a06ea026c85106421f32022c869090a12a4338860700e900fe01f8d93002900fe0198015000a011401f804d00de1214254866f173e1b3c06886cc809b0cc412980e6808b001400a8033007e011424284a90ce2181c37b862b0d8501160028015007e01141328485095219c43038054808b0344026403f86621b9c12980e7007e09943eb403f89120862019c015008a00fc10a87050b5a093c01940778b5a0c4444081f9066e09740d181fb03b607642c0898d113206ac1ba4045802a00fc0748077008a1214254866f173e1b84046813f015202fc0de81dc808b00143738845027e01144324077862a09346c68013038e180c15082aa807f00540028077007e1c141d58014807f039401f40e981d2121425486710c0e01dc03a40e9802a001401f40e58f9e034441c40779376005203ac8470c561e4202ac7650c561f0201fc6e710d20c3412985c9069d005600a8822806f0ce40f1402181460c5449b803f036201dc232812f1836220200ac015000a015403a80e90d46008433c864b0279008640d83f501ca1a8c33c864b004206845df856b05961f8c3cf870f02d205b4330803681d3005403a86a30ce2181c47686790c9619bc356800510360fd45df857101d2057c44981cd0ef503a600a80750d4619c430388ed00aa008419f84a30b9a25f44bd8bb70efd01d600a807503be04f203ac01500aa00140b8881b033612e433c864b0ce22e8c102856b01ba0c7c243807501d105c602a8015097219e43258171033712e433c864b0ce20c7c2438303130e070c2c682470a6a0aec179877682e3028c01bc4b90ce22e8c102856b063e121c4c38247006d05065d183030b6a163429a82bb05e61daa074c25d097219e4325867117460c7c554853d040a15ac06e8311090e0c0c4c388f50b1a091c2ad82bb006e13d44ca828504061b6c0b886cc80eb088c12e8311067e0c0c57588f50b6a1634123855b0a6a0aec01b82851186080c44089f8806f0c4418188f50b6a16342ad85350576362427a821d006e0bb465080611a21015600a84b90cf2192c0cd87f4802b01d44068005002a01d440d80e90e0a1a8c33786ad0a120504429831503420b2c12e89210ace079419a81fb0aee2fa4688806102d2198460d888100aa087a0a0c005002a01d440d87050d4619bc356850910a603a400280751036079442380fb0cb6219a07bc2cb04ba0cd4688892102da05a44c680cd01ed03ee19a80fa81d3001400a8075103621ac25486710cde1ab428480e900fa1db2074c6070d8a1bec31586f3062202b616580e880eb208c00a80ad00ea001440d8487095219bc3568509100205041878c151ad60b3c0d0825d03da0bea0a0c32f061e14643fa865b102d01d6002881b090e12a433786ad0a1201d4400824d061e305203ac07507ea07ca03ac0051036121c254866f0d5a142406e88010dae127c0e6832b12fe01d40a480c70e16303432d89370ded02b600a80ac80a312a40288670815b01fc0a083f5015a1b220a0c07f090e129433786ad0a1220040a08487035f12943388607040105061868487094a19c43648569059e03a437b407f800a206a00ac01500fe21b413280050282217c19087da82830c3c43c8227035d01fe00a8005090e01fc0f7880110d214242b886df02a21acc42385e3028210b443341ef80fe00141f481e58f9e0374434407f802a0994002807f10020c8c0f285710789079619087d680ff0c3c03f41af8fb603444204015802a06bc132886c835f06bc00a8265090a12a433786ad0a120fa442941af800a21a41328015800a079443c886d0fb2086c3ed84a90ce2181c2c180d1002a085c16d823103de06ba10dc7d90fb612a4338860701a221043ce82510c56358442741e5800a1f640f280dd0f9e0374254866f0d5a14243e384a90ce2181c06e821a844f094460a421b8eca18ac1298d610f81079643487d903ca1f5c10cc85d16222e7c06a879a83cb1f643eb825306561e6c06a8c1505c608620bec1c902fa03f20f1c0bf12b2146a0afc0dd0a121d8206ec3290b0502b6056846681a30c942c1406d857e057a002c005039a01b439b40c586663042036c1fd000a03140f180d100da00143388ba3062a028c12782dd1775) (q (ReplayFast.packedGroup 6 0xc5c0e280a90172045c07e401d8006094c18689c50f5900660488cf6800700641278d8d000600dc03b886d08b202bc0fb8489095619c40bc80a28033116406c8003015e00dc24480030bd62e7c05d801d08a600dc001848910da006424e8027108d0076224800300ee00741f883cd0a2a218200ec0370652114c001848900ee12ac07b8c1d0d2e19bc33884fb173e181c5d18991008e024c4344003803a00dc111848900ee05fc06980030951007603b8037003a116418e848901320c741808489033a0fc4426883d00620f3406a860f0c8e07043778225019618f200ec31d00ee0c04244819d02fe034c4f885e7095619bc3388679173e181c5d1864b172a2e845cb86ef008e042400e808b000608940978bd1009a18f42ae85db0522096a001c31d014a000a01bc7ad017e091c03b803707560fdc03d8165062e0fbc405830517aa2244242881c817f02fc3d640d186020674065808f0c0a1a844d38b96819709a413580ca8033006443340a181520282052c3050ce2222c33c40a1891207040e2860f07de181c289810680f70344050807a8147121c347408f864e204203bc08f04a60c343bb86e3014606c405280fd025201dc072408f90161ddc0518315036204a40ad86e3011e0c0c03b8011017a03f407f824707de3162047c777179e11e4047811d08921f5a097c31d0912067c17f89f118b212ac11286710cf20b7c5d1864b11ea09ac6db409b87f6302203bc09b00ed00560bf8014806f00dc002409382aa024a091c123119d04ae1fe8896824f121424487cc821b121c08641258e16174441f411d8faa03243e040b3863a067c23383ff0cde11743e289e51552081444e83bd077e011c27d80b2821b0c7c2c640f78912071425583250ce2181c02789a3106903c66c78788812b0af404a40df84920d52064c4ed08cd031e284860b031901365cf804d038102ee429882d10d102e65538198816f24944004003863a0c2424484a913ca227433886070006013204ac159031101fe04a807e815b060c10940ab816e1d4a04fc4c1097a162204cc16f0576027a027c7dd021a0014027809906160b5c4208487015611e4129877f024e2faa055c7b710820c2c11080ab017202b406f40b9924a02ec37540ab8442249419484a3113a370455483c5029602a429e856b0d3e1dec5d8816713bd0266078804f800a043405c80990156031c23c804f0efd031e16b8221018e119c12e804f0ce22e8c47a855b0c621d9a055c0050f3d02663d987d101320c4405584790efa032441580ad0ce2119c224883681930a3c2248bec815720ec194819f06220b5c376822103fa119c1ff8bed078a2aa444e8dc10ce218bc12e856d0ade14bc0ab815501561084056877d0c62156c0df840c81730014086879f10720c740648479089202e407b804f0ef503de18e8a530fc9032618e80b9018f088418e889d02b21f7a04fc3030622027c25440b9954e11ba04cc4531069000e18e84890cde19c45cf8607172a07045cb8003174102065d88465026a0684169830b06560974342812519b1013e1888303063a12242548c3102de0324338404d808e01340d6402181ae1c52002c021000a020402780990171013e0408005004220a441c81b91036260c02786f1017712141fa84ab0cde1ab405d40b984ca209a040c10d000b020413280050042211a040c0050dba020400280210172211c18685c913d902e600280b901020084002811d108d02e6427807d0f0502060028080812b05cc0c38185157d020600a874a80ff293453b818314810016002807f13060084405407f800a03c40108088804f0b2c03f4005800a0264002802710460cbc6ce81b910360b5c0278081118e162c00085711001009e0108005004e02e411081a908ce19c43038094817300840028027093e0b5c0fe8311009e206c229807d0e061bec2b885090d621acc5d185e317a218ec2ad814b118e0724478812b050d009e013832f1b3a0b4c040859b118d009e0138793090e1b140fe804f0f1e1e1c28486b50c861362002c02101720012044c0150ea100160448021018e005438c8753064e121c35e800510360fd41da856b0ae203dc3a640c785aa005438f8005065e1824185849f12fe052449c80c7117a317c1048cd904bd02260448021017300541328730816f14243a64089802a022403e86c0804300843fa408f816e177c0ad812908c6023a03dc3f705da150c21180b900f503662248004817721042848830804303641d580d90042026618883f701a20bac09c81d905ae0a0a010c0210113005439c40318602010c27483cb06ad008606c8131027e008404c80b7014624dc2ef812f0176117c044891902fa0c0c01880fe827f0054389413181b20054002848707d21d3c0988758827b10a45a440d98fce0364374409f8ce2027c1aa41318a121ab406a407f8af601fa090c0150e6d043600a872a82070c741a04075817a01d207dc10d181503e669880228187030c2a2823e81d30c6c442407b80f6234a073c2d104ae3572001c1090242000a05fc0d100f602fa01bc24f03ee00da047c0a3011202ec0b0808e81cb02f400840d187ee150c176815d02c2273c46940bf8a8603040ae81611b1603f2046c0eb01f2277a01bc857006d01fe19b8be91a22137c2e2407783f202e203ac37d0c9901be5ec872e80cf) (ReplayFast.packedGroup 6 0x1dcc025875c809f03bc64b807113bd0136104820b01f1005600a8bdc80970c0c08140438006012c00283f7062e0fa42a180c1048e360422283fb08aa04b462080ff0122010c3bb404b84a6202a023c76f0f4e200c18e88ca8083047c020838f07022a12020ca7d07122dd201ec463197d00ee18780da806f172c283403190e6290c0c38aba8043053c0a887c6803f244444381811261007624a800280332cc452f81871595005e246814f023100562258d30800b115c001c81f000a073400c80150242005c242801d00060c7c04c400380060054090800502a61f3a00ec003003e1d92001c1210006006405b80168007001400a81f70242054c1888003094617344bd897d0189006600187db024200640018041003a035c388401d802a04840028153000621b200ac7f5003a00dc00a8453009600840188487095219c4303862b0cde1ab400189ad039602ac1104021844200dc00a804b090e12a433786ad08a6007c284871701ba00843b0401580760054018c005007a088200ac031002a007c38f4031806200ee0258487008e00ec2548065090e12a433886070c5601f435e403b808e012c01d8047003e005438c404b8082011c1108003039d011e22980368083007c02d403d849a0c34079846680770bfc00f810d05861c4a01bc1fd10361214254803700760c7c052801f01921dc201dc005003e07f440d8485095219c43038037007a19bc3568509174600ec018830d049a266c078403d83fa206c00a801f01921c7402586be807707f440d8037003e01dc0648050806f007c064804e80630b34002401f802a007c39b4021839a001200fc01f000a00ec3d6401f803e005c01089251002008400b8329090a00140fb80d303fa128c19983f50956071434b866f015214f412281e903d6116409540218006208a00fc01d0d76068400280170076045400f8021006200dc36887e3007a1b4a01bc453002e00844928005034200ec08a801f0062121402087e3006e1bf2020c4850dea00de18180b280631bcc36a87e3124a1bea010c005022a007c00b803b0342000c37c86d90e0e1f8c18e8a530e01007e2298037002f00641104005802a005c0188041008e0134010801f008e0994110845300820012026c01f04ca00c436d4047802e01040268046800b00c400f8005107e048c3bf404d81a6121c018801f000a025c25586710c0e022c03d40478062007437840418062007c0238744806300540208031009a005c00f800500961c7a020c453003e00c40698221000a032440b40318062007c132809d0062007c13284530442007c002803781921b92018c017003e00140188041006e192432186a2808301340188041002e007c002804b0e3101060188017090e007c0028041009a00c400f800501a6088400b80c908a60146025878c8063013400b801f000a01441838327090e007435c86bd01aa00c40ce80d1011e11b413681b680a3114c00c8221003e00140648307002e0c9c24380510d8e031c06a8031033a1adc37e808f0b760cd40b180e680a3006411086c502461c0a020c3f500810136044801e802f0054026801d03fa206c242801700a2016e001879c802f007400b404f800600740fe881b090a06d40288798809b01345e780030eb5013600f8005000600740fe881b019221da020c31b0081007e00e801e804f14b40b54021802a013c0258714803f007c3db80030fb6008401386a30cf2192c026807d11261d9409b87ce809b007c0fe87d700061f6c01083f50f6e0c9c60e85710f8e1a8c33c864b004e047403e88930eca02043e7403785fe0782010c6d7003f12243748bf3009e025c18384ab0ce22e8c2d985b50ac2157c00f8329183a1a5c27d868a803f000c42040178e22000e036801d0006001400b801f009e088436b89f506360fd4574401f8006013c00b801f0dd1005e00e8003000a024a001c0150e6e005c0108453006e0134001822101921214028870a806f01340018221019e0bfc242805b0d921dfc18d80de8043013400180a10441005e00e8221090a016c00b86d700a21d9200bc021055615ac447801700b6099c04a80d7006d025624282ff012a1bfa010c01700b6028c39486c1003e0082051c48500b6028c36b89f50eca03d426c40a3890a0bfc06484530249005e00e80168143016c242879100a21c12049c04d0125016e00e805a813b0054360405b80b60226023812080b7022400a805b08a61ca202dc1fd1036121402d82ff012a027400f8801111e1f9a04ec01508a61b02044c1fd1036121402d82ff01921f5404a885b111e049202dc01d009a005c0238088802f07f40268127002e114c04e82ab111e15ac3a8805b0f9d027602680150e4e1af45f9873e81271c143e78bf31071005e04981fd002d024e3388ba3009a065a045c8ed0efd01ee3be8305150501de0eb870280b7038c400404d802a35f439b4047809a04a402d804700161982026c15b11de0bac18a81b1013a0d22023c49f026604a402d80cd032900de4008765053a1e0a013c0150e45007609080198006094c16c8077003a009c00c813a804f000c129830d004e01dc00e83ef05b20d3418b80a10209009e00e84890006094c16c8077095619c401380198c0e0c341a682eb054e0e8c2a889b10031009e00e848900ee000c12984ab0ce2181c18682d9069a)))) (q (q (ReplayFast.packedGroup 6 0x2d6c06c8a5f008602445a640478b46033a021c0af0086285c4f184e1137d010e057896d00860f3c59d80ef12da04045ee83d707aa15d402e80c900ca011a021c043009602bc5be841f15fe001439b81850b5202ca021c0df009602bc4b680e901ba010c2ea82a900b6026206ec96d00ba0374209847a81d32f7405783dd07b603a42ba805d0192106c68e804796c62ae45c88b6717262b8c0238bab01d903a602580af06ee301c0748d1d01320aa45718181161902be057804b809629fa080c65301be0f3c20a406581be0f3c20b404b80ca15d453588a912da2f7468e805d14d228fc06e841b0826037c1ef8a9708f628cc07683db0c2e012c54a40af92da01c459d809900ca15d45ee8d1d00ba037420d841301ce2b840c080ae81cf037c1e780f4815f01c41b6896d14162d945898b8f015e0f7c076850f156e185c5c68ba90c41019604c84371a3a019204cc73701ce026207fc0d501d630e41e780f50e6e039c21840bd817a28ea07ec01918ad01b6068808480af01b402b40fb811a022451d40f9970e01c454440f781ba03ac20980f580f211ea00fc01f0e6d03ce5968b2f011e2ca2060ca49148a023c525402b83162254004802a806b044c1eb83d30d39000e001803500bf001404240358006029406c80e50b461a54051400381a20064108800301c60df402c805f0209000e01a85a3000500d601a8c42804b006465780250209000e0608002802b0054001401d803a000a015c02b000501de03b800280ab015400140438086000a01bc037000500ee01d8002807b00f4001409b8136000a078c101000503be217800281d712bc00140e98882000a073c44f00050396226800281c7111400140df8922000a06ec47d0005036e25b800281b312d400140d78966000a06ac4b10005034e23f800280f3000c22a807881a30fec00140cf8b86000a034c069000503362f280028197115400140c98cee001c2fb4035803200bc01a405787fe015a052c0930dd101f603e80a4806b00d408340c78032021a00bc329002d02ae2ba80aa818b006408340a5814a2dea060c4b5010102fe52b808f14b902f651e8089147102ee5638ac900e228d205cc0bb017202440478a7281772da4538809516dd02e6536807116d5016e5a5805b011610dc5a140b79602024457e407d816e01f40458a80816f2a240488b76816702cc5b8408394ce2cfc0418b48816729d40488b6c8147028c52d40af9702301c58140ad967e2d4403e8b4881570abc21e85c6810302040558b3900fa2d0a055c08f01122cd2054c5530b5502065a08b3701022d2a052ca8f01062e0a03dc06b14cd005613385a90b2e16840008a6314ba133c0fa868317b6074c527801500da295a037c06f00f601bc3fc82bf0fd9028e5a58095166d02860508a5714ba020452c409d987a0272050c0a11672020c5a140a1811a025459a409d8aea0ad204cc44900b9025e2878be2812b0e44409409387e6204a048c38f1025023e1c68812811b0e2c409408b8712204a044c3871025020e1c2881281030e0c409407d8702204a038c3931025012612e8070808f01240234041831e010203dc2c305821faa037c06f0e6100ae23f81b3005619a203bc44d096212bc694401d803a111401d817680d701ac409407587be0412028c81300a219dc399407185962fea011c3bb0046204a036c35b1025019e2e5800280a301440338ad707262b62033c391071e2b7a027c873015a00c2026ca2b056a0ac4031811102e9012e0248ba9008f13fc34d404388fa1002020c41d01f5006e19b80668033013400183fb092236040258043000a093c0698445089a1154038807500da006400d80ef03fe013c25b85a70b220ad4016c8711881006e0a28023005a2b0c5648a35158a006c6da40238082047c21c86628033000c1fd8071008e143c00c85a70b86023410880228033011c1bd804b0afa093c515800307f601c402680051b0211340a28455088a010c15a887101061cdc108810b00322b0c1e38ac6808f093c515800300e2012c22a844d088a01346c08043000a094c1be8c0700b21cdc03d8047056a164403b407b828a169c11a407580e2012c00182f708aa111402683fb1b02010c002824f04a612f425f80470b4e170c03a89de808f115422283fb008e28ac1be8c07056a02f42c8811a808f113422a83fb0922091c32683e70e6e12dc07785a30216075402340718096000c17b8455089a11141fd8491008600141278071097a12fc02e83650c9a001c43884b703e2169c6d0407188aa11341b1404d8006012c188825d089a11541658567009a0da4691803905150136025825d0596159c0018455089a111418883fb09223604002804d04160a2c108853b18fa050c1be83c0809b000c1fd804b04ba0b2c1888d81000a01c42cd804d050901c639b82cb08aa113422283fb0b86013c0388077192e03ac01140778a1e3234603814300fd01c6046802280db115424885a30a5600f46ec406595de019452f401f8bde007a032c1811595016e57681811591014651b8a3b071a28f2025c04b00050136104820b009a076c0ec802308a20d9a025c0050e6e010c1278253048e3604222844d00b6012c3b687a5100a0144403404b8582012a02dc76b0ffa1ffc3d180518fc2005a025c04b060201443cf80e90f510146081881a8097) (q (ReplayFast.packedGroup 5 0x1b2017c01b019602042d180ac805b024c4aa401b8196038c00280e51a3a006c016802e806b04f4579402f8e6e2304027402d90e20d9200dc03501d6006c065802d066a052434c807907a2012a016c005019600d406880eb005e3474071802d025a013c39b402f805e014a01ac0cb01ca03c406580e50552001406580e5005a00bc01c803c805b032c07283648037006c0d282ef05ea068c0718005006a05d4030802d056100d617782f5056600b62c8897a8037032c0728d23000a083417382f505060064037895a8033032c07180e50036017401a8067018e007400c802d019600dc04a40358036019c063801d003200b400280e30e6e032c0728677006a01a40a14035818e00d201bc01912c6001407187371036008406580e30036019c063801d003200b4002873701ca00ec0558145006b029431b401b80ce031c00e802d019601f403380c7003a0064002873700360ebc03f401b819603946918067018e007400c802d000a038c39b801b00722eb41b485ab006a00ec022809e806b0514605830b11f10076065805e8033019c00280cb003a021c00c8084803b001400e802d00ce032c0728087006a00640a28048806b019c0718005006e00fc0bb402d81a20014065808500ce001439b80d1019601ec374402980f217bc01a401b803600a431b8181030e022c57a40298036026431b818314960224523401781c6005a00dc0bd005a2b740458ade802f006c04b8017191600a42d3808c8053039400b8d3901ca001400b80290082322c05a803d8e6e0a2408580ba8037001407280170052010400d8c8b007a169c024c737014a019452d403d81ca005c02e803d01be0f8a020cd230082064c1898048805b02f407d807115b500a6071801701ca0014011c12d06c9006e00b8c8b01ca34e4062401781ca028c00c8029004610dc21e8be31872025c031857501be026c05884bd0862030c01680051856014400b85650b4e02440e84017898612f406f801b0032026c072804d05e21cdc00b80d700e9005e06f80910f5a205c4118777002e206a016c029004610dc0518019013602ba014c0a30032064461f802900aa064401684370101028e60780a5014502be0028176812b030405b809500e22bea046c08d01f202bc0458a92811b2e2c5c1808d151d02be04480f8813329c4537808914e5024606880d301b5019656381871659016e00c809a8087016c032804301162d32021c0430b462a62021c065008602445438a8d01122a42048c09100e2022c5c24091971202345c0406581b22d6a02dc0431689012e06a80eb08f603dc44684c106c500d606a806301fe039c0bf80348087) (ReplayFast.packedGroup 4 0x94010805918e203cc0c18ac316ae023c5a840218172061405f8a5a803301e400b8003005e001439b80190196038c0728021005600a401b802680571cdc068881b02a2053c02c809d00560f5c65487a90066015c3b040278042005c001802f000a1cdc02780270053256c0c28886804300842c880ce8043011c00b80030196038c0178575000a1cdc014802100b6032c00b801b000a1cdc00180b9030a029452d4021856a0082014c0cb01c600bc2ba8017056a01e400180050e6e03940148021804221740a687d680530adc26280df034607242a183df01c230b200bc0cb005e0014014841f002d000e01780050e6e032c07180e5000632bc33b802500f200e40d081430061009606580e3005e15d42c982b50cee32bc00287370032039406980d502860094439802d0c6d00e600185a301be036c01bc02f0196038c65780050e6e013c1e78038800700bc00287370036032c0018095009e24c4013c07901aa03ac06c80e301ca0f3c0738077021e155405440038196001403680cb005e038c15b84f100b2323461e80370196009c0658003007a2c22013cb0b011e2c3a001c0cb0b36000c01e8b01160e2c1458184d10a9a009c239403d811e2bb201bc01b15cd00be00d80cb005e00dc06c8082807701ac3744039840e01da01bc0050196))) (q (ReplayFast.packedGroup 3 0x6c00480e7021e1fbc05383d70025002e06580d5002e039400280e30006006c07580070012039c1eb80d113fe002c00887ef014e004e2ab86e88023038c07280cb01aa005c0028003003603ac00380d1028e305c00a88168013069c0d081a5003e050c0084007879e0344004800713fe004c07a401b81aa034407e82b703161314004823d0033101c073401781a2000c2d480cb002e007468e80a0802f005c00185970002169c07180351035005e06880030b52032c071800501ca0074050802301a2039406580030b5200740508d39016a169c00282cb046a1cda001c01b0196001439b802f002e000c00c80d501ae) (q (ReplayFast.packedGroup 2 0x2d22000c0e5000a038c0658003002e006c06a80070002083c2638211019a0df40a1800d003e0062000c0cb01ca00140718003002e006c02180d10b42165c1ea873707ae15d42d480010076294452e8a6314c228c428184cd0a9a14b4117867c800f034407280e3019603ac06a8017000e002c00780050006) (ReplayFast.packedGroup 1 0x400185a70b52032c07180e5000a2d445ab808f00e22cfc0398a66800b000400185a70b52032c5a88b570112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19577 : (runProg 6 (evenMask 217) (s19577,get4 s19577 0) p19577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h46 h56 h62 h64 h80 h84 h86 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u38 := (R (R (R (R (R Z5386 u20 20) u56 56) u84 84) u102 102) u120 120)
  have good : Claims4 f s19577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1124 86),Z6592,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R u109 Z2110 109),Z3424⟩,⟨⟨(R Z190 u84 84),Z5958,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1353,(R Z6847 u64 64),Z1353,Z1353⟩,(R u109 Z2362 109),Z3793⟩,⟨⟨Z402,Z6148,Z402,Z402⟩,⟨(R u29 Z1503 29),Z7371,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2589 49),Z4848⟩,⟨⟨Z567,Z6354,Z567,Z567⟩,⟨Z1819,Z7771,Z1819,Z1819⟩,Z3038,Z5117⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5411 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1147 86),(R Z6672 u64 64),(R u86 Z1147 86),(R u86 Z1147 86)⟩,Z2180,Z3496⟩,⟨⟨(R u86 Z285 86),Z5998,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1390,(R (R Z6938 u16 16) u80 80),Z1390,Z1390⟩,(R u109 Z2424 109),Z3873⟩,⟨⟨Z477,Z6198,Z477,Z477⟩,⟨(R u29 Z1565 29),(R (R Z7425 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2651 u20 20) u56 56),Z4920⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6416,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1851,(R u124 (R u108 Z3094 108) 124),(R (R Z5195 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5583 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,(R Z6763 u64 64),Z1198,Z1198⟩,(R u108 Z2269 108),Z3596⟩,⟨⟨(R u103 Z335 103),(R (R Z6042 u16 16) u80 80),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1419,(R (R Z7191 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2508 113),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z504,Z6262,Z504,Z504⟩,⟨(R Z1627 u16 16),(R (R Z7453 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2805,Z4969⟩,⟨⟨(R Z748 u16 16),Z6472,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 (R u103 Z1911 103) 109),Z3260,(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5711,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2314 109),Z3708⟩,⟨⟨Z365,Z6092,Z365,Z365⟩,⟨(R u93 Z1484 93),Z7267,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2551 113),(R (R Z4788 u20 20) u84 84)⟩,⟨⟨Z543,(R (R Z6312 u16 16) u80 80),Z543,Z543⟩,⟨(R Z1736 u33 33),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u62 Z2964 62),Z5061⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6548,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R u103 Z2022 103),Z3331,(R (R Z5329 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5368 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1133 86),Z6608,(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z2136,Z3454⟩,⟨⟨Z194,(R (R Z5972 u16 16) u80 80),Z194,Z194⟩,⟨Z1357,(R Z6855 u64 64),Z1357,Z1357⟩,(R u45 Z2386 45),Z3800⟩,⟨⟨(R u1 Z408 1),Z6162,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7375,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2603 113),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6366,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1825,Z7803,Z1825,Z1825⟩,Z3051,Z5131⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5517 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,Z6690,Z1154,Z1154⟩,Z2209,Z3506⟩,⟨⟨Z300,Z6012,Z300,Z300⟩,⟨Z1400,(R (R Z7053 u16 16) u80 80),Z1400,Z1400⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3878⟩,⟨⟨Z486,Z6212,Z486,Z486⟩,⟨(R u29 Z1569 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 Z2662 124),(R (R Z4933 u56 56) u120 120)⟩,⟨⟨Z671,Z6428,Z671,Z671⟩,(R u108 Z1855 108),(R u124 (R u108 Z3098 108) 124),(R (R Z5201 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5607,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1209,Z6771,Z1209,Z1209⟩,(R u124 (R u108 Z2278 108) 124),Z3618⟩,⟨⟨(R u103 Z342 103),Z6054,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1440,(R (R Z7196 u16 16) u80 80),Z1440,Z1440⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨Z511,Z6278,Z511,Z511⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u103 Z2833 103),Z4981⟩,⟨⟨(R Z772 u80 80),Z6496,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u38 Z1937 38),(R u124 Z3297 124),Z5257⟩⟩,⟨⟨⟨Z146,(R (R Z5739 u56 56) u120 120),Z146,Z146⟩,⟨Z1310,Z6801,Z1310,Z1310⟩,(R u109 Z2318 109),Z3735⟩,⟨⟨Z380,Z6106,Z380,Z380⟩,⟨(R u93 Z1488 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2555 113),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨Z550,(R (R Z6326 u16 16) u80 80),Z550,Z550⟩,⟨(R Z1762 u97 97),Z7689,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u124 Z2988 124),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z979,Z6558,Z979,Z979⟩,(R u103 Z2027 103),Z3351,(R (R Z5339 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5376 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u86 Z1138 86),Z6620,(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R (R Z2159 u44 44) u46 46),Z3463⟩,⟨⟨Z247,Z5980,Z247,Z247⟩,⟨Z1363,Z6869,Z1363,Z1363⟩,(R u109 (R u103 Z2410 103) 109),Z3824⟩,⟨⟨(R u65 Z446 65),(R (R Z6174 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R Z7402 u16 16) u80 80),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,(R u113 Z2614 113),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R u108 Z600 108),Z6390,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1834,Z7833,Z1834,Z1834⟩,(R u124 (R u108 Z3084 108) 124),(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5528 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1175,(R (R Z6733 u16 16) u80 80),Z1175,Z1175⟩,(R u108 Z2219 108),Z3560⟩,⟨⟨Z321,Z6024,Z321,Z321⟩,⟨Z1408,(R (R Z7074 u16 16) u80 80),Z1408,Z1408⟩,(R u108 Z2472 108),Z3882⟩,⟨⟨Z492,(R (R Z6234 u16 16) u80 80),Z492,Z492⟩,⟨(R u93 Z1583 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2708 113),(R (R Z4941 u20 20) u84 84)⟩,⟨⟨(R Z718 u80 80),Z6442,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u108 Z1859 108),(R u109 (R u93 Z3151 93) 109),Z5222⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5657,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R (R Z6780 u16 16) u80 80),Z1235,Z1235⟩,(R u124 (R u108 Z2282 108) 124),Z3639⟩,⟨⟨Z347,Z6066,Z347,Z347⟩,⟨(R u124 Z1449 124),Z7240,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2525 49),Z4771⟩,⟨⟨Z522,(R (R Z6294 u16 16) u80 80),Z522,Z522⟩,⟨(R Z1655 u80 80),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2921 113),(R (R Z5008 u56 56) u120 120)⟩,⟨⟨Z883,Z6512,Z883,Z883⟩,(R u103 Z2007 103),Z3318,Z5267⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5775 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1322,Z6831,Z1322,Z1322⟩,(R u109 Z2322 109),Z3759⟩,⟨⟨Z386,Z6118,Z386,Z386⟩,⟨(R u93 Z1492 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2575,(R (R Z4822 u56 56) u120 120)⟩,⟨⟨Z557,(R (R Z6334 u16 16) u80 80),Z557,Z557⟩,⟨(R Z1789 u33 33),Z7707,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z3018,(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6566 u64 64),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u38 Z2041 38),Z3357,(R (R Z5345 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5402 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1143 86),Z6658,(R u86 Z1143 86),(R u86 Z1143 86)⟩,(R u108 Z2173 108),Z3489⟩,⟨⟨Z275,Z5990,Z275,Z275⟩,⟨Z1370,(R Z6877 u64 64),Z1370,Z1370⟩,(R u109 Z2420 109),Z3854⟩,⟨⟨Z465,Z6182,Z465,Z465⟩,⟨(R u29 Z1554 29),(R (R Z7415 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2626,Z4910⟩,⟨⟨(R Z612 u80 80),Z6408,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1847,(R u124 Z3089 124),Z5177⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5538 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z6755,Z1193,Z1193⟩,(R u108 Z2225 108),Z3582⟩,⟨⟨(R u103 Z330 103),Z6034,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1412,Z7158,Z1412,Z1412⟩,(R u49 Z2490 49),Z4733⟩,⟨⟨Z499,Z6254,Z499,Z499⟩,⟨(R u93 Z1593 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u62 (R u38 Z2751 38) 62),(R (R Z4951 u20 20) u84 84)⟩,⟨⟨Z722,Z6458,Z722,Z722⟩,(R u108 Z1864 108),(R (R Z3232 u61 61) u64 64),Z5234⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5668 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u124 (R u108 Z2288 108) 124),Z3645⟩,⟨⟨Z357,Z6084,Z357,Z357⟩,⟨(R u124 Z1458 124),Z7251,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2530 49),Z4783⟩,⟨⟨Z531,(R (R Z6302 u16 16) u80 80),Z531,Z531⟩,⟨Z1712,(R (R Z7481 u16 16) u80 80),Z1712,Z1712⟩,Z2942,(R (R Z5043 u56 56) u120 120)⟩,⟨⟨(R u86 Z926 86),Z6536,(R u86 Z926 86),(R u86 Z926 86)⟩,(R u103 Z2013 103),Z3323,Z5302⟩⟩,⟨⟨⟨Z172,(R (R Z5859 u56 56) u120 120),Z172,Z172⟩,⟨Z1335,Z6839,Z1335,Z1335⟩,(R u109 Z2326 109),Z3764⟩,⟨⟨Z395,Z6134,Z395,Z395⟩,⟨(R u93 Z1496 93),(R Z7352 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2579 49),Z4837⟩,⟨⟨Z562,(R (R Z6344 u16 16) u80 80),Z562,Z562⟩,⟨(R u103 Z1809 103),Z7742,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z3031 124),(R (R Z5087 u20 20) u84 84)⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),Z6578,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,(R u103 Z2063 103),Z3390,(R (R Z5352 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5363 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1127 86),Z6594,(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u109 Z2116 109),Z3434⟩,⟨⟨(R Z191 u84 84),Z5960,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1354,Z6848,Z1354,Z1354⟩,Z2382,Z3794⟩,⟨⟨(R Z403 u80 80),Z6152,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7372,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2590 49),Z4852⟩,⟨⟨Z568,Z6358,Z568,Z568⟩,⟨Z1821,(R Z7775 u64 64),Z1821,Z1821⟩,Z3043,(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z6676,Z1148,Z1148⟩,Z2182,Z3498⟩,⟨⟨(R u86 Z287 86),Z6000,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1391,(R (R Z6941 u16 16) u80 80),Z1391,Z1391⟩,Z2435,Z3874⟩,⟨⟨Z478,Z6200,Z478,Z478⟩,⟨(R u29 Z1566 29),(R (R Z7426 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4921 u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6418,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u108 Z1852 108),(R u124 (R u108 Z3095 108) 124),(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5597,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,(R (R Z6764 u16 16) u80 80),Z1199,Z1199⟩,(R u124 (R u108 Z2271 108) 124),Z3613⟩,⟨⟨(R u103 Z336 103),(R (R Z6044 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1425,(R (R Z7192 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2511 113),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z507,Z6264,Z507,Z507⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z2810 u39 39) u56 56),Z4972⟩,⟨⟨Z750,Z6476,Z750,Z750⟩,(R u109 (R u103 Z1912 103) 109),Z3261,Z5247⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5713 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2315 109),Z3710⟩,⟨⟨Z366,Z6094,Z366,Z366⟩,⟨(R u93 Z1485 93),Z7278,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2552 113),(R (R Z4789 u20 20) u84 84)⟩,⟨⟨Z544,(R (R Z6314 u16 16) u80 80),Z544,Z544⟩,⟨(R (R Z1759 u97 97) u102 102),Z7552,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u62 Z2965 62),Z5062⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6552,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R u103 Z2024 103),Z3333,(R (R Z5330 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1134 86),Z6612,(R u86 Z1134 86),(R u86 Z1134 86)⟩,Z2156,Z3456⟩,⟨⟨(R u1 Z195 1),Z5974,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,Z6857,Z1358,Z1358⟩,(R u45 Z2394 45),Z3820⟩,⟨⟨(R u1 Z420 1),(R Z6165 u64 64),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1527 93),(R Z7376 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2604 113),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z593,Z6368,Z593,Z593⟩,⟨Z1828,(R Z7807 u64 64),Z1828,Z1828⟩,(R u124 Z3079 124),Z5137⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z6694,Z1155,Z1155⟩,(R Z2210 u44 44),Z3545⟩,⟨⟨Z302,Z6014,Z302,Z302⟩,⟨Z1403,(R (R Z7069 u16 16) u80 80),Z1403,Z1403⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3879⟩,⟨⟨Z488,Z6216,Z488,Z488⟩,⟨(R u93 Z1580 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4938 u20 20) u84 84)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z6432,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,Z1856,(R u124 Z3100 124),(R (R Z5202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5610,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z6773,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,(R u108 Z2279 108),Z3619⟩,⟨⟨Z343,Z6058,Z343,Z343⟩,⟨(R u124 Z1443 124),(R (R Z7197 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2522,Z4767⟩,⟨⟨Z512,Z6286,Z512,Z512⟩,⟨Z1641,(R (R Z7462 u16 16) u80 80),Z1641,Z1641⟩,(R Z2835 u120 120),(R (R Z4987 u56 56) u120 120)⟩,⟨⟨(R Z773 u80 80),Z6498,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u38 Z1940 38),(R u124 Z3309 124),Z5261⟩⟩,⟨⟨⟨Z159,Z5742,Z159,Z159⟩,⟨Z1311,Z6813,Z1311,Z1311⟩,(R u109 Z2319 109),Z3737⟩,⟨⟨Z382,Z6108,Z382,Z382⟩,⟨(R u93 Z1489 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2556 113),Z4814⟩,⟨⟨Z551,(R (R Z6328 u16 16) u80 80),Z551,Z551⟩,⟨(R (R Z1763 u97 97) u102 102),Z7691,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2999,(R (R Z5076 u20 20) u84 84)⟩,⟨⟨Z980,Z6560,Z980,Z980⟩,(R u103 Z2028 103),Z3352,(R (R Z5340 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),Z35,Z35⟩,⟨(R u86 Z1139 86),(R Z6626 u64 64),(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u108 Z2164 108),Z3465⟩,⟨⟨(R u38 Z256 38),Z5982,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1364,(R Z6873 u64 64),Z1364,Z1364⟩,(R u109 Z2411 109),Z3825⟩,⟨⟨(R u65 Z447 65),(R (R Z6176 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1532 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2615 113),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R u108 Z601 108),Z6392,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1837,Z7834,Z1837,Z1837⟩,(R u124 (R u108 Z3086 108) 124),Z5147⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1179,Z6743,Z1179,Z1179⟩,(R u108 Z2220 108),Z3566⟩,⟨⟨(R Z323 u39 39),(R Z6026 u64 64),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1409,(R (R Z7080 u16 16) u80 80),Z1409,Z1409⟩,(R u108 Z2473 108),Z3883⟩,⟨⟨Z496,(R (R Z6236 u16 16) u80 80),Z496,Z496⟩,⟨(R u93 Z1590 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2719 113),(R (R Z4942 u20 20) u84 84)⟩,⟨⟨(R Z719 u80 80),(R Z6446 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1860,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z5224⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5659 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1241 86),(R (R Z6781 u16 16) u80 80),(R u86 Z1241 86),(R u86 Z1241 86)⟩,(R u124 (R u108 Z2284 108) 124),Z3641⟩,⟨⟨Z353,Z6070,Z353,Z353⟩,⟨Z1451,(R Z7247 u64 64),Z1451,Z1451⟩,(R u49 Z2526 49),Z4772⟩,⟨⟨Z524,(R (R Z6296 u16 16) u80 80),Z524,Z524⟩,⟨(R Z1656 u80 80),(R (R Z7475 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2927 113),Z5011⟩,⟨⟨(R (R (R Z905 u17 17) u20 20) u22 22),Z6518,(R (R (R Z905 u17 17) u20 20) u22 22),(R (R (R Z905 u17 17) u20 20) u22 22)⟩,(R u103 Z2008 103),Z3319,(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5779 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1323,Z6833,Z1323,Z1323⟩,(R u109 Z2323 109),Z3760⟩,⟨⟨Z389,Z6122,Z389,Z389⟩,⟨(R u93 Z1493 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2576 49),Z4827⟩,⟨⟨Z559,(R (R Z6336 u16 16) u80 80),Z559,Z559⟩,⟨(R u103 Z1796 103),Z7733,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z3023 u60 60),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6568 u64 64),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u38 Z2043 38),Z3359,(R (R Z5347 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1144 86),Z6660,(R u86 Z1144 86),(R u86 Z1144 86)⟩,(R u108 Z2176 108),Z3491⟩,⟨⟨(R u86 Z276 86),Z5992,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1380,(R (R Z6886 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨Z471,Z6192,Z471,Z471⟩,⟨(R u29 Z1555 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2628,Z4911⟩,⟨⟨Z618,Z6410,Z618,Z618⟩,Z1848,(R u124 (R u108 Z3090 108) 124),(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5541,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z6756,Z1195,Z1195⟩,Z2230,Z3585⟩,⟨⟨Z331,Z6036,Z331,Z331⟩,⟨Z1413,(R (R Z7173 u16 16) u80 80),Z1413,Z1413⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4735 u20 20) u84 84)⟩,⟨⟨Z501,Z6256,Z501,Z501⟩,⟨(R u93 Z1594 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4966⟩,⟨⟨Z724,Z6462,Z724,Z724⟩,Z1867,(R (R Z3234 u61 61) u64 64),Z5235⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5689 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1278 u17 17),(R (R Z6785 u16 16) u80 80),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u45 Z2302 45),Z3649⟩,⟨⟨Z359,Z6086,Z359,Z359⟩,⟨(R u29 Z1468 29),Z7257,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2531 49),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨Z536,(R (R Z6306 u16 16) u80 80),Z536,Z536⟩,⟨(R u38 Z1723 38),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2946,(R (R Z5053 u56 56) u120 120)⟩,⟨⟨(R u86 Z927 86),Z6538,(R u86 Z927 86),(R u86 Z927 86)⟩,(R u103 Z2015 103),Z3325,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,Z5934,Z178,Z178⟩,⟨Z1344,Z6840,Z1344,Z1344⟩,(R u109 Z2328 109),Z3765⟩,⟨⟨Z398,Z6136,Z398,Z398⟩,⟨(R u93 Z1497 93),Z7354,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2586 49),Z4838⟩,⟨⟨Z563,(R (R (R Z6346 u16 16) u64 64) u80 80),Z563,Z563⟩,⟨(R u103 Z1810 103),(R Z7747 u64 64),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u124 Z3032 124),Z5103⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),Z6580,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,(R u103 Z2065 103),Z3413,(R (R Z5353 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5366 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u86 Z1128 86),Z6596,(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R u109 Z2122 109),Z3451⟩,⟨⟨(R Z192 u84 84),Z5964,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1355,Z6850,Z1355,Z1355⟩,(R u45 Z2383 45),Z3795⟩,⟨⟨(R Z404 u80 80),Z6154,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1506 29),Z7373,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2591 49),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨Z573,Z6360,Z573,Z573⟩,⟨Z1822,Z7782,Z1822,Z1822⟩,Z3044,Z5126⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5509,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1151,Z6680,Z1151,Z1151⟩,Z2189,Z3500⟩,⟨⟨(R u86 Z290 86),Z6006,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1394,(R (R Z6944 u16 16) u80 80),Z1394,Z1394⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3875⟩,⟨⟨Z480,Z6202,Z480,Z480⟩,⟨(R u29 Z1567 29),(R (R Z7432 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4923⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6420,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u108 Z1853 108),(R u124 Z3096 124),(R (R Z5197 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5602,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z6769,Z1200,Z1200⟩,(R u124 (R u108 Z2274 108) 124),Z3614⟩,⟨⟨Z340,Z6046,Z340,Z340⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7193 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2512 113),Z4757⟩,⟨⟨Z508,Z6272,Z508,Z508⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7456 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u103 Z2829 103),(R (R Z4975 u56 56) u120 120)⟩,⟨⟨Z767,Z6478,Z767,Z767⟩,(R u38 Z1925 38),Z3263,Z5248⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5732,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1304 u81 81),(R (R Z6791 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2316 109),Z3719⟩,⟨⟨Z369,(R Z6100 u64 64),Z369,Z369⟩,⟨(R u93 Z1486 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2553 113),(R (R Z4792 u20 20) u84 84)⟩,⟨⟨Z545,(R (R Z6316 u16 16) u80 80),Z545,Z545⟩,⟨(R (R Z1760 u97 97) u102 102),Z7607,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R Z2970 u60 60),(R (R Z5069 u56 56) u120 120)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6554,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R u103 Z2025 103),Z3337,(R (R Z5334 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5372 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1135 86),Z6614,(R u86 Z1135 86),(R u86 Z1135 86)⟩,(R (R Z2157 u44 44) u46 46),Z3460⟩,⟨⟨(R u65 Z221 65),Z5976,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,Z6858,Z1359,Z1359⟩,(R u45 Z2395 45),Z3821⟩,⟨⟨(R u65 Z434 65),(R Z6168 u64 64),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z7383,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,(R u113 Z2605 113),Z4888⟩,⟨⟨Z594,Z6378,Z594,Z594⟩,⟨Z1830,Z7808,Z1830,Z1830⟩,(R u124 (R u108 Z3081 108) 124),Z5141⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5522,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R Z6700 u64 64),Z1158,Z1158⟩,(R Z2212 u44 44),Z3547⟩,⟨⟨Z308,Z6016,Z308,Z308⟩,⟨Z1406,(R (R Z7070 u16 16) u80 80),Z1406,Z1406⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3880⟩,⟨⟨Z489,Z6218,Z489,Z489⟩,⟨(R u93 Z1581 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2682 49),(R (R Z4939 u20 20) u84 84)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6434,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1857,(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5613 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1229 86),(R Z6778 u64 64),(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u124 (R u108 Z2280 108) 124),Z3620⟩,⟨⟨(R u103 Z344 103),Z6062,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1445,(R (R Z7200 u16 16) u80 80),Z1445,Z1445⟩,(R u49 Z2523 49),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z518,Z6288,Z518,Z518⟩,⟨(R Z1653 u80 80),(R (R Z7463 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2895 49),Z4991⟩,⟨⟨(R Z774 u80 80),Z6500,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u38 Z1943 38),(R (R Z3314 u120 120) u126 126),Z5262⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5749 u56 56) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1317,Z6829,Z1317,Z1317⟩,(R u109 Z2320 109),Z3756⟩,⟨⟨Z383,(R (R Z6110 u16 16) u80 80),Z383,Z383⟩,⟨(R u93 Z1490 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2557 113),Z4815⟩,⟨⟨Z555,(R (R Z6330 u16 16) u80 80),Z555,Z555⟩,⟨Z1765,Z7692,Z1765,Z1765⟩,Z3011,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6562,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u103 Z2029 103),Z3353,(R (R Z5341 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5381 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1140 86),(R Z6628 u64 64),(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z2170,Z3467⟩,⟨⟨(R u38 Z262 38),Z5984,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1368,Z6874,Z1368,Z1368⟩,(R u109 Z2412 109),Z3848⟩,⟨⟨Z455,Z6178,Z455,Z455⟩,⟨(R u93 (R u86 Z1534 86) 93),(R (R Z7409 u16 16) u80 80),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,(R u113 Z2616 113),Z4907⟩,⟨⟨(R u108 Z606 108),Z6394,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1845,(R u124 Z3087 124),Z5150⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5535,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,(R (R Z6749 u16 16) u80 80),Z1180,Z1180⟩,(R u108 Z2223 108),Z3575⟩,⟨⟨Z328,(R Z6028 u64 64),Z328,Z328⟩,⟨Z1410,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1410,Z1410⟩,(R u108 Z2478 108),Z3885⟩,⟨⟨Z497,Z6238,Z497,Z497⟩,⟨(R u93 Z1591 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2734,(R (R Z4947 u20 20) u84 84)⟩,⟨⟨(R Z720 u80 80),Z6454,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u108 Z1861 108),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z5228⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5662,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z6782 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u124 (R u108 Z2285 108) 124),Z3642⟩,⟨⟨Z354,Z6078,Z354,Z354⟩,⟨(R u124 Z1452 124),Z7248,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2527 49),Z4773⟩,⟨⟨Z525,(R (R Z6298 u16 16) u80 80),Z525,Z525⟩,⟨(R Z1657 u80 80),(R (R Z7477 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2933 113),Z5014⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),Z6524,(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,(R u103 Z2009 103),Z3320,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5785 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1327,Z6834,Z1327,Z1327⟩,(R u109 Z2324 109),Z3762⟩,⟨⟨Z391,Z6130,Z391,Z391⟩,⟨(R u93 Z1494 93),Z7344,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2577 49),Z4831⟩,⟨⟨Z560,(R (R Z6340 u16 16) u80 80),Z560,Z560⟩,⟨(R u103 Z1798 103),Z7735,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u124 Z3026 124),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R Z988 u81 81),Z6570,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u38 Z2045 38),Z3382,(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5407 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1145 86),Z6664,(R u86 Z1145 86),(R u86 Z1145 86)⟩,(R u108 Z2177 108),Z3493⟩,⟨⟨(R u86 Z281 86),Z5994,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1383,(R (R Z6934 u16 16) u80 80),Z1383,Z1383⟩,(R u109 (R u103 Z2422 103) 109),Z3866⟩,⟨⟨Z472,Z6194,Z472,Z472⟩,⟨(R u29 Z1556 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2649 u56 56) u60 60),Z4914⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6412,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u108 Z1849 108),(R u124 (R u108 Z3092 108) 124),(R (R Z5189 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5547 u56 56) u120 120),Z88,Z88⟩,⟨Z1196,Z6758,Z1196,Z1196⟩,Z2235,Z3589⟩,⟨⟨(R u103 Z333 103),Z6038,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1414,Z7180,Z1414,Z1414⟩,(R u113 Z2506 113),Z4740⟩,⟨⟨Z502,Z6258,Z502,Z502⟩,⟨(R u93 Z1595 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2787,Z4967⟩,⟨⟨(R Z746 u16 16),Z6464,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u45 (R u38 Z1879 38) 45),(R (R Z3235 u61 61) u64 64),Z5236⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5694 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3651⟩,⟨⟨Z360,Z6088,Z360,Z360⟩,⟨(R u29 Z1473 29),Z7259,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2532 49),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨Z539,(R (R Z6308 u16 16) u80 80),Z539,Z539⟩,⟨(R u38 Z1729 38),(R (R Z7484 u16 16) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u62 Z2952 62),(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6540,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u103 Z2016 103),Z3326,(R (R Z5327 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5954,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1347,Z6842,Z1347,Z1347⟩,(R u109 Z2356 109),Z3767⟩,⟨⟨(R Z400 u80 80),Z6138,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1499 93),Z7356,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2587 49),Z4842⟩,⟨⟨Z564,(R (R (R Z6348 u16 16) u64 64) u80 80),Z564,Z564⟩,⟨(R Z1815 u97 97),Z7754,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u124 Z3034 124),Z5104⟩,⟨⟨(R u93 Z1082 93),Z6584,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z2082 u102 102) u120 120),Z3417,(R (R Z5356 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5367 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1132 86),Z6606,(R u86 Z1132 86),(R u86 Z1132 86)⟩,(R Z2133 u97 97),Z3452⟩,⟨⟨(R Z193 u84 84),(R (R Z5970 u16 16) u80 80),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1356,Z6851,Z1356,Z1356⟩,(R u45 Z2385 45),Z3799⟩,⟨⟨(R Z405 u80 80),Z6156,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7374,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2602 113),Z4858⟩,⟨⟨Z579,Z6362,Z579,Z579⟩,⟨Z1824,(R Z7786 u64 64),Z1824,Z1824⟩,Z3045,Z5127⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1152,(R Z6688 u64 64),Z1152,Z1152⟩,Z2203,Z3505⟩,⟨⟨(R Z295 u102 102),Z6008,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1396,Z6951,Z1396,Z1396⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3876⟩,⟨⟨Z483,Z6204,Z483,Z483⟩,⟨(R u29 Z1568 29),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4926⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1854,(R u124 (R u108 Z3097 108) 124),(R (R Z5198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5604 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1201,Z6770,Z1201,Z1201⟩,(R u124 (R u108 Z2276 108) 124),Z3615⟩,⟨⟨(R u103 Z341 103),Z6050,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7194 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u113 Z2515 113),Z4761⟩,⟨⟨Z509,Z6276,Z509,Z509⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7459 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u103 Z2832 103),Z4978⟩,⟨⟨(R Z771 u80 80),Z6494,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u38 Z1936 38),(R u124 Z3296 124),(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5734 u56 56) u120 120),Z141,Z141⟩,⟨Z1307,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1307,Z1307⟩,(R u109 Z2317 109),Z3733⟩,⟨⟨Z372,Z6102,Z372,Z372⟩,⟨(R u93 Z1487 93),(R (R Z7297 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2554 113),(R (R Z4793 u20 20) u84 84)⟩,⟨⟨Z548,(R (R Z6320 u16 16) u80 80),Z548,Z548⟩,⟨(R (R Z1761 u97 97) u102 102),Z7618,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u124 Z2987 124),(R (R Z5074 u20 20) u84 84)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6556,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u103 Z2026 103),Z3339,(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5375 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1137 86),Z6616,(R u86 Z1137 86),(R u86 Z1137 86)⟩,(R (R Z2158 u44 44) u46 46),Z3462⟩,⟨⟨Z244,Z5978,Z244,Z244⟩,⟨Z1360,(R Z6862 u64 64),Z1360,Z1360⟩,(R u45 Z2398 45),Z3823⟩,⟨⟨(R u65 Z441 65),Z6170,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1529 93),(R Z7387 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2613 113),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R u108 Z595 108),Z6386,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1831,Z7809,Z1831,Z1831⟩,(R u124 Z3082 124),Z5142⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z6716 u16 16) u80 80),Z1167,Z1167⟩,(R u108 Z2217 108),Z3555⟩,⟨⟨Z317,Z6020,Z317,Z317⟩,⟨Z1407,(R (R Z7073 u16 16) u80 80),Z1407,Z1407⟩,(R u108 Z2466 108),Z3881⟩,⟨⟨Z491,Z6224,Z491,Z491⟩,⟨(R u93 Z1582 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2693 49),(R (R Z4940 u20 20) u84 84)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6438,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u108 Z1858 108),(R u109 (R u93 Z3150 93) 109),(R (R Z5207 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5649 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1230 86),(R (R Z6779 u16 16) u80 80),(R u86 Z1230 86),(R u86 Z1230 86)⟩,(R u108 Z2281 108),Z3633⟩,⟨⟨(R u103 Z346 103),Z6064,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u124 Z1446 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2524 49),Z4770⟩,⟨⟨Z519,(R Z6292 u64 64),Z519,Z519⟩,⟨Z1654,(R (R Z7466 u16 16) u80 80),Z1654,Z1654⟩,(R u49 Z2902 49),(R (R Z4998 u56 56) u120 120)⟩,⟨⟨Z776,Z6504,Z776,Z776⟩,(R u103 Z2004 103),Z3317,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R Z5770 u56 56) u120 120),Z163,Z163⟩,⟨Z1321,Z6830,Z1321,Z1321⟩,(R u109 Z2321 109),Z3758⟩,⟨⟨Z385,Z6114,Z385,Z385⟩,⟨(R u93 Z1491 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2558 113),Z4820⟩,⟨⟨Z556,(R (R Z6332 u16 16) u80 80),Z556,Z556⟩,⟨(R (R Z1788 u33 33) u39 39),Z7706,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z3016,(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6564,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z2030,Z3355,(R (R Z5342 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1142 86),Z6656,(R u86 Z1142 86),(R u86 Z1142 86)⟩,Z2171,Z3488⟩,⟨⟨(R u38 Z265 38),Z5988,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1369,Z6875,Z1369,Z1369⟩,(R u109 (R u103 Z2419 103) 109),Z3852⟩,⟨⟨Z459,Z6180,Z459,Z459⟩,⟨Z1553,(R (R Z7414 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2617 113),Z4909⟩,⟨⟨(R u108 Z611 108),Z6402,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u108 Z1846 108),(R u124 (R u108 Z3088 108) 124),(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5536,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,Z6754,Z1181,Z1181⟩,(R u108 Z2224 108),Z3581⟩,⟨⟨Z329,Z6030,Z329,Z329⟩,⟨Z1411,Z7147,Z1411,Z1411⟩,(R Z2485 u80 80),Z3886⟩,⟨⟨Z498,Z6242,Z498,Z498⟩,⟨(R u93 Z1592 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u62 (R u38 Z2742 38) 62),(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R Z721 u80 80),Z6456,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u108 Z1862 108),Z3228,(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R (R Z6783 u16 16) u80 80),Z1254,Z1254⟩,(R u124 (R u108 Z2287 108) 124),Z3644⟩,⟨⟨Z356,Z6080,Z356,Z356⟩,⟨(R u124 Z1455 124),Z7249,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2529 49),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z530,(R (R Z6300 u16 16) u80 80),Z530,Z530⟩,⟨(R Z1658 u80 80),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2934 113),(R (R Z5017 u56 56) u120 120)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6534,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u103 Z2010 103),Z3321,(R (R Z5299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5849 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1330,(R Z6838 u64 64),Z1330,Z1330⟩,(R u109 Z2325 109),Z3763⟩,⟨⟨Z392,Z6132,Z392,Z392⟩,⟨(R u93 Z1495 93),Z7345,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2578 49),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z561,(R (R Z6342 u16 16) u80 80),Z561,Z561⟩,⟨(R u103 Z1808 103),(R Z7740 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 Z3029 124),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R u93 (R u86 Z1070 86) 93),Z6572,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,(R (R Z2055 u39 39) u56 56),Z3385,(R (R Z5351 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1146 86),Z6668,(R u86 Z1146 86),(R u86 Z1146 86)⟩,Z2179,Z3495⟩,⟨⟨Z284,Z5996,Z284,Z284⟩,⟨Z1388,(R (R Z6936 u16 16) u80 80),Z1388,Z1388⟩,(R u109 (R u103 Z2423 103) 109),Z3868⟩,⟨⟨Z475,Z6196,Z475,Z475⟩,⟨(R u29 Z1557 29),(R (R Z7423 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4917 u56 56) u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6414,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1850,(R u124 Z3093 124),(R (R Z5194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5568 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z6759,Z1197,Z1197⟩,Z2241,Z3591⟩,⟨⟨Z334,Z6040,Z334,Z334⟩,⟨Z1416,(R Z7187 u64 64),Z1416,Z1416⟩,(R u113 Z2507 113),Z4744⟩,⟨⟨Z503,Z6260,Z503,Z503⟩,⟨Z1606,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1606,Z1606⟩,Z2802,Z4968⟩,⟨⟨(R Z747 u16 16),Z6470,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u45 (R u38 Z1880 38) 45),(R Z3237 u61 61),Z5240⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5704 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2313 109),Z3691⟩,⟨⟨Z363,Z6090,Z363,Z363⟩,⟨(R (R u29 Z1483 29) u61 61),Z7266,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2549 113),(R (R Z4787 u20 20) u84 84)⟩,⟨⟨Z541,(R (R Z6310 u16 16) u80 80),Z541,Z541⟩,⟨(R u38 Z1730 38),(R (R Z7486 u16 16) u80 80),(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u62 Z2953 62),Z5060⟩,⟨⟨Z936,Z6546,Z936,Z936⟩,(R u103 Z2021 103),Z3328,(R (R Z5328 u20 20) u84 84)⟩⟩,⟨⟨⟨Z189,Z5956,Z189,Z189⟩,⟨Z1348,Z6843,Z1348,Z1348⟩,(R u109 Z2359 109),Z3773⟩,⟨⟨(R Z401 u80 80),Z6146,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1501 29),Z7357,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2588 49),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨Z565,Z6350,Z565,Z565⟩,⟨Z1818,Z7770,Z1818,Z1818⟩,(R u124 Z3035 124),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨(R u86 Z1122 86),Z6586,(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R u45 Z2084 45),Z3422,(R (R Z5357 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19577 ok19577)
