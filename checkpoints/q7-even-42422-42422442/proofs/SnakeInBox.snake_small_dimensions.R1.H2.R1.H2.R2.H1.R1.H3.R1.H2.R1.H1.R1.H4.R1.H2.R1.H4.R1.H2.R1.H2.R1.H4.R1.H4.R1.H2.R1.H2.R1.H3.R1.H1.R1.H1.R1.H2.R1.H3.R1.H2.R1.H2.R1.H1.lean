import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s35264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 127557308317776) (lf 57349)) (node (lf 1368103) (lf 900827138461597726) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 9371810776238875213870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 23623114840) (lf 8781316786604770230280) (lf 23623114840) (lf 23623114840))) (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 136352864952392) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 882790748511567884) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 101164465455116) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 3490145) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353741) (lf 1130537656955863062) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438291535) (lf 118757188632596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 963870385950048390) (lf 11677491246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 131956428636256) (lf 4362575901) (lf 4362575901)) (node (lf 122609976533143) (lf 1130531063107223622) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260759) (lf 936839989206581286) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1138823) (lf 3293449) (lf 130857453863016) (lf 1138823)) (node (lf 12416508069) (lf 94568939372588) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 1117002670830846004) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 747672312182259720) (lf 843843) (lf 843843))) (node (node (lf 1138699) (lf 3506497) (lf 1138699) (lf 1138699)) (node (lf 4362461229) (lf 95667980976156) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 16845471756) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 6051207674188580175886) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114358739894408) (lf 3342697) (lf 114358739894408) (lf 114358739894408)) (node (lf 135801968320663) (lf 109963377180726) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 1130512369261789222) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 7674728322658879438870) (lf 1974385) (lf 1974385))) (node (node (lf 14832345237) (lf 13423370312) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 7822284264148849655836) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509781) (lf 1130537660848177232) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310421687) (lf 936849884811231288) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 918841538044854318) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1117024662405906504) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 7969885227341442498568) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 3244363) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 61028331806795) (lf 1071941932995690510) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905372803273) (lf 8560181040999756775438) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645083369476) (lf 3252619) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 16644571200) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771093) (lf 1130512370469748792) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124957392) (lf 7969741127546529169444) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1843359) (lf 15033720928) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 6641611587432091074604) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 1130537662458789992) (lf 1827037) (lf 1827037)) (node (lf 136905775325369) (lf 9076734940747651481668) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 900827140743299136) (lf 7315234829) (lf 7315234829)) (node (lf 119310502125705) (lf 891797947497889800) (lf 119310502125705) (lf 119310502125705)) (node (lf 107598678076773038304034852) (lf 1071931485487726600) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843434573) (lf 85222084149268) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 6125057704176870785044) (lf 7584194637) (lf 7584194637))) (node (node (lf 47830836371475) (lf 3441023) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 139651667968076) (lf 1548443) (lf 1548443)) (node (lf 65426781003847) (lf 1044942876092203076) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852433461) (lf 9076689887159191650340) (lf 7852433461) (lf 7852433461))) (node (node (lf 10773132750418740527108) (lf 774708756574732316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 963864884029276204) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 16510050422) (lf 15101305037) (lf 15101305037)) (node (lf 25502318652) (lf 9002947965552190685254) (lf 25502318652) (lf 25502318652))))) (node (node (node (node (lf 90119) (lf 3326211) (lf 9076870055333542608976) (lf 90119)) (node (lf 10847144907794593103878) (lf 1080953531370700830) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 9371864819434403758126) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321433) (lf 7674521149379438624776) (lf 15101321433) (lf 15101321433))) (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 954875282128011340) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302214667) (lf 936833944040112140) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 891789699281633292) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3195235) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 747687708499165220) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 6125057705276382412822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 237595) (lf 12080144436) (lf 237595) (lf 237595)) (node (lf 499765) (lf 139654083887216) (lf 499765) (lf 499765)) (node (lf 8191327264458147414166) (lf 1130534361642156102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 1044926380263669798) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1204363) (lf 3244301) (lf 16509747308) (lf 1204363)) (node (lf 15637880999) (lf 963864889196724268) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 1117002670965063734) (lf 40136939708425) (lf 40136939708425)) (node (lf 548899) (lf 7305739390291907379208) (lf 548899) (lf 548899))) (node (node (lf 5033287691) (lf 3195205) (lf 5033287691) (lf 5033287691)) (node (lf 167133283991596) (lf 109961632350236) (lf 167133283991596) (lf 167133283991596)) (node (lf 114912724082885) (lf 1130494775464869902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551800392) (lf 7231862345302922264590) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 3422740499) (lf 3309933) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972369429) (lf 1044926383417786406) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856913489) (lf 114359276273686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1288063580369010710) (lf 13691805772) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228309023) (lf 963856087936253980) (lf 4228309023) (lf 4228309023)) (node (lf 136904298930391) (lf 1130531064315183192) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310192311) (lf 130854232637496) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 78582687194285503361908741) (lf 3522845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15772000427) (lf 136351120121902) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 1144030862041055310) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 108860778528776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3457357) (lf 11610988683) (lf 11610988683)) (node (lf 64324987412501) (lf 10603839518) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806735) (lf 16845488142) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 972855592086077454) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 116561655005256) (lf 136902151184565) (lf 136902151184565)) (node (lf 8117540287063797563540) (lf 138001058201656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 7305739405685070168100) (lf 7852679219) (lf 7852679219))) (node (node (lf 1843393) (lf 16107462768) (lf 1843393) (lf 1843393)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 130852286480492) (lf 1810587) (lf 1810587)) (node (lf 136904835801273) (lf 118760409858116) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 1543626759) (lf 1543626759)) (node (lf 846771849111306380) (lf 954868679756505152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 85221278842888) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 130851011411976) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789794827) (lf 3539287) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322458773) (lf 123156845821996) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 16845537300) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 6789149498030877360148) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777044238822162438) (lf 10940022812) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 16107044942) (lf 1564827) (lf 1564827)) (node (lf 12617969311018801217558) (lf 1071964473856475204) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 134706483601589) (lf 972867686713983012) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88255274414894044026257412) (lf 900827138327379996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 8855401020266358947884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832738461) (lf 76974940848136) (lf 14832738461) (lf 14832738461)) (node (lf 210015244697662) (lf 118760544075846) (lf 210015244697662) (lf 210015244697662))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 1044953868054364248) (lf 548875)) (node (lf 11745419399) (lf 878297596391964716) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821732469624815622) (lf 1117010367009701934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 7305649318299359805448) (lf 15101272273) (lf 15101272273))) (node (node (lf 1188989884648439812) (lf 3359035) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131404458746023) (lf 117653516173347) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772246155) (lf 1044920335097200652) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 114358605185036) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026924173) (lf 3342691) (lf 14026924173) (lf 14026924173)) (node (lf 93696104730988573316399126) (lf 12080234548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 1044925283906158628) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 9002749780780306956310) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302683) (lf 12214362166) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 8264852999531353325596) (lf 12953559221) (lf 12953559221)) (node (lf 9076798001593970114710) (lf 13288824902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538359) (lf 7305793459875714990136) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 136350985904172) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 1117024661197946934) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 7305793433487435923464) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 3691405331) (lf 117658213859356) (lf 3691405331) (lf 3691405331)) (node (lf 114912724033677) (lf 891797947900542990) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016103) (lf 738668411462385678) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 139650191573046) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 1071947981182058534) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 127553416003606) (lf 7584194665) (lf 7584194665))) (node (node (lf 12819095703) (lf 14228414548) (lf 12819095703) (lf 12819095703)) (node (lf 8523341855) (lf 1116987276191432734) (lf 8523341855) (lf 8523341855)) (node (lf 136903762026697) (lf 1130538760896692312) (lf 136903762026697) (lf 136903762026697)) (node (lf 9150697582724241866934) (lf 891820485607211076) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 954870335466537012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 1144046255204073550) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 8781587002582412951560) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246853) (lf 3440975) (lf 10537246853) (lf 10537246853)) (node (lf 64324987297813) (lf 131951999451166) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920481182758551622) (lf 1130494775867523092) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040943819) (lf 130851414065166) (lf 16040943819) (lf 16040943819))) (node (node (lf 810733704834072708) (lf 3416479) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 16644636744) (lf 516157) (lf 516157)) (node (lf 9003002018649834291348) (lf 12349300792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 7305793448880598712356) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 2031779) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 7379517379178834346028) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826971) (lf 1269868) (lf 1826971) (lf 1826971)) (node (lf 9187586568371679461560) (lf 13154222148) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4764917767) (lf 3195179) (lf 4764917767) (lf 4764917767)) (node (lf 846771849111306380) (lf 1080969474624847936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668971721) (lf 10402988040) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 78074720927756) (lf 1892455) (lf 1892455))) (node (node (lf 43433863536647) (lf 3359067) (lf 43433863536647) (lf 43433863536647)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632502292552) (lf 882790749182656534) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826572574827) (lf 101165002326036) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782145171) (lf 10940039198) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 123159530176596) (lf 2056371) (lf 2056371)) (node (lf 135804250415315) (lf 1107993270875504708) (lf 135804250415315) (lf 135804250415315)) (node (lf 134705544077493) (lf 127554355527716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12148056197) (lf 1080971123422527516) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 7379508373079091216430) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 639585921125171208) (lf 15101321375) (lf 15101321375)) (node (lf 1148555360443678942) (lf 13288439878) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 130856380121176) (lf 1138821)) (node (lf 15503515783) (lf 900814494413422636) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 7896026217641687826484) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827459) (lf 90169080578056) (lf 827459) (lf 827459))) (node (node (lf 13490004103) (lf 3350935) (lf 13490004103) (lf 13490004103)) (node (lf 1071952929991475342) (lf 136353804738646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 42336231399437) (lf 1098963530625744908) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 127552744914956) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155209) (lf 3211625) (lf 1155209) (lf 1155209)) (node (lf 100617327796375) (lf 131953475846196) (lf 100617327796375) (lf 100617327796375)) (node (lf 102158438002440724053245970) (lf 16845668388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1080995317913796782) (lf 7305658333195195957270) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1279038238836817932) (lf 12885450816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348809) (lf 114359612047440) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775440087) (lf 7674737348549831868472) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 2483101701) (lf 2483101701)) (node (lf 127554490237064) (lf 878307492130979886) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874309) (lf 8855355999663247949896) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 882780301003620360) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3342663) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 139648446742556) (lf 16308936883) (lf 16308936883)) (node (lf 936861435992506508) (lf 1130522263255973902) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175145189) (lf 90169483231246) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190509587) (lf 3277173) (lf 46731190509587) (lf 46731190509587)) (node (lf 171528109367348) (lf 116561118134336) (lf 171528109367348) (lf 171528109367348)) (node (lf 119311307530437) (lf 11141341222) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124957392) (lf 134150485868566) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302685) (lf 14362632278) (lf 1302685) (lf 1302685)) (node (lf 17114341567) (lf 7896071241543333707806) (lf 17114341567) (lf 17114341567)) (node (lf 1117012018962530504) (lf 127553751580776) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905775554777) (lf 8560226106682844512324) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 900819991971561526) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013063) (lf 698139315229851656) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693605) (lf 972852293551194120) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758603405) (lf 3244369) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920480632667160590) (lf 891797948303196180) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315742797) (lf 6789077440436839301140) (lf 7315742797) (lf 7315742797))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455200006170) (lf 117661435084876) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 48934106587159) (lf 936856485035114564) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852679253) (lf 7969885242734605287460) (lf 7852679253) (lf 7852679253))) (node (node (lf 1400995) (lf 17046986878) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 7527172396562072010796) (lf 614467) (lf 614467)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 7969930297422576746566) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 11208302727) (lf 11208302727)) (node (lf 3154468879) (lf 918844288233209928) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 698140415009931276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 7969732107153134878732) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593105864873598986) (lf 3318163) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339772796967) (lf 112161863598126) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396716473473078755400) (lf 1130522263792844822) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856700463) (lf 108861583835156) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145159) (lf 11543273516) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 123159664394326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804250415255) (lf 936857584546742342) (lf 135804250415255) (lf 135804250415255)) (node (lf 9150688575524852891828) (lf 7674728331454972461094) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229502117) (lf 783713201077731358) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 8855256906177794457646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144037465621446814) (lf 6124985639985762959368) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9408965512754617893054) (lf 8560262142076933308496) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 1071971067906326608) (lf 90117)) (node (lf 30239724199943) (lf 918821190502998046) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 900815588220796974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 23623114832) (lf 81372987424776) (lf 23623114832) (lf 23623114832))) (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (node (lf 7449468943) (lf 136352865214536) (lf 7449468943) (lf 7449468943)) (node (lf 5302231115) (lf 1130511268005314572) (lf 5302231115) (lf 5302231115)) (node (lf 7986798631) (lf 7969876222341210996748) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 131953073193006) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206733) (lf 1130538756467507222) (lf 15101206733) (lf 15101206733)) (node (lf 69826438291503) (lf 1044916484659019796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963870386419851398) (lf 13087653934) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 532541) (lf 16644833376) (lf 532541) (lf 532541)) (node (lf 135804653068439) (lf 108862053908550) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975260727) (lf 114360350015526) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1204359) (lf 3326217) (lf 135255500439656) (lf 1204359)) (node (lf 11208532105) (lf 107213927071788) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 942187) (lf 9002758780282980319240) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 7583686701) (lf 98966515908636) (lf 7583686701) (lf 7583686701)) (node (lf 12249124497688531386436) (lf 1130485979371716622) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1621357445551800420) (lf 82472901722126) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 936839992360697894) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 107762206408726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572181645) (lf 13690830883) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 7896071240443822080028) (lf 4362592287) (lf 4362592287)) (node (lf 119311441764553) (lf 1130538760359821392) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805995245751) (lf 114361557975096) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1008901984982138926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 1144050658216755272) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 8560181037701221892104) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121271134789642) (lf 3293515) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 31339638579221) (lf 105563719991326) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523139599) (lf 1130534357884059662) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712081641) (lf 108861181181966) (lf 16712081641) (lf 16712081641))) (node (node (lf 99516339626131) (lf 3277175) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 139650862661696) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510330671253) (lf 1130517868027969592) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175136976) (lf 8560036937906308562980) (lf 16175136976) (lf 16175136976))) (node (node (lf 1581213) (lf 15033172035) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 7527055302971760164908) (lf 17114325167) (lf 17114325167)) (node (lf 1810643) (lf 1130538761970434152) (lf 1810643) (lf 1810643)) (node (lf 136905641238745) (lf 114362363281476) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 918839888039215168) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1130512367248523272) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 1098953083654602760) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025301) (lf 11543363628) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412361) (lf 1098963531162615828) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194605) (lf 7305649324896429572116) (lf 7584194605) (lf 7584194605))) (node (node (lf 47830836371463) (lf 3473791) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 14227767374) (lf 2056381) (lf 2056381)) (node (lf 65426781003799) (lf 1130531062973005892) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724904574675183108148) (lf 108862657576996) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10773348927599370608674) (lf 878296495806578716) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 1008900880974069804) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 16846340214) (lf 15101304989) (lf 15101304989)) (node (lf 25502253116) (lf 114362497499206) (lf 25502253116) (lf 25502253116))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 130855843250256) (lf 155655)) (node (lf 10847144912192639614982) (lf 136352529367070) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834057990151) (lf 1008901980485697582) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321425) (lf 675614718144200712) (lf 15101321425) (lf 15101321425))) (node (node (lf 145136138895364) (lf 3178809) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026049777679) (lf 1080976073842098252) (lf 61026049777679) (lf 61026049777679)) (node (lf 99740291179273090748661770) (lf 1130517865075179532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3228003) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 105565196386356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948553) (lf 882795697320525860) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 7305649325995941199894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 13087703092) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 17047683198) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 1098987171132375110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 127554489745446) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597579) (lf 3293453) (lf 135255903092846) (lf 1597579)) (node (lf 15637733513) (lf 1008900885470511148) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 9371846809433940754486) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 8560117987306438590472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 167133284139054) (lf 112160655638556) (lf 167133284139054) (lf 167133284139054)) (node (lf 114912724082829) (lf 1130504671069667342) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551784008) (lf 7305649321597894688782) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 1130531060959739942) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211049) (lf 972859990132588566) (lf 7584211049) (lf 7584211049))) (node (node (lf 1288063580369010702) (lf 1335374) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8523341879) (lf 136349911466012) (lf 8523341879) (lf 8523341879)) (node (lf 136903762043081) (lf 138003205685336) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372063017957968363734) (lf 134152767569976) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 819754099167117364) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 136353803845710) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 7969930263337716285448) (lf 1876069) (lf 1876069))) (node (node (lf 13758472331) (lf 3490125) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197556295) (lf 698140415546802196) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 118756785979406) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 117661166649416) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406036) (lf 1130534360702631992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896979) (lf 7969822192339821985828) (lf 7986896979) (lf 7986896979))) (node (node (lf 123158188507292) (lf 16107044931) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575929) (lf 7527082324569524437036) (lf 4362575929) (lf 4362575929)) (node (lf 1827027) (lf 138004682096748) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933528) (lf 1044942872938086468) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 2617368583) (lf 2617368583)) (node (lf 103365704237220) (lf 954870336271843392) (lf 103365704237220) (lf 103365704237220)) (node (lf 128107668906181) (lf 137997836976136) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 134149546344456) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863536651) (lf 3211609) (lf 43433863536651) (lf 43433863536651)) (node (lf 6936804533563976614036) (lf 131952938975276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843418185) (lf 738675561106538518) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315497005) (lf 9002758786880050085908) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777044239291965446) (lf 10469531676) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056383) (lf 2031694) (lf 2056383) (lf 2056383)) (node (lf 12618104419557713788950) (lf 1130534361507938372) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905641205973) (lf 118758262374436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12148121765) (lf 918841536836894748) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008927826794610844) (lf 6051171642093026263048) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 210015244632126) (lf 1044943972449714246) (lf 210015244632126) (lf 210015244632126))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 127557845188696) (lf 286739)) (node (lf 15503581351) (lf 810742501865848876) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 1117015864567922734) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714764496) (lf 738665112927502344) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 145140366778374) (lf 3391803) (lf 145140366778374) (lf 145140366778374)) (node (lf 131403384938639) (lf 1080980469741125716) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 85221547278348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 972854492574449676) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171593) (lf 3457381) (lf 1171593) (lf 1171593)) (node (lf 101717107859607) (lf 116560312827956) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 90170356236324) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 9076536757075279380502) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269907) (lf 13087719478) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 1116979579475705884) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 16845946950) (lf 1777753) (lf 1777753)) (node (lf 140204444672231) (lf 8560172056890246201400) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 15637880969) (lf 1144008874291871788) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964745) (lf 1117010368217661504) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 123155772080156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 1130512367651176462) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257865) (lf 8781388847497343172622) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271937331252) (lf 109964048269376) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 64327403610133) (lf 1130534359494672422) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 1098960780235997206) (lf 7584194641) (lf 7584194641))) (node (node (lf 14966579351) (lf 14227767363) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 7379481342685233922078) (lf 12953575607) (lf 12953575607)) (node (lf 136904298930377) (lf 14496235547) (lf 136904298930377) (lf 136904298930377)) (node (lf 9372063017957162926262) (lf 9002902928456405270596) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 136351522775092) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1144050660901109872) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 9002947931467330224136) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3457359) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 16644292638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322785372643846045710) (lf 1130504671472320532) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040943787) (lf 135249460641806) (lf 16040943787) (lf 16040943787))) (node (node (lf 954848892909928580) (lf 3441021) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516147) (lf 139651399532616) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 16845832248) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 8560172045895129923620) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 2031683) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 7896026213243641315372) (lf 1597507) (lf 1597507)) (node (lf 1728715) (lf 2056300) (lf 1728715) (lf 1728715)) (node (lf 1121531562716496056) (lf 130855037943876) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 4765048839) (lf 4765048839)) (node (lf 103365704188044) (lf 1080971125838446656) (lf 103365704188044) (lf 103365704188044)) (node (lf 128107668906121) (lf 16845438984) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 82472767504396) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 3391835) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226540220488) (lf 1130511268676403222) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574823) (lf 7674728321559367811092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615985488007) (lf 10603749406) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 131955623329876) (lf 1400987) (lf 1400987)) (node (lf 122610110881991) (lf 1130538759554515012) (lf 122610110881991) (lf 122610110881991)) (node (lf 1117027414004498644) (lf 1098968476817391652) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15369412773) (lf 136350381867036) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 9002650693891923230728) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 130855172161606) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 134154915053656) (lf 1204357)) (node (lf 100617059360903) (lf 900827139401121836) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 1116992775226048564) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827427) (lf 7305658325498614562824) (lf 827427) (lf 827427))) (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 1071961176664260750) (lf 136355548889123) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 1107970729880502284) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 1098955282677858316) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026907785) (lf 3228009) (lf 14026907785) (lf 14026907785)) (node (lf 135801968418983) (lf 16644472884) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150867) (lf 1130504672680280102) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374702) (lf 7674593214670058078230) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1279055281468424212) (lf 13087801408) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12684992669) (lf 1116987276057215004) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332425) (lf 138002668814416) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775440055) (lf 8560181064089500958776) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4630585349) (lf 3211543) (lf 4630585349) (lf 4630585349)) (node (lf 127555698213000) (lf 900815587817930787) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535120437257) (lf 7896161336625625464904) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 9002893888271801679880) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888517) (lf 3375433) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 990906280989769868) (lf 1044920335231418382) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835899593) (lf 91268994875406) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004465157) (lf 3342709) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719541) (lf 117660629778496) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 16845684774) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175186152) (lf 135249997512726) (lf 16175186152) (lf 16175186152))) (node (node (lf 12953313437) (lf 14362001475) (lf 12953313437) (lf 12953313437)) (node (lf 12819292335) (lf 9371864810638310735902) (lf 12819292335) (lf 12819292335)) (node (lf 1117015867454570696) (lf 138004279427176) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775554745) (lf 936856481880997956) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 900827140072210486) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035271) (lf 738675560167014408) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 118756383326216) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758734477) (lf 3293521) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447573) (lf 100067101294636) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 1130512368053829652) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 9002686729286012026900) (lf 7315742765) (lf 7315742765))) (node (node (lf 954862087519248516) (lf 3359103) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 123158993305676) (lf 1564861) (lf 1564861)) (node (lf 65426915254343) (lf 1130517868833275972) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679221) (lf 8560181053094384680996) (lf 7852679221) (lf 7852679221))) (node (node (lf 1466531) (lf 17046683715) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 8855337969871575646252) (lf 680003) (lf 680003)) (node (lf 1663131) (lf 1130538762775740532) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 8560226107782356140102) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 13355786375) (lf 13355786375)) (node (lf 7449468971) (lf 109964249645128) (lf 7449468971) (lf 7449468971)) (node (lf 8560262138234951729288) (lf 738675560435449868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 8560027917512914272268) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961593105864873598982) (lf 3375457) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339772796951) (lf 11677581358) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085556937) (lf 1130531059885998102) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 936830093601931284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 819742003734659206) (lf 13087637548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 1130517868967493702) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 107763280150566) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 125905692565637) (lf 819744752982736926) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 1116992774823395374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 972891875969794128) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 1098992666073202768) (lf 155653)) (node (lf 10846928735012479320070) (lf 89620801503262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 193520556769360) (lf 6124994647185017716744) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 1144024269602144328) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996939) (lf 891797947766325260) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 107761535320076) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 3539297) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 16644423726) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948557) (lf 10403102742) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 9932996628) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7896026205551422750854) (lf 12080021539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 139653010145376) (lf 4094074925) (lf 4094074925)) (node (lf 135804116066455) (lf 138001997725766) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 972868786225610790) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1335431) (lf 3178765) (lf 15972810860) (lf 1335431)) (node (lf 15637733541) (lf 954857689941966892) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964805) (lf 900819986267308086) (lf 48933166964805) (lf 48933166964805)) (node (lf 876611) (lf 91268592222216) (lf 876611) (lf 876611))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 7583834159) (lf 100066027552796) (lf 7583834159) (lf 7583834159)) (node (lf 12248998395249496195084) (lf 738675560569667598) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13282160193960349040712) (lf 6125057700878335901710) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 12214452278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 1130517866820010022) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 108861718052886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8117414155484147122316) (lf 13691543628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 8855301932278463594524) (lf 8523358271) (lf 8523358271)) (node (lf 136903762043093) (lf 13959913552) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310323415) (lf 118759604551736) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 1080959579020197934) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1008918473160114252) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990851) (lf 891787500258377736) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121271134789636) (lf 3342667) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864371) (lf 109961766567966) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028331806791) (lf 1130538755930636302) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175145161) (lf 936826795067047950) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108525670547) (lf 3342711) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 112163608428616) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 1130522266074546232) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 9076545771971115532324) (lf 1990771) (lf 1990771))) (node (node (lf 1843357) (lf 15033983072) (lf 1843357) (lf 1843357)) (node (lf 17114325151) (lf 8264925065921484406828) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 15570526312) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 8560262135479863541828) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 918841539252813888) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 936833943771676680) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 9127690248) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 116559775957036) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843434569) (lf 1130537656821645332) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 8560027921910960783380) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 14362001486) (lf 1564851) (lf 1564851)) (node (lf 65426780905495) (lf 107762542280772) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 114360215797796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348923200854310916) (lf 878297595318222876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1080958476085739564) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 6051162634893771505672) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 8560262136579375169606) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 3375365) (lf 134154378182736) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1144003926154002462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848834) (lf 136351119425582) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101305049) (lf 82472499068936) (lf 15101305049) (lf 15101305049))) (node (node (lf 1188989884648439812) (lf 3211577) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 1144026466477916236) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 972862741059141644) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 7969930265536739541004) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722761) (lf 3260771) (lf 9597722761) (lf 9597722761)) (node (lf 93696104730989123407855654) (lf 109963242962996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16175079633) (lf 891802896575283236) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 7969732112650693017622) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221195) (lf 12214255651) (lf 221195) (lf 221195)) (node (lf 499757) (lf 6420178592157042720796) (lf 499757) (lf 499757)) (node (lf 9076770979996205891734) (lf 1130537660177088582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672243) (lf 11140956198) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 1080958479508570156) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 136351656296502) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 828737105475076104) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 10469621788) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 882790748645785614) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 7969732108252646506510) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158293) (lf 91269867864102) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584211025) (lf 118757322850326) (lf 7584211025) (lf 7584211025))) (node (node (lf 10551816850382935736334) (lf 639043) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 1144000075715428380) (lf 4228243487) (lf 4228243487)) (node (lf 123709622493385) (lf 1130534362850115672) (lf 123709622493385) (lf 123709622493385)) (node (lf 9372063017957968363702) (lf 7674737355146901635140) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 878307492533633076) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 1144031961552699470) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 8560226073697495678984) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3359055) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197556239) (lf 1130485979774369812) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742795) (lf 127552879132686) (lf 7315742795) (lf 7315742795))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 123158724870216) (lf 16711688377) (lf 16711688377)) (node (lf 9002984002601856041108) (lf 1130537659237564472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896947) (lf 8560118002699601379364) (lf 7986896947) (lf 7986896947))) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 8855247897879028072492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 134150821412972) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 127556503011396) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 4764852231) (lf 4764852231)) (node (lf 95119165653132) (lf 963877535526600768) (lf 95119165653132) (lf 95119165653132)) (node (lf 119310502109321) (lf 1071941932593037320) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 135249057988616) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750407) (lf 3277145) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 16644407340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 1130494776001740822) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 9076545763175022510100) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 17046683726) (lf 1466539) (lf 1466539)) (node (lf 12618104419557713690646) (lf 1098986071620747332) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905641205941) (lf 1044925280752042020) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11611185285) (lf 85767142006812) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1117015864433705004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 6124958618387998687240) (lf 15101321431) (lf 15101321431)) (node (lf 1720444884563640382) (lf 127556637229126) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1098997064119713880) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 810742495423397932) (lf 12282290311) (lf 12282290311)) (node (lf 118210990497927) (lf 9371954891426951331886) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 8781388844198808289288) (lf 843877) (lf 843877))) (node (node (lf 145140366778372) (lf 3506491) (lf 145140366778372) (lf 145140366778372)) (node (lf 855780147877691534) (lf 1080980471888609364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 1071941932861472780) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 118756651761676) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026924169) (lf 3424615) (lf 14026924169) (lf 14026924169)) (node (lf 135802102669479) (lf 117659824472116) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718232147) (lf 1071946881670430756) (lf 7718232147) (lf 7718232147)) (node (lf 140203773452463) (lf 90170020102166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269899) (lf 12885426211) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 9371657643955939688476) (lf 12953559197) (lf 12953559197)) (node (lf 53332287348821) (lf 1044949473161969744) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204444672215) (lf 882806689282687032) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 872488965) (lf 3195157) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 819750800632234030) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 1117015865775882304) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 7969876220142187741192) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 131951865233436) (lf 12282405043) (lf 12282405043)) (node (lf 990906280989769924) (lf 936833944174329870) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803301) (lf 9002749776382260445198) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 3195253) (lf 1220629) (lf 1220629)) (node (lf 171527639580724) (lf 112163071557696) (lf 171527639580724) (lf 171527639580724)) (node (lf 64327135043605) (lf 1130537658029604902) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 10067214358) (lf 7584161873) (lf 7584161873))) (node (node (lf 122606218043535) (lf 14228676692) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 8855220868584682405918) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627905638600) (lf 14496784472) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9372058511608756486326) (lf 108864805060676) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 136352529547316) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147973) (lf 138004682096667) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 114358336749576) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472325) (lf 3178833) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740197) (lf 139648580960286) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920481182758551566) (lf 882790749048438804) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1126030764498567338) (lf 6051207677487115059220) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 954862087519248530) (lf 3473789) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516123) (lf 13690847308) (lf 516123) (lf 516123)) (node (lf 48934106587207) (lf 891820488761327684) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 882795694166409252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 2031811) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (node (lf 1121530463204868280) (lf 134153572876356) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 698136016963354636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 6789140486433576091660) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879698046982) (lf 3490139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 105564793733166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078771788) (lf 1130512368188047382) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 69826572574799) (lf 107762072190996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118208171532423) (lf 13087522846) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 16644735060) (lf 2056363) (lf 2056363)) (node (lf 135804250415303) (lf 13154607172) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117027414004498612) (lf 130852890460196) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15369281669) (lf 774708756708950046) (lf 15369281669) (lf 15369281669)) (node (lf 112713432342661) (lf 7896026214343152943150) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 78074452492296) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443547838) (lf 134153707094086) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 135254426697816) (lf 1335429)) (node (lf 127005875364007) (lf 918828892922937388) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 7896107282434980642868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876647) (lf 7674593206973476683784) (lf 876647) (lf 876647))) (node (node (lf 13490004101) (lf 3408193) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664227982) (lf 86871887822876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 1130538755796418572) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 134149814779916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1712269) (lf 3260777) (lf 1712269) (lf 1712269)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309199059) (lf 882796796832153638) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788341934) (lf 91269531746326) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1279055281468424204) (lf 13423108168) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564735) (lf 7084369465202851627036) (lf 1564735) (lf 1564735)) (node (lf 1549291054346977364) (lf 1071971070926241872) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775308983) (lf 891813888537444408) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1409392645) (lf 3277079) (lf 1409392645) (lf 1409392645)) (node (lf 127555698196616) (lf 900815593925050414) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333745221) (lf 1117010368754532424) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 107761266884616) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932933) (lf 3457353) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308953267) (lf 95668115193886) (lf 16308953267) (lf 16308953267)) (node (lf 990904631520952460) (lf 1130531059349127182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712016101) (lf 101164599672846) (lf 16712016101) (lf 16712016101))) (node (node (lf 46731190509573) (lf 3162487) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639157) (lf 123158187999296) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 882806692436803640) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124957392) (lf 6789149506826970382372) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 15100797085) (lf 14362894422) (lf 15100797085) (lf 15100797085)) (node (lf 12819292319) (lf 1080950779504345118) (lf 12819292319) (lf 12819292319)) (node (lf 1117015867454554312) (lf 1071984265065775208) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905775456473) (lf 8781587035567761784900) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315234853) (lf 136352529563702) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614601) (lf 1130493675550572552) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 1044909887589253128) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 3293523) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859493557) (lf 105564659515436) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523156041) (lf 1130517865612050452) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194661) (lf 9076473705580984451092) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 131955086458956) (lf 1548467) (lf 1548467)) (node (lf 48934106488855) (lf 972885282054144068) (lf 48934106488855) (lf 48934106488855)) (node (lf 64329148440629) (lf 891802893421166628) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 16375832692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 25502318700) (lf 936857581392625734) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 10134610055) (lf 10134610055)) (node (lf 4228243495) (lf 954873085252239432) (lf 4228243495) (lf 4228243495)) (node (lf 8560262142083443769480) (lf 747682759690207244) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 90169349013516) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480971) (lf 3408225) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508531) (lf 116559910174766) (lf 65424767508531) (lf 65424767508531)) (node (lf 132505178579145) (lf 137998776500246) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438324271) (lf 114359142055956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963857191810515078) (lf 11677319203) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 16644751446) (lf 4362575925) (lf 4362575925)) (node (lf 118211661586583) (lf 1130522267014070342) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027413064843444) (lf 7674737338654227218470) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 125906229436549) (lf 878307491057238046) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 9371765740242601426990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556769360) (lf 7674512142180183867400) (lf 193520556769360) (lf 193520556769360)) (node (lf 3187075) (lf 118761215164496) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 13959528528) (lf 548869)) (node (lf 10847144912193109418018) (lf 1008895937332641822) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834058006599) (lf 9371846805035894243374) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 7305586267904576503816) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 112155421147203) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181295691) (lf 1130512367516958732) (lf 7181295691) (lf 7181295691)) (node (lf 108203214782563847118569510) (lf 8560181039900245147660) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 139649654702126) (lf 65424633258007) (lf 65424633258007)) (node (lf 132506252353737) (lf 16845553686) (lf 132506252353737) (lf 132506252353737)) (node (lf 110620845065368920025317422) (lf 134150351650836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 16644964464) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 1071965573368102982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975162423) (lf 118758396592166) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1597575) (lf 3195149) (lf 16375513196) (lf 1597575)) (node (lf 12416508041) (lf 954870334929666092) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 942147) (lf 7231952413996934955016) (lf 942147) (lf 942147))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 7583834157) (lf 105563585773596) (lf 7583834157) (lf 7583834157)) (node (lf 12249124497688531386380) (lf 747682759824424974) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1621353597059760200) (lf 6789140487533087719438) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5570207763) (lf 3244397) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 1130522264866586662) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 936831193113559062) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302559) (lf 13690830915) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 954848888547295260) (lf 4228309039) (lf 4228309039)) (node (lf 123709622509769) (lf 16846028880) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 12348915768) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 1080971124630487086) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1080980466318344270) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 9002902895471056437256) (lf 1990819) (lf 1990819))) (node (node (lf 10537246859) (lf 3375437) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523106831) (lf 10403037198) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712016073) (lf 114358739402766) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 13422411848) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834406084) (lf 1130531062167699512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 91270471270436) (lf 7986913395) (lf 7986913395))) (node (node (lf 15101075613) (lf 16107044899) (lf 15101075613) (lf 15101075613)) (node (lf 9371810785588483047582) (lf 8855220876281263800364) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2056413) (lf 16846225512) (lf 2056413) (lf 2056413)) (node (lf 136905641107641) (lf 972885278900027460) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 107215269249088) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 1130522262853320712) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 9003083039456151584776) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3424599) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460773) (lf 117659287601196) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192783) (lf 1130538756333289492) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 738671709997269012) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777044239291965458) (lf 3539327) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564843) (lf 15033172046) (lf 1564843) (lf 1564843)) (node (lf 12618104419557713788998) (lf 138001863508036) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905641320629) (lf 8560262117887677497380) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10773348927598900822020) (lf 878307490923020316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505150469) (lf 1117009267363840044) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832803997) (lf 630578721870413832) (lf 14832803997) (lf 14832803997)) (node (lf 210015244697710) (lf 972886378411655238) (lf 210015244697710) (lf 210015244697710))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 135253889826896) (lf 155659)) (node (lf 12282355879) (lf 783720904101576748) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 8855392014166615818286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 6125057697579801018376) (lf 15101305041) (lf 15101305041))) (node (node (lf 1188989884648439812) (lf 3277113) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015105872015) (lf 116561319460942) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 1130522263121756172) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 936825695555420172) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171597) (lf 3309923) (lf 1171597) (lf 1171597)) (node (lf 93696104730989123407855638) (lf 112162266251316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 1130512369127571492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 8560027923010472411158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286299) (lf 12215148598) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 711654508266242076) (lf 499741) (lf 499741)) (node (lf 9076798002144061472918) (lf 1130538759688732742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775538391) (lf 130853024677926) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 1080971124496269356) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 1117010367546572854) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 101164197019656) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 116558702215196) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 1130511268139532302) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915977) (lf 8560027918612425900046) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 3309935) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 16644489270) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 137999850242086) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 1044917584170647574) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546511) (lf 1597518) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 136904298930389) (lf 1130537661385048152) (lf 136904298930389) (lf 136904298930389)) (node (lf 9372063017957968232630) (lf 7969885260326791331908) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 900818892459933748) (lf 15771984011) (lf 15771984011)) (node (lf 99135754491495030974873608) (lf 1144037459110920270) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852597349) (lf 936823496532164616) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3408207) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197523471) (lf 747682760227078164) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960523) (lf 9530343438) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 1116998273120780468) (lf 131954818023496) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9003002017000365523092) (lf 1130538758749208632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 2031651) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 9371756731943835041836) (lf 12953559225) (lf 12953559225)) (node (lf 2056415) (lf 138005084799084) (lf 2056415) (lf 2056415)) (node (lf 1121531563521802424) (lf 1098986069003436100) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2617434119) (lf 3162411) (lf 2617434119) (lf 2617434119)) (node (lf 103365704237196) (lf 1008911880586788928) (lf 103365704237196) (lf 103365704237196)) (node (lf 128106595131529) (lf 9127026696) (lf 128106595131529) (lf 128106595131529)) (node (lf 1099005867796758692) (lf 6051171644292049518604) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 43432789794823) (lf 3342681) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857885867424759956) (lf 139649520484396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 1130504671606538262) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 9076626827968315326484) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 10603487262) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 117661971955796) (lf 1466523) (lf 1466523)) (node (lf 119311441748167) (lf 1130537660042870852) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641074869) (lf 9003056033251550101540) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15369347237) (lf 107212853329948) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 1117024660526858284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114603743) (lf 7969633025762309292040) (lf 17114603743) (lf 17114603743)) (node (lf 140204310388959) (lf 1098987168515063878) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 14496399448) (lf 1106053)) (node (lf 15503646887) (lf 864785697394393132) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 1117024660661076014) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942181) (lf 9002749773083725561864) (lf 942181) (lf 942181))) (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 1071961176664260774) (lf 136353670258772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162635) (lf 1130534357749841932) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781959) (lf 1044912086612508684) (lf 16577781959) (lf 16577781959))) (node (node (lf 1712271) (lf 3178857) (lf 1712271) (lf 1712271)) (node (lf 135802102669463) (lf 123157382692916) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151123) (lf 11007123492) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788374758) (lf 6789149499130388987926) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 7084324429206577840156) (lf 12685058221) (lf 12685058221)) (node (lf 48934106603593) (lf 1130531063778312272) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204444672183) (lf 107764488110136) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213028) (lf 864786796906020910) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933703852101) (lf 1117024661869035584) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 3293511) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 16644276252) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1130517865209397262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388489) (lf 9076536752677232869390) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004465171) (lf 3228021) (lf 29139004465171) (lf 29139004465171)) (node (lf 171528109367350) (lf 12885540928) (lf 171528109367350) (lf 171528109367350)) (node (lf 12544308436063486623764) (lf 1130538757541249062) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192074449) (lf 130851950936086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140077751713934) (lf 14362001443) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 9371765731446508404766) (lf 12953575583) (lf 12953575583)) (node (lf 1117015867454570708) (lf 16846094424) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775554793) (lf 7969930296323065118788) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 7315234859) (lf 878307492667850806) (lf 7315234859) (lf 7315234859)) (node (lf 110514274869385) (lf 698134917183275016) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 8560262102494514708488) (lf 7315693637) (lf 7315693637))) (node (node (lf 11611119757) (lf 3211601) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740181) (lf 95669054717996) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920481182758518798) (lf 1130511268542185492) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194667) (lf 6124994653782087483412) (lf 7584194667) (lf 7584194667))) (node (node (lf 954862087049461892) (lf 3506557) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 116561923440716) (lf 417835) (lf 417835)) (node (lf 65426915254355) (lf 1130512371275055172) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007157) (lf 107763145932836) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 17046683683) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 1728667) (lf 15973179502) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 135253084520516) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 10134560903) (lf 10134560903)) (node (lf 3154468903) (lf 918844280247222339) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 698139315498287116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 7305649320498383061004) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961593105863866925062) (lf 3539291) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078771784) (lf 1130517865746268182) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826572574767) (lf 7674737328758622568468) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 11544059948) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 139652204838996) (lf 2056347) (lf 2056347)) (node (lf 119311441649815) (lf 16845930564) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117027414004367540) (lf 101166210285606) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 99517413499013) (lf 878296495940796446) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 8264961095818015064110) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 6051198663690790535176) (lf 17114587295) (lf 17114587295)) (node (lf 1148555359906676926) (lf 135253218738246) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 15570141288) (lf 1597573)) (node (lf 8486322024707295297670) (lf 918841537910636588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 8855337974269622157364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942183) (lf 7969741112153366380552) (lf 942183) (lf 942183))) (node (node (lf 1646729) (lf 3440961) (lf 1646729) (lf 1646729)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 10403020812) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 6051198666989325418510) (lf 1908841) (lf 1908841))) (node (node (lf 1712265) (lf 3309929) (lf 1712265) (lf 1712265)) (node (lf 135802505322663) (lf 105565330604086) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916691) (lf 1130511269750145062) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 101165136543766) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537312397) (lf 13422362691) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 864776895597117468) (lf 4362592311) (lf 4362592311)) (node (lf 1549287205854937160) (lf 1130534362313244752) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310421719) (lf 108863999754296) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483134469) (lf 3326231) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 900827139535339566) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 9371909869724328706120) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 7674737322161552801800) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3162443) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 990906280989720716) (lf 85221681496078) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15638241481) (lf 107761669537806) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 3211639) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 131954281152576) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311307415701) (lf 1130511270958104632) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175186128) (lf 7305658340891777351716) (lf 16175186128) (lf 16175186128))) (node (node (lf 1581215) (lf 15033172003) (lf 1581215) (lf 1581215)) (node (lf 17114325175) (lf 9372026940224896368670) (lf 17114325175) (lf 17114325175)) (node (lf 190221015138330) (lf 1130534363923857512) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905775456441) (lf 9002947964452679057476) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 1144014371850010678) (lf 4094009357) (lf 4094009357)) (node (lf 128107668906183) (lf 882790748243132424) (lf 128107668906183) (lf 128107668906183)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3342675) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 109962706092076) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412365) (lf 1044920335634071572) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722662989) (lf 82473304375316) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 30238650327059) (lf 3408255) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 16644669516) (lf 1548459) (lf 1548459)) (node (lf 65426915254295) (lf 1130522266879852612) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 9002902910864219226148) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894275589) (lf 711654507528044572) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630403) (lf 8855355984270085161004) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 16846323828) (lf 15101305045) (lf 15101305045)) (node (lf 208914994790460) (lf 8781587036667273412678) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 1080973874818842696) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443753096) (lf 828747552983023628) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 91268860657676) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 34638441930791) (lf 117659421818926) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 1130534358420930582) (lf 14027432137) (lf 14027432137)) (node (lf 61030076637231) (lf 972858890620960788) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 963870386419851410) (lf 11678277678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575917) (lf 139652339056726) (lf 4362575917) (lf 4362575917)) (node (lf 135804653068487) (lf 1044943975603830854) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 900806791725080606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556769360) (lf 666607518889443336) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195139) (lf 1044949470007853136) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p35264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22da454c8a91296206c04851c7896612b42ee51c58af6177286dc3df0d16117c86d478d8f1a192218fc067234d0c6e18d831f06f1470e44c8944a383252c484862a927b252449e51bf800a05a28a0c1cf00ca025634191408127024c0008094a37b0f5401d83eca377154c17b8180a35f0f748d751b9908621328dbc24d06f144ae89588a8a36b00ec88b51b3839e1a0c184820aa35f01648d751b1839e1a1410551af88d610028d6c27f041146ae13a810aa353067c0289100a34f0f5c340855b08212486490886ca34b0c0416791032301468e00b80270cd214f420051a191f221aa8cfc5cd0969467632686a68c7f1a443da863f0e3d466e3539199a21e245a8cbc2810411445e1ea865b0a5e0fb22c7c3df08ae445a2c6c58d0b96163a858c0872161465628d858aa32714c41f651918cd214f488c504987ba41228c7c3092301248644c89210d4546362ae8b4aa3171a042b28410a313458c0339187923e4616048918391f22082195c69700f61072194c32906ca0caa8c0c1cf22ed45fe0e7827f041203d48bec86710672504419517b8aee10728bcc01702f945de33c806f041545d63a787bb0f61105e1ef8416a2e7073c0928301041645c60b4916f90d245b6496883ca2d7020420d51698f2a1e5c0bf42f583e2053c178c2f506ba0bc28b3c18b07621fa481d81a8830715d420b417f8306008c0bf51658f2e43723bec12b02a11dde3be86310eed458e33b86a6a2c319b40ff453b8a7617728afc6690ee9087e1de83c1043d45765618abf06622b028adc3bb06454566095817ca2af226449041e5839a00fc13181e4a2ab04ac0ab47b3829a0bba3d7c7af0c721eca8a9c1d722a31a6410f514f87ba177c2f08402a29b259c44bc359114a225a8a5c30f22932584443c947110d451e3d687ab0642162228ec51d0ea9451648c8935929624d28a1c1d9048e00c28a0c303041544fe13a8718a27b0094324513b8d0a103e1eb840ea2730f5c0398410a26f01940398e46a26b217449cc92d127144ce15a8378a263075c34a8648a25f1c7440c512d811e216642c912b9296206a894c91b10f7250443d51278d4a0824892c71d122d236e47c88daa247252443b5121a21e235288fc08f223b22c44a48818a237091414a48e1928e238288cc3dd08da445e0278400a22b19243ec87510bb9444e23586c8929f073484581e8901f253c40788fd0c0144461c083cc87d70f541f5510f929222c2886c1cd03c9442e34486c8a2130f54328843907d5441e414885aa20b194421e86a6a2070cd44318949111544060958152a1ff17dc1e287f6a1fb17941f884b6a1f71f5c2f987a90fe943e60c583ad01e606aa87bc6c109fa1d0a87ac38d0dd61f8a879c90112062282878c7d707721fda2b5c56b21df2044427419b83121804299819a82b7139c37a900a82ab055400d815a900301641fe47ff802a20043ff441f810a107a876c7d70f1a1fd42e58754a1d7180c874c7eb21cf256c47d441f87be161434b841ea1cb0f0c3fc50e38cca0fea870c72b0ce61aa286fc65303c923b61ef88eca1bb0efc3f950db8aea107286cc5e50975435e3b787d0a1ab0ad419250d380b2055a868d0bf1119433e4a48916a19b04ac0c047f98fae1fe2447c92d111d10661ef8418a1970f740ea805b0061432628d85dca18f115485d50c5848a09a241ac94b106933066618cc10bb9430e85f8918a18319b402d83fe915b23e445650bf9296216220cc57708b2106285ec45b21771a3485b48ed8aee116420e412d825a0de2430c05705d2055a405c80b10c102ce0ca80b291cf24b4476484b91ce212a85cc3df083142de1ef841aa1630f7c85850aba156212a85ac6ef0535134e269885190262142859c7d7043e1a5434c87f8a1631a6c20d50af83ae087a856c12b02f5233646690ab92ba23ea854c14b028a00c2853c245053542962f28548a1471a5c850c3df083d427e8468602a13b0f7c34d841ea137075c34d821ea133178427d84b6a12f22ac414c941105142564ae88cc906f24b441b49279282249a849c94b1151003600680010cae1bb41f58927128222aa848c8fb11cb257447248d3908623f2409c81311a5423e47d8602a11b410c47e48e792ba2532408c81111cd422e45688f910bd42261c99066a10f1b1c23f5085848a417a3f9c7d70fe5420e454894b12312206440894712a542063488716a0ff091414b507d8d161b2283dc62d0f5941e631c863f0e2d41de316862f0e2d41d640a8956a0e702d483350718d221eb2837c38b20a941b64ad894ca0d70cb41b6829ea0d307640ed8378a0cf0914137506590c625244535063891e1772825c39f2095418682683cc90df2274421c95110851ff63fe886f0485417e0f5839704d141761f083e30bb9416e197830ea0b304d43ab854aa0af0f7c34980850835415637187e2a0a70ad4828c245072e0de2827c18903354136821889ca0970abc18750498cd21002451c8570e3b2524431471b8e3618dc38e4817902e228a483c7fd120e18aa823c12b0061411628d854aa08725444a75041913640fe4ae884aa07b062c37a83b10fd606ac81dc96510a7240c429495b92ba256a81cc0b504dd40de1cb826a908f256c4ae889a902b2054423503589ce180a819c1890702066a818c18b074606a2817c48d096940b636a83730bb9) (ReplayFast.packedGroup 6 0x462e8d091b0a31301dc85c8f631ea601dc85c822b1ec6480475c8119045646228bfc27f22fe46c28c4cf470d0a09fc104917f90ce20cc07b80a31cf9444e13f80a30d0a3d62885c255058621c27b0ceab1cee028c79f827f00d6444c07b812b1066060443382f704093b8e03b90b91dc63d8c5a38f53898e3ae2772c49d22113b8e03b90b9065e08dc7a98ee509ca138c771842d098e3aba771c949065e3d6c77184391ea246441788f5f059e3d84190817f1edf070458b4f619eb63d7c3278f610f9a19d43a3910b0b713d4e4a49159121607042da85bb0a821f32772c32f00ee42e44a49189085a108c7728f5323220bc48bf8f6ea31301dc85c8949065e3d6c77184391ea246441788f5f22ff0b3c588510b8d46149c8855147a4023ab47a0902d8d0a09fc758d02d227539be33b86a9122e246c88788d9081e13cc0368e6f093e3ac28a2c64f0d55449e35e87bd0f861d5432451139d563cfc7718e77039e09fc035803d014603dc418883310ce081410482f70c42060409187fea21745143b150df846e251c4a440c7818e00c2859d2130d0a09fc816504ba0f21eaa7b3d07722153d6607b917d041125264a48f59085a3d9a816c8b910da08224aec7351eb525460d382f702fd252e41b80149293110c2158f5a928f1a6c20e49438d1a10724a0c699228d24c6035917e925b10d48c449158cf2449a489c06523d924460eb90b2921f1f6c816490d87ba466a485c0832375240e21891fa92031c9c8e548f980ca46b230dc06f0c3523de1eb918a91eb01cc8ed48f3839a437a478c665222506ae0c581aa83c707340f141e9839a07a20f0c1cd03c1079e0e681e6833b06240ce4199831206621f4c3d507d10fbe1ea83ee914b0cc482541ad831606b20d4c18b035108360e7820c840b073c102441187ae1042104c1cf0411081e0e7820688270f5c2094855914a2152424c8a5109122fe48188be9197240c48048999206232a402c8991009202644c8808905b226441648239132208a449c8f9112521ce47c8872900f23e440348b791f222da415c8f9105519864988660919324c446448bd926222f2343c9470d0d22564a8889490e3254443848c192ba2302441c95d1105237e496894290ff250443f42439282090a46cc94111b10ace4a582b2901b252c40648279296209a43ac94910e91fee4a487fa8d0f2454343466192261982315c9110c552376487862a918b243431548c3921618aa2dfc8f70b7d230647885be917f23d42df489591e616fa28cc8df0a31224e46e851889172314245487f9182122a43ac8bf091521ce461848a86b322541ac487191260d62159c87f0565090e4398242901b21c4121480590ea090a024c80d0091005640280149007200c00a47fb8ff60052403c807002920264048014a4271a1403984c7081d48463498416a3bb01b48ee51b180e646c2195c3df06550c7e219831ea2d70f7c8b5421f83ae087a8b0c1d522c114763ec851c83cb19640f2513b80e644ea400c3dd100110660428418a1c70f7487148ed810a23b2099c19302651d563ec875484a3076412847f18fae1fc23fac7d70fe91fde3eb87f689270f8424941a5831e06920ffc1d503fd0ff61ee83fc88070f7420146d58fb61b5220ec3df083906de0c881b6a41f0e3c3f043ff87ba0ffa1fdc3dd07f545ce34b9172a1f70efc87d50ff8fae43fa84dc087213543061ee90c0a40301b40398ea4a33712c41ff519386da0d9c192440d8cee0f5c8cd840c84e710f48c9420b8cf2073c900820a84db09b41af8272a2ef115c85b516f80de073c8e4916f22ed483634b90b6a41701ec85b520980f6481e34990b6a19f11841ef85750655218e33b8863219e458a829c3bb20a546ee095920691630b040ab486d913221b2431c1cf07ae218c458820b23761042903c3210301481624784ba907f1d1c2b28309107d449e0e782810e56449a8e1c5f321c9464e02291052106464a41fc1690f16470c41f5203880e2c42900d1250d4d47fe23f90b683071a5c0c1519387aa19448c951f7807602422a1c3d723ed14ee2a1853a87db0f541f651e78f8e479a8fec1cf0415473e0e78679239d454604181d7064245428fdc64f22c547e601b8090a3ef15742085197839e465a8fac081214147ce03e8180a13b021c84e51579046455c35251f1a2ae208a8f7d12f011547162bf91c49043022c1308821055223e443e517b810a45ea8b9c3df010a161420e494580de45ca49fc5e50a9524262cd8b74802719ec365878b127e25144a58899121220fc315801302d124964a58924a3db0c0c8818094905f252441751cb84c2195c25091caa2e3019c0929170a3d7448c15451e98052042a8b8c3090aca45c48d842ab839e0aaa8f3c53d0b7146be33291ae927721b43b18899127547960d7817ca3c7098425080c0a35f14fc8d7489192ba22441ac483d907a24b440f51e1872e0bca8d6c1cf2359477e3a787aaa3bb19f4267840ea3b70c048d8441b87be1a34231841aa3b345f407b51d78f16470c43645518f3a0ca22a6c54d0b8615428e6c073239910061ee8400a3ab03dc41988b4a3a718bc38c51d18942098457042ab84120aac891d12310c520e64a488388c37186c30a91cf8602082a8e6d1a7234202560e78094a3971b2c37651c9824a05a28bdc68d07be117c8bd51a1a342)) (q (ReplayFast.packedGroup 6 0x40ec0d552718d2e105a440c7050fd50b4e44082d2a4df0db4135526d917e25928a6d14d0fd949ae1da829aa4d31e243f45267820a0a6a422c8c91089499634b920a913322644ab52638a821dda78cc15d0efe0c9a70dc20f0529381e04290b89c0b3c64703807300e23812703cf191c3601bc7034f1980c601940338f18a23b01942198685012244742084f4b8cbe4802231c4631e95434691282cd21a13f3e33186651f9d42ce030808a834704ac02890b282b301440ac818f03461772823c07d208d49863428208a4bf44b4900524da4661aa28f4d24d03fd412e03f904a830b0bdc13a81af00fa47a40c251e580fa479292ec39b02b1496e39a86a4a4b30f142fb87f4a4af17bc3fa52558102481a929c1af030924c629a8930a4a319b4232890ca49f0b040f3524d81c205528bfc037087e45fa91bc66d246d492e2bb90a0a493197416892489163197c458524983ce48ae915885ea48f2da426f8b80a48b01541fe44f788a613da2c0c5812141490e3299200a48319b402d8402a47f21ec154523d8cee10d401c86532461466e32986730e56466c900523b806a018404752398aee114c4a3523780b6100286fd0df03cd48d6228890ca467247c8c18092a463461c352522f8cca119c4864f5380b23d4a486c05512194876332921ca32f19fc8cb522d9032022a863c087218d48961669224a457460c0455229810a42ea913c65f07d5116e346845aa44b19740f35223891a1b52910c2b5064d43468688334a1bf437c0a0521f811e44bc104445b88b645aa90ec45507fd486e39a842d0d4948663fd88250181480e24a850e92a301ac4a85201807e096c88651ed911e0ce28efc06f060247f28edc5771ea14766023842703ce430c8b151d5856a0eec1935129855244a435451cf8b82162a8e5c62d216d46ee06d84b8a33742fc48c86a4a313131c8dd518180e61a148cb517f8a620fb28acc65f221a422c1f6441b80f6106a8a3c07b2175437e41b885ca16715040ab50978052055a458c04707da079c29388b0897f01948fc44b98972171425f504b85261a54857502d877a0c9a3a9c5250ea604ca2a1c0710a853d6e47d86009e9b03dc00781689e8b0ecc1e848d78082127446b4e6f8c02225447e48d789e6235c46a9093221e39ba12fc09f04bd3d0e03691dd050647527a0c2bd0a3903ee126864881f303ec00480f88da70a0c38340ad8da602b41284f3f8d22412a79ec6570146010413080c1212e0faa787c1a71e1b17ec0e54f0b8a8e055a772c82f01e93ade24d91089d6b41e43da4eb380ee4562757c69321413aae03791ce9d4f23044204ea180d642ca74fc3050abe2ca2195c5e109690aae328820a84bf3ae4195825f00f2251c7b282ab1ec539ee0a381329cf3193c353494980823b9212fceb906563d94155825e9263196c1f6425f84be3d2c7b1425f84be3ae227bc53f0801097e7a8832b04be3d9427b84c71e9913de4a48069046e046473c8b4b00d215942ae914712623d0c7a286770f821cd420785bb116a17ec27b4931a33605944984e799eb63cfc73b867912a3028c73c49499e16131c816432b9eca39ec1958ea500f2251c11591da8657097c73d8ea11eca25241958f4b12a246bc74f91911d6a3aac34282331d4e0bc4167920312890cae8ed8eaf239601ec19591ed0cf2464475b8eb31d6a0c24394864f1242460273dce7b045639ec03c89471eca3d8c2168f709007200c07b4ead809e19941ff4e7b9e8e39ec1198f4f1eca3d447b184c704be3c5403483011ec604648bf4e7b9ea23d947568f0d1eca097c7878069023239ec0518e79098e3d8a786c6790d0a3d6a756cf3f085a3d0a73dce7b085a39da73cc27f1eb125267b289491cf246247568f4b08563aaa4a4c079128e08ac4a44e799eca39e47a88233129139e67b2825f21be3c3479e8069023239e40518f630856131c7a0827f23b223d286fc07b1286437a816cf0900d640b478551138d161edc8ef48039066200a835c5e51ec315242e984b68d57236445546a98d56185435446a1922e1a827a9c54520913d4603d90b89e9701ec4a14e799cee10ac73c4f498bee06da79ecf4908563d2a786cf0d08563c2a789c48f0165343e6868d0f0bb93c3e787842d1e153b8e1dd906a9d530c041818f129ceb201c4354e6f87d61854207495d84c23d724a8ceab08463aa2498c06d242622d4419827f01f5097e03b8f651dc642e412f822b04663cf47538f490d0a01ac13f84c71cdd097e03b90b91dc63d9473a811904be089c7538f490557131c5a3425f82ba25447a98f5b1d563cfc4ae8e770cf201ac13f921501460aac4338931074621ec0d482a9207e097c44d83cc9e9b3d6c7558f3f12ba19e490a871d122e1a943268f5c9ceb01dc85c8ee31eca25248ed8f4d044e046488984e5098e3d6c79f8439242a19e47a8871d23ce245c7af864f0d4539be1048867106603dc05181191ce925467b089511d5e1cd47374951a40225448168e6f1e85444e8ed8f61085a48047a191131cf5485e33b840ea42b01ac13f917d8cf208224a8c95d0e6a3d0c342917d12a2466a27bc8d909ed47ee32886a4a3db1a4c20e4f4d9e9a10b47a451db9d5e10b475551cb9d5e10e475451bb8cee1cd4207912109ed462675684431d5d45f6035827f041245f407d4ee39eca4624771519ba276) (q (ReplayFast.packedGroup 6 0x13546498dc91aca12746cc89f725fe045c14d49f78506045c65f44d586c20dcc13785c90bb606540c98467219612f40ea803103ba061c1b49305052e1352233c18706c20dcc137819306d206542338a29108a319414d829703ae00c41ee89f71452063c4f18c931a2602f45114c659452064c0ca92ff18ca13546e48d13050200fc69681d70062288e986930f1b71135697f81950322042c0c981951446075c01883dd09a9319697f819503223254141810b18e928a651492fd1925119e0c3836106e609bc2ed819306d217240ca84bd07ba00c40eb82971432288c97f8a2908ce324a514c25b04c2344a511ca23050609fc6984a238bb617442e485d7194e0a046604a19832a0644085446798fa31d463d827f04ba4bfa0c3c18706c20dcc13793090bb6064c2e4819508ce09741308c7b03aa432c01884bd19020f7c6428a190dbe32243998423151629e404f86c508f1286613083df190a06540c9825d18f6432c64085c90bb612f463e837306d2286414a8c7504fe1bac5204a1980e61a1408a8c57007610a424cc1950322042c13a921e88cf0d841b9826f2612061c23385c90bb612f424c884513ef045c36f49f587460f32422c193032a287450f80308dbf1b7c24f849b19011b7e64484a11ab112661b9819306d206540c8829525fe13540188a2113ea126450e44d58322288c50f89f7093303cc65684a118e9119e0c3836106e609bc98485db032617240ca83dd219600c431e8a210932119c25d8a1d1422027c210818f13c2190c31e8647032606544228a2d0dbe13846448c651eca35e405e930689330d841b9826f032a064c1ee80310c6a4c242ed85c907fe12ec0ca819307ba00c40c889f51442432c1b484990472045497692ff01e6331a24cc6430c7a0dcc1b4873708d31c6408b8294830f0d841b9826f2612176c0c985d106d217240ca8c931a5a061c01881d50c6a18f43218d1304b613546b28a111b06288423483ff143212ec20384991452219485f92431b721cdc36487170f2a1fd2234c1d506c20dcc13785db0b92338450e84bb08cf119c234823899c3190c31e864703aa064c0ca809f047221142338a2d09c23662508d0b708ae115411c44d586c20dcc1378d2d03aa344c649825b0c7a176c2e483e51e9612f442b8a1d0e3a12746cc84991b0642dc85e809f047112660ca81910d0a01cc24c418786c20dcc13793091a5a324c377819503220f741ef8d651b0601043428073030e344c12d865f221a135442b41879a5a0f7c6c180730d0a0f746b280410c6606540c881ff030e36e41188c690852023c40c84d58e3a12668d68209235632fa0c3cd2d07be360c039868507ba35940208373030e063c1b484270ca233846e688ad116e0fb41f58949081e104424c8513112a233c26a80e504fe0a544f280bf14213736342886b123e485490d8cbf022a3662670c3dd1aca0f7c6c184270d3e34b4039804118d208ec16f82e1011e33846e6881b212624c2984c193032a075c01893091ba14c3e1ee8d650cbe01041ef8d83045631a42149306a61b0f7c6c183dd1aca109c4798a1b10be027c8c18c692617019c04753098b92176c1ee84bd260a17242ed83dd097a097450f8c9f07ba12846ba530780ce497a982c3df07ba4c141308a1f0942127c6ac8d0b1aaa088c1128c5f1ac210d43988a1b0a1628ba982cc81190a31ec32b8223044a315c648803b0882019c39893038cee48c2980cc95192619341b0837304de064c1b4819518fa0a5c14092ff04ba31ec0ea90cb006232041ef8c8500e6109c48a52ff832606545088a0f00614bf612e8c7aa30b06540c990cb190219cc0eb92fb00620f7c642842704461a9462b891f0076019c8c252fb832a064c8658c81009a315c22092f9a4661a9297bc0bf03392116362823903aa00c40fa8648894f137c05f819d108a129a97ad0610fc54bce2fa879d02ee162a978c39f06160f3444fc887113d4bbe3ed86d10bb94bb60ec81d705294bae0b7817500614ba60c48894a5cf092c14d52e587ba0f8425a52e38c7218b43bc52e191a6180296fc8d30c054b760d28f530971037606e81a4a5b7174c2e6858aa5b306ac96bd0ab0c014b567dc8e4d08523f6a969c20f05314a161af835b04224a12968c66b03fd4b3e1e1829d8f2a17cc3fa4299853a0d9c14c52cda4f643d2965c51311814b261078328a58f1c4495f5293a5261f8a962c20f23260a5a961c66703fd4b062f792bf87861fda95bc5230265254e1d88789256d23864708952a57b1bdc95dc3b10fd54ae62f990f0a4ff04d493f5149a2921fb295bc1650fda40ec0d650b581ca42d295ac7970fe94ace1078296a5631bac3ef52af92b64a0a956c76105a54aae3889164a5531b0c11e44a78906129a470c8e10a6d4a9e10d915aa54b0e943f452a387121d843f0529b81a64a6a950c24507860a6a94fc3b125054a7637b87eaa5370324018529983d608d294bc2b505dd4a562e684baa52722fc4ab52918efe0574194528f8a9622662e984ba89472264251528d8906128a169c38905a61f82945c887109d4a2638883c3052e01fc14d528792b61faa942c1030529238e42488e2a5071bd43f5528183d60bb293fc75705dd49f624184d4a4f7255c46585fca4f3036c137527790a2135275ac6911d6945363c482af229949d61d887e924e7) (ReplayFast.packedGroup 6 0x28c060400986c20dcc13780bf001231c464f85db0b92013c25e811f009e098436f8ae0830f22bc006c8230125002664f800d017e00cc1b0837304de00240ee84d500ce061c2eb8cbb143209d41498d290d0a082424c8865085242fc6b081e500b634422ebc0670e62193421a9302830f019c01985d1030e358402d8d11245607920c3c429030d1746398864d086a19dc8ab923a89ab00cc26a82611afe1cc42e8881b10f20aa413a8a19216632c22e8c64d0bb6064c2e885c90bae065484990bf03ca343c8658d55094211041f544d58bb6172434990b70842114425e84d5022e09846568cbb09421cc42858bde89ab061c6b087312476460c48f86a883bb002413080bf0066077424f86df1b2a016c3988f652486216c42f887b23060aa413a8a19216632d20eec1dd0bb6172425d80090112003405f803306c20dcc13781950322048426a8d951af24954210810b0526348c032867909311356130881c83bb176c2e484bb0012098405f836106e609bc0ee84d5103b1ccc3a18bde89ab019c2028089032606546ca8731247a10d47b28bd9219611e20eec067093e1b7c6ca805b0e6248f47b24009801a02fc01981dd0cb2480442f9183103a1de432c920110be460c42d882904c200cc41084210116002403080c1093e1352410c6592402217c8c1885b1052098492f923b0012030424f86df196a35e422a9254903b077405f90bd0cb2480442f9183006636443bcc067011519ce06080090115135665a92551af10776006868904c202fc019836106e609bc2ed81930b92175c0ca81dd1a2e432c02b866703e208bc25e84d515c2128436f8d3d1a3a1cdc032808b10321c7404a8d710e9e1edc3bc86c908e2152226ac5c90bb612f40c785d70a9e13545e58b9917ba1d8409f8ce289ab128436f8d3d1ada335439b82cf0dc22f32233c8a907d507761128d16830f128479e400d830e09d405f800d00660774393846718ae013c0268c81145231ec32b82a9221a42fc43c44678e4e09841548879124a42fc48081e508ce016c0278c5a88cf317c0268d0a83bb026c636400d86e60da40c38297053609d405f8033001a28a40ee8659221a216c43d82a90e4e375a006c37306d2061c14b829b017e015c0ca8193219609d4019800d08ce1c9c26a8821190210a433944d58e4e06540c990cb011e207443d82a904c2320432b9185044a3242233c275192a35a413082251b7a1cc42209128801b06540c990cb0012119c049881b103a424c413887b001a32548f18d68801b018c0338727001a0aa41308c8118ee321432b917f0d360fac64688ed0dbd003639386cb18f233c413084a10019119e03384210ce613542338d868ce710842338c8489ab1c9c13082a910f224944808d5508cf1a6c8b541dd8066176c2e885c90bae28a468a872714460aa443e91830126022c2108067147d061e05f836106e609bc0ee8a2908ce1c9c4f2890f18b6061c4948d08830f07744f2890f030e316c1b0837304de02fc2338727145200cc0ca8191144642bc3398a41103a21ec26a8a14948328a401985db0ba217242eb90b3011632940338d0f08b612ec7b2849f15c119ce019872718b6288c11e8d11062633ac031808b0ce6193439385db0ba217242eb881d230621ec48f84d50d4a32942108435147f45ac6874a238ce21a6c3478d0d1a22019c3268435246128560858ca4921f061c1b0837304de02fc0ee846714521c9c0f2885b10f613540ca81910216331a0c3c9e506c20dcc13780bf03ba119c51485c90ba2176c2eb890f006631ec62b8659221a215c38e818718fa1d160329196830f1b2c3938c7b0cb200cc886885b124e1bb485f891910be460c42b8839039a007400f836106de288c648868f045242bc63f8a1519021b7c1ea8187120e1d1432486630d72326417682cd1799061e33e8c8508b6061a50acc7f18f6073400e801f06c20dbc02c866518ee0bac32482cb0e8a28545e089070cf61c0c64d87a1179d288e33986a50842110421a84491902321464680592472251c84d8c7718f2154c17b89f780c647224f2c09b017d135614182a888cf28a468a8c950066079442f918308ce013c63685db0ba217242eb8195032242cc0858cc088cf32542ed85c9097a35a42508ae083bb0d841b9826f0bb6064c2e48195219612f40ee8d6923a232520eec5c90bb606540c990cb097a02fc1b0837304de1c9c02b804d032a064c865803303e20774130846718be135468e8929850219fc03282a92246082226ac1950326432c11082251ac219cc26a8845a466467226ac36906de108421a8447089235546ac8d5d2136251c34d88ed0aea0c9a233c261031e128432b890117862e645e58929050222b41f583ef027e333c62c82250882337a0eec727009a06540c990cb0066320462b865703ba31f41128c910ce64bea0eec19503220a0433f8065041221ac8c1810b030f42cc63a40bf86c20dcc13785db03260da42e48195030e119c0ea81dd219600c425e83df09aa02fc1309305192a32046428c7d26020a5c39382811922291c11886c518ae10a451f40bf87be17242ed84bd06e6063c1b48c931b9235946c18845052e34b41408a41017e2792422c67d0082088c1128c691b7210a4033808f0e5647c48fd44d586c20dcc1378467032a064c2e485db219612f40c38369108a)))) (q (q (ReplayFast.packedGroup 6 0xec499b534b856a0c8a99fc0b5267d4c361c7930ca69325344ad8e1aa68f1ab432453458d161fe29a1c68b0f594d061d88e1b02ca4c52627c6f9189d0b6616c8378a67f20546eb533d856a1e5c192533b80ee060299bc245052a41fc07286ef266e06aa99cc1f919e1454e11e823700f2454a99bd03b25754cd63cb9258a66714bc7cb53318f3a05dc193532f92b64cb28f4c5e723d11e0e24f87e28d431e0c3c389070d414cb64408b66a64b0ad498490530fb24c92995c2451a1f0e5c687523d826a48f2947c5e5251d24462fb83c512214ca61c187e0a64f1ea43fc4287850e1fb2992c2b520a60eec3ed821ca6471a443da532183d609b298fc76d03e60bc2670d0ff0e123382958c0b50339244648892b123d54c768da8966a63742c42c65319882a163298bcd69262b40ec0d44f199ad23c640d453138b86174c25e53118d861cea987c1db24c14c161d29304a16b4aec85a81aaa61b1f8c83a8dd6a52b170494a530b8fb609241bc5309872e07e43b682eca60f1bbc39e5305929a2564981cd55236948fe070923ea60307e43b682f0a5ff1d5c7a14357816a4362156c2ad11210a1e1ab828706194bf60c982b720a14bee1c792fb209d03760a480dca5f741d490752f78eae1f8297ac143029200c2976c3bf056a1b0493491650f2e492487d87090e1a49641928327190a44c4017817ca5bb0fc425c47b387321eca488d151122201fc66a51d38c5a474a958d04b1222020c0db529d86da0d7c1b980faa5032de40b28acea4ff0db41af82eca4df0ae43aa526985721d9c87651c38f2a470a930c2b7006149263b687cca2ff17941f8917f0a8d48fe2f481a4a47b1d5c17951d98f4e476291dc21102120a6291cc48d091e094207dd06901f60de2918c6c10e8148b615c8378835b05940d65159a2b20bca913c37920d2092432442d5872e0b5290fc1f904d900a60148180a43711fc23a807b21410b5613582d506f147ae2fb83c50ff147a60a681a485bf0e5c2f480e1034a0b7c13651e38e2a19228ecc7a10c9147461249222a2b716c48ad51c9873e41828dac8170799153690781350eae15328d6c3a3035546ae1cd80e104dd46363899222a3131c4439d518582ca06a28bfc5d3096945f637087e2a2c307cc11e515b87e2153210ec6490f360874192515986da09c28abc2d904e11e6e3c8879b0c9140b615a902ca28f07ac11e513f872e07e489ec24504d544b6385870f0c9144a62f492dca24701448f4511d8086492246bc42311ad32ee0218cba994f1a146534bdf80d62f7a632c06518c92f3633c8bcca1cf0e0c97a44a78716129a86fc4332615243e219890ea13f197c8ec42ab887a0aaa494c76f12513d661d7929c9a7b179c69e4f498c9e176a64dc65d1935317e0338c5e83bb00dc0ee4f43872e4a0225fc449097d3cf602391589d6301ac8d6489387b6224a28cc3db0a310ace0e982b2900b074440247fd83a21ff2121c1d1048520360e8880c90ff0f6443f448b87b2122a439c3d910e521d61ec88749d5b0e2c97b4e1b875649a26ebc38f0339373602392269b9301cc9304dbd887e46d2498c0451261160634985809b730e3495844f780b213da0c1c3df030523de03888f698b70f7c62d4d9988de3ab24a3c087128d365602d91609aff0ec481f895b1afd360e94f90e7206935fe6b481a90efe05742c54d7989da180a494c2b5029a24a26b8c94d207e256c0d58d6d85064aea6b4c3b10fd135961c788432086413c93f920e9ac3083c8ad4d5d8bde0efc3fa4d598bc214043094d55a07e256c0d483050fd134f60a6876f0a9534c61cb818f01ae414c2e381a499bf1b0c66f4d2d8e2243fa2b5c56b0351252e051803d129534a607281aa9a47180468ed0e70fd134561dd8e1a9a27120c2df4d1186da0d74687c1eb04d533c61cb8cf09a170e5c1a581eb19e349bc9404ce386ce0d6c13745618ac222523c6c7930f1933861e285f721fe1fd4386878c99bf035c1cd81eb0696417c11e836d012e026c1758143228533561e28f48997f00e4329892c997714cc1688140996b01948be48b1a12642fc4584cb188de451a656c0772199329e2a191a123bd3296349871699370b440f34c99802e42da64ad1a3216d324e1f8847e99231c5c3ca92709903197c6404c7f80e631fa640c0471901323634280730e3a44fc1044c89808e197c8864c85804e44f2640c3eb2116443263fc6851d6131f634288f898db028c6364c7ba13e1f8a63cc15305e531de08c800898eb197416890de98db09fc5ee922c98d316248c64c6584fe0c04859912f0409228e451910c98bf10a42074c5b832606540eb80870061316632f804718af44b48864bdf851619fc2648f5897bb073c417871d0412081407a862102be1fea5e7c6ab07d52f3632686a497970da43fb4bc3871e1f8a5e0d0f9173341041e64a7f885a4622523c0350bad290614091eb232d252e4a581409453011c32f8a291e9528fe2c58f509453422c1f54a23a48648fc42d4a1b88ae495250cc0350119285603291ef232d279688380c092530cfc1774915943629841538a7e921f019c88f831e9203206c04548a980ce48f243ec0731229208605184cf1e85207602c877c8dbf019c20845db8cea1a9a2e4d11f11ed07de0fb826889ab0c0c52544998ab64472004c0091ba10776031808a817f) (ReplayFast.packedGroup 6 0xe049ae53398cc64ce26b8c3a11ae143a68748600a8f715dca3d548d96a616645bf4bfd874a0e841cf8bfca91738d421c8e56a9130e343f0548787160672a42d30521e94d769ae819ca8d71994a3554838cd2100a83ad07521e952064218dd7016a0e5c137836d1ac951fe6b28dd706da40e2888c3a3222151f647e8602a8f7021420e5479a156180aa32c69b0c913e6e02a83fe9c53166c2748b568dab093c36a4e279c4e109c7144f939f2610a47cd5463a8c638d4a328e56a8ab51542a754778ba617142a554758716413aa39d43b12c9347668e8602a8e30d941ad82eca8cf0754a33546f8b6211f2a24c3a521d547a61cc91e89cf7147c73d42b985725122a36c4411f6d51ae02a8400a8d30e040ce5463a8c63f142148fe4a8cf07641355465884e3902a31c43508823ebaa30d23709713a3e02a84ba991f05742c64c6784ba096c7474a479afa323c6338dab148e36a2a2fc6630cce0bb2a2ec6650801516e59c8595167551661d983b52135515e2f484b4a88b0754a225455a1820bc2a29c3ff003a1922a28c05301c5513e06a80309cf70adc73d544d809e0ffaa25c77105d951263b4851ca44f0e5c913544786b61fe2a22c1d70469510e7ec8ff9086a392aa20c3bf0f42502a5ecc4a117b142ae85581a8a5af4b5c0d4543f860243429a5cb7d0b2a2dd203fc07d00fe4d2aa1ec399031e4986834926106f150ee4658602a873410c87a5437874650d630190ab035550ce5cc81aaa8630e8c96c53b196fa16645a850e78dd6439a014c02100511ec6322863b0f6142d64ad903f048a0eec85a51b9a78246e48c247658eca4ec2a17c35b0fe950b64218dd7016a09b2a15cf5920da45f2a14d06d0fc54a069408b2aa84f19ac3ba5425868a083c8c98d14a63f0d2c98f5423878a4cd414e8180a57f17cc95f430f855e0ea41874b918312062c5c8514b82ca452a91fc39b247d50861c981ec8fdb0eac3f6541f8bea4652a0ec3bb27a5506e3ce817c80af015c134541985765042a0bc3830fc50c2e13b830aa82b148c09983710bb9445634b9114a82709041c288708fbf0e243ef5411868a358284bc019212d07b61d981eca62f08ac3e9489f8776083c1d88d61262e0c92186c2af073e4ef444f830ca08341049de540f868a0c929e2d3c5209d4d1e35c9346a7f31e549fc53eb87724faaa06c35d04dd4f461da839327a1502e15e8324a813083c1dd9336a0ff083c1dd907ea63b0e9498e54078a4a1d528a4c3ab22920c42978c2af25e150169ff87eaa72b0f0431e86430e2e4e52978c33125e1324e81f895b216905ae36385b11925059e0b5800b02cd4f86827920f026a4f82a01c38922f950069e0907525454ffe1c7895f12ce4ff69db91b4a7f707540eb823683db0d0c1e840df83da037c1364c0b8dea302a9fcc5a523294cbe1d7932ea7ef25344208387209e0b249074287850e25329fac3091ad14fce12c8890a7e31b143a153ef8dde0a7a9f6c23f04020a529f5c34d07a14c9e1df9326a7d31a3432453e786ba0c9a9b3c3bd26cd4f96363823aa7c703940ae93dfa7be34529f0c75726e14f7e1b68d60a76f0e3c9db53dd8b621f528a5c3ab0f12452c70d53db826e04ec40453d984360a529ebc2bd27ab1d9428e53d3a07e256c78c836d21694f46122907312be213485a53cf8cce09b29e6c7250fc54f2e27e92dca7934e642e990fca65b0ebc996476b8ed61d948f153c7a09e3d3c9e2c2d1241d4f0e3b587d4a7830e1c09f904ea55b04fc95653bf913a4ef61cf83cca0e7210c83950b5876242d28c2c3a9230941ce8398dd6a7770f343ab904ca7730eac94153b79086410c827928b859e483a187c165061e4a2c0d453b58cc61dd29d9c23f11214ec63b5864880a7014c02882ea874f0e9c44d53af874a4a0a8f1c71323c54eb632981e6a757005c0a953a985de015c17653a7809608d26aac3ab1aaa21029d2c3b103514e8e1d88d54a7430ec40d550a587f2053c852539f8bca12f42e9854e9b9b10846e640cd84960334789539d8dde039414c539b8b46146c9ccc3f121494e5e0b992a6829305240fec1fd05e14c7698e87eaa72b07640eb8296a72717cc3fc5273a5760ec4939539184260a629c7c6ef0fcd1fb63c487eca71b0ad43b68767043946de3ed91b6a6d70ed49b5538b8a36168c9c4c5e507e2151a9a9c95b26a60ea40c5903f12b606ac18380e5112208fc14d538782e605b401853858bca4dc2183c3ab1ad20c1c0d4522d8fb248b2864c05100a60bc283dc5e5219103762f4839901b91d3e3a7907b0ee54e0e29185dca70307540ed82eca6630ef499853778ede179c9bb4f19876240fc4ad8f18a56b0efc95a537f85d619ac177537d8eae1f529bdc3bd06494de60428180a6ef05349b8435990a60d629bac25910e14dce4b287eca47308dc11e8079215d220e91c8378874f256c6b44287874e256c441828711214dc62d29044a6df17d40db504da09a483a9b6c39126a94dae1c883d0a6d3179425a53678bea05dc0db53658d2e1eb29b1c6c30e854d8638687f2a6bf1c2491153458d124d129aec86f079915ae289856aa6b7100c920805504d14d661da83d0a6af18ec3208716a6ab0ee41e853178efe057498b53538dde4aea9a8c38f209d4d3e290878f0ece49ba98ac3b1262a4aea957c3ab255d4d362138e3ea66f)) (q (ReplayFast.packedGroup 6 0xd43398065246a108491b91f9031b48ac912400f82ce1ef49178779006a1edc35e808d0d860ac433983110952125403292350d16149c1fc818d0116206c40f8827106a42fc49a888f244a47e400782c103fe094c1b980bf0182028417c84331b9223d46db8f2d1d9609d429d807d036a042a17cc0651b26285429d87ef20f21ed438d858304ea3c941808204801f003c10486150c3e1d8a007c33505fe0be413b800e831b149c3de87b7246a02340c6803500ca0f2c21983391fe10f2e01a90170673022c16783cb1035063678084331df1003e19c838305420304062818d001e22440a08841209d1de674a84331d150c4691a842107fe430401991f9244a217c8c183108ce73e1c2198f7e862300cc032808a82cf1ef43db92350d7a0234158922f0f7e392471286851bd2396c26d8421046a48dc8608e650a4e125425784a904c2059c70683111c0624fc9b8803d059e147c19b82f70bf247cc6fa45f99d6202fc4148866879700f41308827106a050400780c0866f440c8d8431198e231cc188853a82cf01cc2ae88f506022194434882722da223c473816702d20cdc2ce8005017e50da188c60b0b0606cc8b485f8856348bc210822b044a47e491a82b100b210041ff8527092a0c4401c922510b6217c41491830ef200e4745825b0ce50c46166865d1bd239940f2825b007e216c42e90d1124e20a449c82f7017e1d8c6fa862320961bb43938e6885633c1c18883cb1c0637a401e8c9b21a2217415891ec879700e492f92248623396c7f48f0100ce4472158c39f10ba24e441b88570cba08043bf925f18de380c6f483cb0a6632ec12d8763001e049415886231c1a0c448a8888504ea1ff4438525f90be460c42e883721be3be465d800b223948d680d8e6b08663fd250acf7f142a3fca90ed21d246a3fa42178ffca46b10cc2228fe2a43b396c72a842b1c9147e670c8f6b08663d8a477c8ef1fc63ed421b8fe89e0f0b2c1668f069f5710fc01d8f8718ca3cb27d2cfb5087e3fa279ececb087e3afa750cea11c7a396c21b8e549d433a84222843f1f853a867e4843b1ff938be282873e98db31b472d84291f9131b621284331c7923be4778fc908463ff2477c405085652d2436d49d1ed5206606c84b8835f123425d418584c608c47b5408d811a3cf43df87bd1f4a1af421081851c5e11142198fa31f3e48d422d9173218e3a0475e8f1f1eee00d40308c6c830b32c4118822b1f3e3d3c7bb842b0d0a3e8c9178fa71d02079442b871d1d62045475e408d9e7a1efc3db8fab0f7a1af40468e2f009e36642378cb108023e7c0c28f1f00ee08c41158f4f1eee19740d7812b10323a0490088570e3a443c8d8913905ee154c99d481999623e7c917810d1f463a8475e41af8bca3eac778893f26e2326c28f818110ae0bdc38e91b0830b1efc79e808d1c5e32c47cf87bd1f4a1edc7d5855d046208ac7a78f770cba1a1489c88b3117242fc43692011d623a040868ebc801b003445c408d8f7e3cf43de8fa5030a3c7c0468f9f0f6e3eac35e86c7035e52ac00688ee811b1efc79e87b7030a3c7c22a8819243a125403186bd23f23e8c91a845b1d023e9c75e80350146023440d88272427098406051f98d161edc3df86bd1e7a115440c921d09b647e42008d511aa6484c256925f0a75484e79e86bd08aa1edc3df8819080248742f29212a4bf15fc20b52138d7a1a2c25d9271217612343c78c84a3f3206420085e511f34dc420b48199f56016402d82f11de23d3c1688b0c835f149c299840100b23bc20c2cf3d0f7e06147cf845522e506163df8067035e06147bb41af9e7a1efc3db8fab0d7a1b1c36182251e9e197401c925f1d0248bc02a8fa307fe3e9c399825d01b62f6a0c2cf3d0f7e06bc40c871d221e44e42a986850f7e3ac48d88dc9030a3af20d7c067035e22e48fc8fa3245e23e28fcc06724263af408788f994323a020d7c68510da06bc47c8ebc835f01f443681af00ce47e48d88ef105ee42b2a55c55d0b3d3cf63df8f970f7a3e943db8fab1e7a38bc6de88af104600eca55808d00ce018c7cf8f1f0d8e45ca999c065011d3cf6a5587bf0f6e3eac7cb865b0f7a3e949998f3d1f460464740849d07d222bc40594b6a2731a1489c54b7846248047a74f3da9561edc3df87bd1f4a4ccc7cb82311e9e3cf412d811b1d0152ae3df8f970f7a3e943458421295552d67e184251fc552ce7cb8fd51eae3c8c7bd8301059a0cd2a58c7630c3e477aa57c25d191144d689a81e6a17b01ec85e54ad8b2a1802999d3331f5551cea3992a4a957109421f8e2f24163e7aa54c5df0a8d17162e985c50a8d529e5b98b810b362d3aa52c5e50a8d253e4a783eea9473d9480682cd1f454eae01193aaa943036c136549f808e4894845d08b07dd52767b184251ead41162ef85a1208945661cb81eb22b1526e1c183a50c0623ec47e890512b6410c40b92a50fc20f343bf8757065e1f42a4cc3c30fe5525e3468416a92b03cc93b48e1a5461d844705493870e413a99ec33f26794bb619f92ec94ff01b453f50df8072437a0d6c3a903594636126918c91030ebc4404929873224a264dc0431935501e15f94068b0302142c0437386e60d84137549180723d92431c07310c52f760348bdca5270e0c949514d87564532893c6b1224d20fe039883ea91f2ccc2cd8b38a6bb) (q (ReplayFast.packedGroup 6 0x35da42cc6770cf2348241bc6a90e421c6a415c7db0fb207541ee866d0c9219c4348882b233a34ba415c82b106e467481491cd1b0920de6a785db0c9a3522415d19d1cf236ac8c88dce903f43846ec4779850231fa339d10f0e3a485469991dd1a41195e328864f1add187e24d8657179e13e230dc25d221917e61a493588b3b13b43708c7a8b07194421391628aff1a2434a82388a7714bc32d8762879719e43534339875e43e4382885326e50cde37b90ea86670e343718c7a86230e4c83942ff913a228417cc8432086232c14fc19b241d061632f894e8067097462b400f872e41449858718800b02343df87b70f7a003c0198005030a08ac08f8f82830b1ef40078185036b31b47d28e48830b1edc0468421001e00143de8c6d1d42061422d81b5216238920dac03b087e3cf480d8f872166089440d8f6b217e48920c2cfd51ef638f47da822508b63d5c75f80392166216491240058f7a1edc3df808d001e06140198fc3084206d475f806b04fe047c6368e3d1f6a45cc791830118ca0814002886922da05a42a99270836b116c7da811f18d906163de87b7011a003c3df8033030a108421f8425036a45cc4778e491fea08c432d852f10da011c166922510ae217438e89390ec6187c75881151d8506d63de87b7011a1b0c00787bf00660614212843f08420a7c32d852f036a08c47508e0d1c92116c180806f1bea09fc102886510d2424c8b688e724e2154c0b4859d000a17ec90183ee853f1ef43db808d001e1efc0198185084a10fc7fa900d217a39aa0dac7bd0f6e023400787bf00660614212852f036a21b479282cd079506d63de87b7011a003c3df8033030a14bc32d843f036a011c16692250796215c42e8f290e3a24e422d87631d46187c75841b588421a2c9058e18830b08042108fc920363ff40c28c6d1cb63fa48b9845b1f563cf20c2c2311ed6011c91288570e3a06148b98fe90d0a3ac408a8eca830b50fc79640338842136c75088ef046208ac23191730aa600cc0c28fc920363dac7968047060201bc91288570e3a465c102901904fe49547654185886e3f547ab94b31e46222c180806f107246fc86840339ef610dc7c3400f8f7a003c01981b5030a3e1a0dac1b508560a7c90e822b1efd0a7e6588445218e38920dacf83030b08ac863921c80670a7c00783dd0d86108404686bd0f7e1edc34587bd0066487402782311b32100429385e505f206148068f6529463f8c32e81b507963ca417f878f0f2a160c29d84ad091a401c13686490e2e0974516872720150bfe65682f72362219485f920103c7046474841b5a01a149c2a593710a3e0f2c19b857f1e5106163de800f00660be490e8d990d7a108402784010bca08c414f808d0f6e06d480d8fe91ed60b3432e81e310ae1c748d888f505ee3cb40c2854b26e2147c99d4185830a32b20f1c1e304ba405a0c2c7bd0f6e406c1188f6b0cba023416685270d861af4345878f030a160c2fa85ed1e5a23d4180831110ca0ccc85f83c92402072c0cf8e94830b36641ee853b095a123480b8e9504da19243998185145906d63de800f006648746cc86bd0842013c20085e50a4e08c414f86c3011a1edc2158ff51ec60b3432e833910ae217438e89390ec6187c8ef8f25036a160c17f9370836b10ac2108f631fea0b3432e833910ae1c7490e804f0802149c42e89390ec6187c8ef8f25111e17940da854b0a3e0cd42bfc2f7267506d62108f63059a197419c921d009e100429381b505fd0ce60f1825d1fe106d642b885d0e3a24e43b1861f23be3ac47928ec3036a3aca17fc421243a013c2008f6305f2179429d8613095a3fc4136873304ba2f942718bea85f336946c8842b1b6900ce00787b70f7a0ce401982f91b4a36d468b8445046231c217cc7bd0f6e003c14f8339006610848b982ff011a1af4345857f1ed6075491b90c10a4e0f2c16782f91e0115fe3de87b7001e0a7c19c8033084245cc17f808d0d7a1a2c2bf84451eca075491b90c10a4e0f2c1678efd05f3105c1ee82f88aff0a7c65887bd0f6e003c19c8033084245cc17f83dd011a1af43458e1903aa48dc860852707960b3c701841705f31e3c2bf82f90c910f2e180833511160c4438e861a8673406c8068445196239aa019c08d0f7a003c210917305fe0c0435e82cd0cba00cc2008527066a0c46446888b126a1c74a5842ff9e523cb42228cb11c190be6246853a806700cc868429f801e0f74210808d0d7a1efc3db868b0f7a0d8c3ec87db1b6e377c6d38649088a10ac0ea81d7270231cc6c98d191a76118c8b982cd0f3a341c1808a4a801f0f7436184210d7a1a2c917800f08b60bfc17c836b06c61f641ba87db199232443248dd903aa075c1388d191a760a7c6e982630516283a17cc2ff001e116c2109173245e023417c8d05198e431c69c831118e201ec0044311806a319217cc421001e0be400784210d16326217fc00f245e0bfc8638e7e85ff48bc0468421001e45cc7398c9f0f6e3a74650830105f200cc02d90d11cf90be615886bd0f6e1a2c20083ff095e12a429d88f8856315fc9384167807e096c05f85f91056185442f9200801f047c3de87b70d7a0234158922f02ce19cc0328779006a47bc0b387bd245e1de43db86bd011a1b0c158867300ca0be400782f70f2e46c48fe82050cfe09d438d8ff285f3) (ReplayFast.packedGroup 6 0x1924338869310ce21b421e8dad0e561f72436c37506d60a5c1b883251ae6347c69f8d6b06061cac1408bf890cf1c843ee882b887a110c08f8d5a8fbb349c6a28db11b5a357c18182810ca22484103467386e20dac111822d000210842c19173064a08c41ba888b0d260a5c3398d271a8a36c46d6830305021f4c5fd46738446160c4458693000210841169173014208c4221811f0ce519fe1018bef182e0a8461b467386ea0dac14b8371064a368c6928d431b3e0c0c39582810e7a2fe22c1c0a10b06000231fc63f085a10e46ab463f9af6109c6ad458f8862349c6a28db11b5601cc04a864d0e6224822c2c585084e10c46af45859afa10f46ab45839b2610b422ec11f1b4d1076326864f1b9d0816154887710f61c7448d8dc90d46193c69a42038e563762050c2311b8d01c63ed87d70e990006116822304620dac1b889270e3a00046a38d2b00e233ec1018d810142433c2308dc3064a219ca3d4203800208c4493871d044634ac88787d700e61a146e491b12272465c758827505ee163c2a9863f1b7d02860008231124e1c741168d47044634ac0388cfb0fb21f5c0508cbd04fe01ac7588205012a19c417b85851b8502861188223045a000441583df124e1c746a38d2b0fb60dd42ec83770b9e0dac2e381d504060a5c6df811f0cfe0a0410380a1060644546e140a19b7e358c6d485c70baa19ac6dd8dc10a8e14bc393873d181d01c63ed87d700de477c18091970ce208144368dbe8003249c887871d045a088c3ed836b0fae0dc42c189192126000419180710cf2485420e80a10fb2173c3eb85d519de328c67c80750ce6340c22e8cf50b1201cc3da91970d2233fa22ec7db0bb20ddc2e785c703aa0f7c34b9115111619ac6798cfd1a02221467b845d22d519ce67c85cf0baa1dfc18191cd0b16081c67a82811d5e33fa20ed2150cf210746778ca30ce6340c18191b1040e33d4140846124aa33fa339c7d7219e33d40398dc92272465c13a85530c7e33fa20ec6790fb61f5c050c06f23be463c10491971a96353c13a88f880e3088c1b8836b045a00041918927221e1f643eb8ced01422164690807111ee10442078d370aa61ed434886731a6632a426281151a490286000822319da08b468d837106d60c8c4938583123a239c49e83750b9e175405086970d2634dc14b8d33060a1074693858b1d3d10762308bf3050624fa050c7dd00f60f7c3ed87d903aa222c3248d1f0cd634d40508d37060a1d1c3c585530abe10742308d2681431f643eb87b5219e02823eec3df0fb61f643eb81d50ce219d444586491a6e347c33587b5219e34d4050c5531a4e14bc2cf4001844608b42c18919212600043388679142a2162000c9270e3a1f643eb8001014248548fe82f70b1e1f7434b85858b0a1ed23eed10f0e3a465c8fe82f7242a17643ec85cf0b8e1f5c2ea87dd0f6a1a440898cc08fbb154c20881131965163e116858f022632aa2c7c9270e3a02540898cc481430004111822d124e443c1b583710142348420885530fba24e4192858e92731f6c1ba836b0fae1a4449c871e8fbb19cc49f458f844632b46688d21045a346c4938583123224d4849910f1a6e469c693817f013e163c68f8651008a0fb429381c10b69163e91b91910a4e34d43278747059e1d8a050c223045a00044938583123a239c48c9093105e01341b5837103aa1f741928a150c5a0284668894f1a3e115c2c785271c0e154c2bb859f1a4d253e139894f1a4d02863498d3307be01dc65690ad25d6069c05080fd19520a0c07a4a1586e20dac111822d0fba0c941ef804d0fb61f642e385d503aa222c3248d1f0cd607cc69a893119a232b409585771e151f761ef87db0bb20ddc2e785c703aa1a5c8679173222a222c693845d0cd6347c6928d2f110a34d2000c0010fba027c8b947dd924e1c7450a81130fb928561118d2100da24fe0898ca88003088c493871d0002044c3ee8d2100da32a23eed21500e632ca13ecd4100e6346a000c1130001080e04f925480030004111837506d60a54101809f15ed080e101893e80030dc41b58223045a0c9400089270e3a1f6c1ba87d704fa0a543ee893f242a0a043a68cc2927f1f6c3eb8ca905061d34699427d86e20dac111822d064a249c2c1891921261c741ba827d040e1f7414b92551436117468f8d251d6e34ba3eec09f17e509f611187db0fae09d413e8d37050237543a6c6930e3d09f61b8836b044608b419287d704fa027c92a8c2b127e34ca13ec09f0462088c116892704ee09f4140837106d60c944a780e5080a160c48c8925127a1f5c92a8c2b185231543e88757184a381c440855312be258c3c590431026188c30b874d09ae1364438873509060e3437687dc929f11848ed493f8e0a309249cc1130529249e1188223045a245c2c18dc691f31a4438f488b8fb61f640ea83dd0cda1922442c6550a5e126c1f4486d84ea1c7a433cd2b06060dd41b58693052e36fc1408af290570f7c6958d470fb60dd42ec87d906ee173c1b585c706e207543368457222a19246e183250d260c0c14b8dbf05022fca2c1c7db0fb207542c183df105619b432486710d2621768ce90e11b9520ae1ef87db0fb2075441586490ce21a4c42e90e11ad5217632886a6905719ac40f86791a5e34d43989144903f467473c8dce8b07207c4158d930b06))))) (q (q (q (ReplayFast.packedGroup 6 0x33cc2a28d73063e357c2c78c830bae247c8c18091006e335c17481a28baf46746b3458f806a175c6b345458fb21f5c34c83210f690b862a987d90fae157447b8d5f1ae61ee4170441d886a19dc9198e7885c31a643d54111822234ea101c7d90fae1f04101422d8fb21f5c9b241118002044463942038d2e15d43d5411190f608b4088886521260b8433f887b05c2195c43d81110e3a245c101843522c50b86116887b022221ac8c1871d122e080c21a82e1123a10744818dce883b21ec11691630d52193c39a8daf0d3a18fc6d042e18cda1f64170877b0b1e15144428db68407044438e891710f610741014885897e33a233fc7d905c219ac3bd85271aee19ce32884412379080e339864d04061aa42248daa8ce719e410186a2883b044438e891710f619e4116822f0b1e19cc445841d0cfe18fc232834b110a1cc4351488586ea0dac6c288e7052e372c39d872b0502305a33fc67f088e496a33fcd7b0d26367c39586a28ce708b42c781110e3a245c43d86790cae35dc22086a684fb18442de411180ca21ec116822f022210842238449088210d413e8927069607ac1a386731aae465c442467380ca19fc90a91970ce519fe8608cb504ea1f5c33f85050e3519fe39d867e924f48548cb86730c7e355c442c8e71ad518fe31f8d948ce7367c6bd9255196d18fe1ba83631109080e39082030c7e364a2c7c7d905c21f1ca13427da32e163a088c87b045a04443398d77007609f2339c87b0222249c339806510f6044448f9183122e443c8cb92150cf247f417b8cb504ea35ac657893b231e33cc03e80711aae44e42a990cd011e00dc66b493b9ad61f6c3eb88f91ae5249e32b83ca84fb19443ec82e10cd61dec29383ed21060f2a088c06510f6465c088827d1b3e1cd492648378d4a47c4999469d85c2373a13ec87b196a09d404987d72306247c41b411180ca465c43d921511161a7448f91831432249c349827d19660444643427d911621ec33c921500ca465c34e8917123e460c50c89270d221a4c88791fd05ee08b4117800106ea0d8c3eb913904fa24ec2329251193a09bc3c48d950696310a49dd215148e044465c427da272154c33c8543097e0c7c6818ce704fa3312493ccc30222325a34ec065232e222c43d822d045e247434e86911b951a7648e8065232e222c6e586930d3924763988bcc8d3b222c65a82750fae1a7438d8721179a374a473c7db06ea0dac3eb869324aa0a5438f4885a4a209ba43dc22d045e371a436c727148108b6000822d047509f603e812b24a508b64338d53000221b4358868b0d661a245a8837106d60c940ea8667107e08b491b887b04fa363a43dc433085e0dd41b183711b6e369c8d7853d245e0bbc1378d9490db0754333883f10ce354c3ed87d9111619246c9836b06e235dc214886d064a378c43d86c714b60c0c69d487b86e20dac1928d3b06062972436cd770852171c2ea886d0f6e1ef4363854714fa36dc2978dde90db35dc21487d90fae1eac3d6855305ee34ec8c5913890cf000463948598af21eaa41fc7db0fb20f7c9f4482b810a15dc22990b88ce7019448f91830b1118fe3ed87d71949163e6be8d5f1b5a1a4c4454589888247da2c2c5750f69160e32687230d4509f61ba836b052e34846c4830305022fea116cd93014335dc2148c728003088c1168001084202842c1858f24ca09f41b8836b0646108402683750fb2173c3eb85d510b216242c287b50cda0ffc34882970c7e19cc6908cf51b1235f4180872b0502110c5fc8bf51af614042cc8bf68ce710c46938dad1b56219c395864d124118fe6a284311a8109f621090cf107e222c91b91910a7e09f46a08d21105633d213ed0cf107e14fc8c8841d0d2219cc42c827d0e3a245c31f427d86c60dc4177827d10ce334469a82cf163519ce1b8869110b20dac19187990ce6245c38e886d04fb346c6a5827d232d21b669d886780e623d48cb8cfe907f364c2138d768e9b15043b946738fb21f5c3da86910c7f080c351458f8b0602840008421045a088c11885cf0baa19cc42c85910b1e1d3431f883f1b2610842138cf31a3e34fc75583010aca184443489450b6a237c66b878b0a821d1c6b7483f9b1e109c6b9474d8b9e17542c892372322149c29f874d1a9e34dc6818ce7234a376a3a6c36306e20bbc42c836b06461d3468d8cef1a82334c6a68125107d1d3642c874d19da34846688d35060a15941678c188e9b0c0c3a68d01199a33d432782cf0e8e24ec8d8474d9d5621a446f874d0aca20ae6c691a519b51d36181894518321e2c3ad8ce48b1f173c2ea859110b20dc41b58323084216142c78d7d246e35046908cf51b1e0c042af8945185e336c2a287d08ce7160c00084210b9e175451f8583014200041168223023e01ec1ef804d0fb60dd42ec836b0fae0dc42ea81d50232044c14a80b30062048c099867310ce1d34415486787aa10e467b8d251a86322c65b806f1d56073c02080a31ce920ae68f8c831ab632bc6b580a317bd19ce33684f68b07000421085830ce61f762bb8e068ce70004210858322e601dc050822d044619cc433886d0e4220ac6938679240e1f72436c42110f610f4903886c90f70dc41b583250842349c6a28db1060630c439592091b59219e33980010842160c8b983df014208b411182310fb61f640ea87d10cd6) (ReplayFast.packedGroup 6 0x23be1da911a91af235c477461b8cb2186a477c3dd07be23ba46bc11f11ad24b62f985dc830b011c0c249278c66007c3e293eb072207fa487c52f1369235e1ee83df0369182e1f083e30c15207e1d494788d3b175c4f1467f89ce27ba307ca8514f6280426384c524e5153634e854d0ba317441ef83e107c6183c2f586090c1a108c6c88d930bb9183e2e883df0cfe183c6da84251b2119fe2e883df1b6e10946c9460f87be0f841ee83e311de182e307860b0bb917461ef83dd0cfe136c47783dd0c1218346bb8d7520b9153634e83df07ba15342e8859311dd174634e83df11ae174421d881f0846392421c842307be243c1188fec921f108c21c811302320f7c49680470cbe243c1158926921f108c496890f07be3dfa496c3df1ec5243e211890e924f3b0474380a304b624764f29200921f044c08c83df120f3b0c0b38e8a8ba3235c2a685d1138923b6220934c90f717d40e545d187ba181447e88430ba221ea46bc54d07ba3f0c1ef83dd1f6a1a741ee842f085a38f47e681190456044c7428f7b1d7e1a1426389508a9b15344e24837a0ea3ab23e2c39327d515362a687c50d3a1084287811d09b651f41ee884320864d4490781350eae4e7c4da454d89b614142a689a90ba251f22a6c7c509b61a741ee89af136a180c47e854d07be0f744ea85a5137a101c7da482183a2074c43847c5935e136c34e89c50b36181447e884326a2410c907852d11f650040c488c1090620843e245f9872217e2410c4db0c0a23f482188431bae02d44c589a9210a14144bd85d713991f164c184db0d3a27142cd860511fa210c9a89043241e14b447d81891182120c4ad903f21f222044d486410c76141438c897521fe2772251c4a317851a762c289c508e320dc23885eb8c2218243068da51b4e4172238c837134214247fe85eb08e21a744da45eb934217ac2d687c48bd727142c2c8370c0616144d489a107ba23f44218dd7016a13fc25c458588e2161447e85d19086410c6eb84a11785161641b860288e320dc1ee8fc3106e19fc4e289a107ba35d46bb85eb20ba180c47e884320864d446eb8bc3007a0f741ef8fb50c8218ec285811f022e38f475f88210ba23f4c7e6858508e23f5c4878fc88bd70f741ef8fb5106e19fc4e289a1032e13fc08e811f022e17ac7428e3d1d7e3f442e88fcd08e21534a3e467f91ae183c33f48d787ba3f0a422c13526a120de4d08837108a27542d989c4908b211446b84db07ba210c43d48d791fa235c41b85930c02271246bc4db111626a241bc4db106e222c46b881f1351235e41b87c5032e00bc00f84db07be0f7423b847511ae1b040a986450c661dcc7e48fb51faa3bd408985331d7e131c54748e7874a0f3241bc8371389235e41b84db138a2214445c5e125c922164e689a909c226ba43dcdd7016a12e44d44867871e210c82187831bad21764d4884589be26ba2a6c843208615349a8483789b60f741ef8475135e275427386c11399207e24e849b26191f161ee83e30bbe1f142a487ef8eae04d497d47c587ba0f8ca54477b8fae17bc82e46a9816a4c3234ec52f0a624bea33fc3dd1aea35dc305905c8cd71f143ba465d8a6a0fba019c65900651876758861d0dd9195e1818281040d188e31187628a77197402391350a7518fe32986a48b93018c2e445d7871a41522c7c25b007e127c0f29107017d162624e8a288b0b1fbc38b43ed808e0fb2265c38f20c22f0a22bc4571ea112d619f90d688f719e439a883680e309d40384467a162239a22cc06d098e235a18fc06d098e485a170c11f08f5068e26588c0830f1f643eb8699062a1eb2088c7c90b7900464998937120e20a400880c0801b1f643eb86970b0900060888187084242c40c3800d022208940008c631b02111c22484411af635f40d18d56830f00340c38d9283eb018c2c4418782221a6c43387db0fae163c088822510ce0b840ea841d0cd60c7c25a869b010e07d40f9818708ce07bc325803b1b8236ec67d8063011e206c84983eb1b7a12546d484590c29119e6cb84671b35061e0c38d971b42366c2eb873119ba1aa48418930830f1f6c3eb88ed030e163e92687210e621cac38b8dca830f00ec6e08da9030e445a25ac31f10ce04441128d631ace119e398924c863f219c0068111044a1f6c3ec81d507ba19b4898841d1b123604395924c85c3075408882e10cd610740068d850222089400681d505c219ac20e8d810e6a136c00087db0bb21f642e3831f096a11e46ab849b14f230e4898873c863f219c088800d03aa0b84335841d044a3604445867110890b864338111044a00040ea82e1063e163c34d841d1116192c31f84670e5e4be2233cd6319f600ec24d806308cd18fe043869b2496136c34d808723fd18565a286eb15bd175e2e385d50256492c785458f85c2219c0068111044a163c6c0431f863e0b84433858fa466207a20ec7db0fb20f7ca3242e190ce0444112867111160b846dd8111044a219c338888b05c2493439a831f822208946dd42e18e660b849268d6285c3185401d849b030e0faa006c001001a31ca0d1c11104420d8c1b88465246e14f429f82ef0c7d00360068111044a371a006c1110fb61f6433b8435001a0f74336913110ba10d4919400d801a194401d892c801b10d433b800d0dbe154c20e8d6f022210d433b806705c2)) (q (ReplayFast.packedGroup 6 0x512401743e18f621a7437783e0805f00bc3d8869d0dde43ac30183b1075e19fc2b089fd1472217608293668f6300bc42e474d8e9a0baa34ec009124e277233fc3a50756295a2b0c6ef11f623f44ad90950fd61f9c1aa83a514ca29b453384830ac2134231dc39111ed0f8687583b114150cae12e8e7c83430eac875402f83d22544004402b84ba320200fd429257500262a6802b138a007c00484db0cfe0f841ee94568057002426d888b003f2214004c00926ae275400f83e107ba00ac017860f0c76038c281832a805f00244ea8593138a1a744ea864126ae00241f083dd1326063c4e2802f0fae24cc80381a120ba17cc08e85b723d228fa0d0c02f0c6619141ee85e70ee6409c0d08a9514d60a9c513469d8c0a23f482189f10a9a1a72320c1c303d118ee3eb85ef0c1a0f841ee905d097a24cc6e84585991a215ca57400980120e6c320863b11c61c62013c0d7034900269ab89d50c8218ec52a89c5005e1ec452a81cb12620e4c12293570786002452a83df07ba1614013847911da043c14a8225227923b61c9826e804f044c1c98245004d16161c9824507862714017863b0c661b242c288ed0226009e08c8027052924c6320863b0e311ec61e28719048a041466a829524b215e419087b08013190431d80090e3229544e284ff13e227542c985ff11fa410c4f489310a9a27aa4f4c24507260474137400994aa00249ab89c5005e1f5c4ea85bd0b7617cc82e85e50a1d16162c289e894b70b541e840278242088c1344009804e002252ac5eb13a9294609a80b5033129361c5826103392756320863b13aa1c5a372c00106ea0d8c13544a78dca129a4eac2e1138a0f8e4ea802f87c6249c320863b005e1c6487f402f87c600bc0138105284633524f5c9eb148f0e0c8be43e3804e00bc52383e2949741048c24a47924e190431d802f004e0efc3cb829d0fe605f438c8a41868a4b2251fc1e9147e0e0c1c48a4c947f26f44e6859d135126f61f083dd132703642f484bc87c705ec4c983df07c617cc3ca85909327249c4c989cd09ce26ba4c9c60311f640fc4ba89bd230a264a238c39108e128be1d4856b82ca15aa4f8c54d13e128a61cd88e291db0f7c1ee88ed25aa109c21a8e32943f1ef492c48ed87be0f747d688ed1fb5286e1e481ca924f07a44a88927037225d2493c927135d286620384d0924f249c4d484df286e180c07280f311fa260c8218711254243d44bd4a15a0864ca24dac1b903d124de1e18936933743cc1e6496d89be180a493c927136a142c2fd896d0be616ec49e496d942a069c4938505133626d44b64a159336282e0df8974936b266c4da892694030f1414e49b5823e26d2493c99b0772275414e802f004e06fc0be89a1124d27be1c8834926a9249e31d86c3124e0d343a08711247125b687892c70dde25b24f2c391068e4d524b6c96d1415278e47d903f230926d61a686c3124e08f24d0c3bf06861e5c9f381ec93170cec9b6496d9352260c4d790f9090603cc26f927691c7035c8334537a782238c29b48b391663e4c715435385a625641a991b492a30f841ee85e90a0a036425b494f81b247a249bc7110535243e2f480d9034923de19d8f449167389c21a84411f2121be6888f428f5721bc82741a19fa214d40d08f048dff137c96643ed8d821d0a1e9d2e1209d08361d790e8837b06f482e818f03d315344b641bd921e0f746bb800106c60dc4017801f041a149c29a8ce902a6055c17681e9069616dc3eb86450c761eac6f183df1b2600bc0138a990aca341c0de817c83d30834293802f003e0f746bb853519d2055c4a8855306c600041b8820d0a4e00bc00f83dd1aee14d4674815705da253c32d83df1b262684210875907da378c34081e9116644e436f8d3b044e31ca0f4c3dd1aee000468c8047039a0f4c85f91c103d21b6c6e943ed8fae18ec322833d0f590c4e1d28d22841b243c1ee8d770cb608344a789b507ba35dc0008d19008e0fb2106c98b07ba35dc0008d19008e196c1b1837107c6153c10682c105da0534189842107db0fb4457880b03cd0c4e49b83df1b260f746bb8427014208cc6e3420d94aa000468c81cd07ba35dc32d83df1b261f5c320863b07a600bc0138645059a354c4d084210b460fb43d588a7115a378c38e910f0d021d1c47b88dd1a0e060418982f71a7601cc106913b04ea1bfc38f8dd8934326d4541498b931616c44d089b587be364c1ee8d7708461174050495180020d8c1b88950931700041b18371129e29444a8c34b05d9253e0008d19005e007c16082d102ae33a2487c3dd1aee0f8c2a3890f1b6d25161f083e31bba377c2ee493f82ba1dfc2c6467f8cfe27c249dc6eb094d245647e90432545235e1df933c88e30d241e842e1927a11c436282e08c1717bc309447188e21f5c013860b08e217bc46b8613128a24ea307c18f0bc61dea238c6410c761c5c46b8915127e11c44a78a7b150a29e449b86f509c2178c6cf860e929f235c48a894587be0f7404f847688e3235c23881c513e124fe46b888b122b009c48a860b8012182a48ac00106ea0d8c0e4850904d62452170c3dd07be24f4170847480130474004493d91ae268249dc5e3126f15344f4460f926e0f7c82e85f12016183c7f9493787be06446ce860f1b0d24ce4998a8b0dd628ba499c6e10dc6287a498c54d13cd) (q (ReplayFast.packedGroup 6 0x21ac85f9183244a437c6ef8db70a8215e40f391130ca6371a006cd53000234640258c7300720dac3eb8371001a0bdc03880751a760c8c0bc80851b2646c4432886b217e460c91290df1bbe36dc8898541275a371a03ac215001901c61b58371064a020c193400d9aa6012c63987db0fb2173c2ea800d010e020c6c98d0700e2378c2c883050aca309c10c80a1086a32143328dc680e3021c6c98c73000234643ed87d90fae1a6464287ad0d7a32fc6e3400d8012017c0128d530fb617641bb85cf0b8e34ec0388de300ea364c042800d045a44546838db70d7a1f5433483011b8e0aac6bb407580e2378c69d8d530fb61f5c342807510d637248ef82751a0e01f4664828b11f2376203acd3b0d0a01c46f18d53000234640258c7300721f643eb9183115a437c6db80751bbe489442b871d1b92477c683807d0af233243da828b0d22376203ac7d70f721d3c8d184d50a4e35dc3398dc680e3354c0008d19009631cc01c8d3b00be47bc04a404b9aa60dd42e7836b06e21754025807500f201ec03b8cc9052a34ec6c98d07064609fc18086571bc616442b28bf48097354c1b5837100e2012c30782070ef61ef411583248ef7354c038804b0c1e081c11587d906d61f5c1b8832506461a2c42c474d80021f641b183710e99183e0008d190fb20b041668ddf0f864ed2103c04b00e200041b187d906e2081c307874d8cc61d349da460f89aa378c6a9800106c60dc4176822b1a7615161818c1a89ab1f643eb9342840f012c03880011aa60d8c1b887c305da00243de8de30fb60dc42ea822b224e135469d404b9aa601c402582070a83000468c82c1059a0b2c6ef8ce90f72498a103cdc700e2012c8678d930cee000468c8653040e15048c88d77008e109c0f390bf123246746e945419b8e01c402590cf1b2619dc000836306e20bb42a28c21085a369a103cdc700e2012c8678d930cee00041b183710f7215141768da70e6a10b43a18c1e8097371c03880011a32354c1b583711bc6081c3e691911aee183c3bd83270096427c6c9869b28f5012e0008d1905820b2c674804b0a8245523bdd1911aee000468c837506c62214674804b0a821dec16081570256374c1358d0704ba0c1456d477b80021dec68c488580023464165877ba13e42c46c94207800208dc6e38de30cea42c46c982070a8b000468c86530a8a42fc48c86a30c2f1cc46e9454580023464921811b1941081e6d38735085a1d0c620407180e234ec858800903ae36dc0008d191aa60d8c1b583d10fb60dd43ec85cf0fae17546c982070c2e15142c3869912820c84324822b0faa19a46e38dd304d635dc12e909f17a20cc45ea45459b6e364c10386170a8a378c2ad93171879185e6c98db70b9e17546348d06840f00240eb87db0fb210c42128dc71aee1a3c332864880e336dc6a980711a0e081c6c988f5194e219485f877a840f00246838d5306020dac1b8820106461f6c3ec8207045a1a5c30b80050d7a296432446178402183e0008236840f080400085cf0baa162c4a1823680e308040008d5300e2219443490bf11be081c8b98de30d060c0c11b80011a32250c2a9878b0c2e480425ec1191941081e6a98db700e221ac45b8869111e219485f8d930c1e12f46ec877b23ba081a3bdc0011a3210ac21884251b4e371c6bb922f194207946e9465780021f643eb8bf322a600149a1460f8402354c0008d190b9e0dac1b885d51bc60c942c38303195a33a41658334897b080449c44118d221f643eb90710f6a154c2088431000a371a038c0711b261a14758820782263322038d1731bc61a0c1818657040e01c46ec42719aee374c0008d1906ea17641b185c7194209c425e826317b101fe28d85a10a8d014e00483bb048a0ad482992fd032a0dcc029803100fe4f62306c3b9272517ae1b6835f05d5159e12d8a2281a30024065944e818f002406880c68ac3516c59e454d803645e224dc54d0ac23a3424d8e828ac3127c2508fb68a9b3fec749849d1f8d0f8e440903b21f10f7e197941c86ab0acc44841a38a2617f447d895b11ca1fa43f3856706aa068a170c60121e619fa0f4c1050782429a0e3d03f12b640c449f92a480130b844e283df124e071c28284db0a16183c2ff88fb12b6047408b83e303d20024833835b214d0f8e4e2860f0ac1071e0e383de85c30f7c00482e10c221cfa1efc00907be0f8c170860d0c122f2c3bd43e3938a0f8c1efc54d03822774170800907be27344ba89af0dea17ac81e84c71fe519061e092668a9b2714442864114ea153453989e7037227f46c18a66910b26d44e28641039622144e6488b902e0eec4fa832f27a522161c1859d137a26a23d8d431050643a234ec5ef0fe119fe1c088e68ba30ecc2e84337875e0cda322c0d704d118ce28592308c1f164c49e45d1867648822b0c9a9259a25ea1f0c34d25510f7636087d283d327744d788811305071e004873e837b09746e9402f901e1f8a004c02f138a07a40e380090ac200bc4e281e90bc6063c1f0905d05c218cc1ef864507ba06f46bb8d931b4e108c33f8a608ac315841f0802f138a07a42f1860f05c218cc32285d1150a06f433fc5ad0b661dca2b0c3a507c200bc4e281e90bc61bbc0de875726524a1c4a643e1805e271430482e0837b06f44a24009805e27142868008805f1ec434e86ef07c2) (ReplayFast.packedGroup 6 0x31ca035c0331b26012c6db84310cee00343ec85cf0fae17540358d3b0d2a01c44a08315044e1eec3da8c731bbe154c36f9199120501c600487d90fb600cc6c9804b1b6e01ac69d91310d2a075c218869f001a0cbc2e785d51bc6161c2ad8c3d0f961db43ab87650cd2307461d8d770a620b4c1578345184d01ae21880011a32194c039806b1bc6176c8cc91a680d701cc0008d19086219dc32983cb0416245c17b910f0821012e0198d930cee000468c86530d3e00343ec87d700961f040c38d3b1ba61cc4035907105ee24848d8406b800234646e9825d06ea0d8c1358d3b06d6376414b873b05022f1a025c04b18e600cc6c984350cee000468c806b0c2e18fa035c435000234640338039230d012e6f1800d0096089c0198d931a76003403580711aee01e46d3811b04e101c603b80011a32194c8c88ddf1e92218c48c812b217e0234674406b9a7600cc6c9867700023464213842d1aee369c8c8811b1ba6328408a82630e62332413f82048097378c0198d93000234641ba83630b9e0dac1b885d51a0e16442b2804b1a760cb4184826b1ba609745e9404b844e0032019c0090096378c00687db0fb20dac1b880331b6e01ac0388dc70d1a45ec3328d070452192469d832d0612263a038c00d006636dc03580011a32194c0388ce9011a42fc48c804b1bc6119c6ec86750b06374a038c0011a3201ac0198db709ee14fc31688011ba612540388ca1007e098c0f2916b10b6332441480be80e301ac0198db70a7e200403884b11b4e111c08c8c7280e3000468c865300d600cc6db804b1bc600342ec85c700e201d46838091011a33a429f8801097604640cf8c7302aa00e4927409190ae42fc38e8919231e3d2469d8ddf03ae19a420e408d8002346402187d903ce326c1608ddf0f8e457a03ac0331b6e01ac0258de3001a000468c947b0aee18b48f384f71bbe33a47a490c3193501c626d804b1bc619d40198db70002346403a8c7300e2341c0318611007202445a6881b230642fc48f88f3066618fa038c033083236da035c0331b6e012c6f18d7700e201ac639808d0222371c0de84191a0d06f60fa86750002346432f9183123e1a9a088c00102223462046c06b18e601c40008d191aee00cc6db808d1b8e04468bd8d0700c606f462c408d80d631cc6d38071000234646bb865f008e00cc6db804b1bc619d423d873523f634ec48f8947230615dc04780631a0d01ae0388d7700d6371c03a8da700f3000468c8589097901d60008d192412046c6ec919b194101c66bb80011a3201c46e38441087231cc6d392091bb2046c650920b0d3634ec39582810acd01c60008d191aee197c02380331b6e00340358c730876369c6e994af10be22b430881110a4e0fbc250811d194101ae119800c8067012c6f185cf06d60dc42ea8593006635dc0358d070b16157c4a38d3b065a0c24613843d087e371c2318c7280d700cc0258de300d648a46e3406b800234646bb8675087a09cc8828ce9123204ac458805104e100ce035868d1b8e00cc224844308ba31ca019c04b00d61a6c3468033010a000468c8dc70ca634ec6f185db00f2246448b8c73217e1c7403a40339bc6371c69d85930b9e0dac1b885d51a0e162c196855f061230bc8b780330f9501ae0258de300e2371c0008d190ca601ac2ed89170e3a246485f807518e600e40de88f280f3000468c8de31b8e194c2ed8919217e00e40f382c1123e460c48b871d0cea164c0068065097e47f467482f71ea601643be90ad0f9606ec1a74075801a000468c82271a7648549218cc9021a3282035c04b1bc601c46e38675001a1124639807b240e45ac6ec8dd31992160c11389171a761c74145806b041101c63ed87d90cca321485b404b801a0cbc0258dc7011a2d44006804b1b8e080c6db8697241a1f6c3ec807b190a31cc332843f1aed012e34b804b241631ca025c00d040636dc8b98d070002346401c844900c602448c1891f0ca60f2c8588d3a80673d4c674400d801a012c000823c801b354c0008d19009631cc1b18371006636dc0388de3001a377c17687cf059a1d1c6108a53122614ec2198d3b1aee364c332841c801b00240388de3009631cc0198db70002346401c87db0fb2198c0068649107e1a3c6c984991a7500360388de3009631cc6a980331b6e00340008d1903ae34ec181891314b20b2c21f8ce91ea635da038c009001a354c0008d190fb61f641b183710d16135435e87b7000a19246ef82ed059a293a019c00d0066378c3de84d4806700246a980011a32012c63980390fb60dc42ea80330f86377c91288570e3a450469d81d7224d00ce0048d530c1e003402580010fb61f641b183710e9a0bb46108c1b14a60c0c1828d3b1a0e1a3ca3d86491b261994050400d809631cc0068dc700e2075c03a8d93083a000468c8d5300720bdc8688ddf0cd235dc2208dd30d3601e46838063006501e68b9947b0fa62d42006c07103ae01d46c9841d0d3600346a980011a32012c639803906d60dc433186651bbe35dc912885f115a36f46db90db28f60c9a03ac00900e2075c0258d53000234643ed83750fb20d8c1b880751b8e1a3c32486630cca517c6ef80a11ba609ac166825d179101d60008d19009632fc639407185ee354c0008d19009631cc01c836b0fae0dc469d8325064645cc6c991b110ca)))) (q (q (ReplayFast.packedGroup 6 0x283c51b82a714890cae1958a17054a28b2195c2a1054629c20d8c6cd06c60d24353832b06b60ecc0e181b08d9b0d8c1a381d506560d6c1b181db05d604d417687570c6a191c3b9814d25f627ca353c32b0766263a350c95b112209ec3f543cf871a1b8c353436386560edc4b8836306560ee44ec436386560f3c19583b30d42263c1ce898703160d8a350c1d70656257c1ce884d035603941ce82810fd519a638280f312a50f3e1da897e85030a0c1408eba86c70abca098976869b1bbc39f432b93a20d34195836307a10cae19586a103b200940ed83cf0d990cae350873b06561d34516839513c20e4450981d514620c04515866911fa40d4510474da7f61b0c518473b83b200940ed86cd98ee0de2195c6a10d9a04640ea826106551a8635086cd03b2076c1bc83d1069a075468b825d14611b7e36f8a528d9b374436690688e6f041414a46df8ec22a5a366c39106f60f3c4e893fb0d8e1b0c180899d13822724353c4ef18f51a860eb81d5079e08d234cc987027e25a2339c1d7004a00b40ed817d26f60602335c331285a4efa334d04310860e249db93c68c1f227433f450987460e94506432d83ae076c1de81770f3a0cb2180c1c5060200b400e81c502a207040e48025130e26c44b4899712e20e1c2d78509074605f44dc860f08c6263c182864982ca171a307c99712e20e8c4b4898703ae076c4ec93ff268235a44c7877f065a0eec4d583e312fd14262ef86430c7a18d432385ed0a36184c2a485030a120bda1b4c5df0b5e184a180c987280225a2143c4fb0c2506c631f898706020da43078649132e0e7c4b4838703120abc180802d003a18fc0a881d7004a06c44ec83c5078605ec4b8897f050e26c432b89b902ca4614426887104ee3c5a32bc5f327f10a1e0eb813f23723ba476c89b906121e5477741b18c92265c4b4830103ae06c44bf83c112e20e7c1c393ff0b8e4fd47bb41b18fca192413a83c7036225a4180802d003a18fc0a882868c9325a4180802d003a18fc0a880250c920edc1da83b902f625fc4ec8287870e062415781d703aa3bc47bb8f4f1e3e0b441848287241d19261b4860f9aa641a2180c02d0c7e0da401281d5060205ec18283b720d2183c4c382cb1a31183e016801d02a233a2182c9870662265a180c63f0c1e261c016801d02a2075c0ea83011dae3b5418182cd1dba192476d430183ae075418083051dc23bb416686491dd5183e31f81d703aa183c180898705963d1a307c63f03ae07543078f090596261a307c1d50c1e0b3c1658f111d5219263db93fa8c1f18fc4c34369803a00b40c7863f02a2183c4c3802d004a06441b4817b1aa2075c0ea8649059633ac1808d088c93333c1808cca8c1f263c1b4c3690322075c012802d03b6183a31fc01d005a076c0ea82ed05d61dbc0a946178bde4b1a307c32328360c92187c331061d17fe0f290dc8bb7138493e45d58e221fe22e7c20f21a917262fd85c9248e2d722e4c4e709da2d522e3cb990351135e20384d68b131bbc87545858f261c54a4c45838f4a1e7c0464567816a417a2adc80f2545150e1c087ab0cfd1506421904327c114ee2a5881d0a8d14de2f987f08a63210c821935120b21f8226ad49521f112f609f8536893300e403288a323f9119e31b833f056a18e431681bc88c71e5c6ae445d810242e2159c061006a022a094c12905f60acc41d8168883b1b340548733092e130c279887511a9106625c8d951ec910462d9840d8d821f2a1e5d3511296375a1b8c6c30e810dae2898568862f42ac2ff4315815e124a004c009208d0bde004945285a7002491342ab80124c3a139c00924c109c6004943c845b002497a421d80121d9210cc009270d082e004938c841300248f1420780121daa07dc00901f50816004929c8407002467041f580124c920f2c00923b10786004878c839b002466f41bd801208720c3c0092259046e004879a822b00249754111801242a205fc00925350286004914281230024898408d80121922018c009006101f685b8637092501e601d84290b9101de2f987950fe10046008876280eb01ec8bb40718a7e434a035c51311c1012e19893bc8067000462e825d18d50036035804b1b8e00cc6c9800d00ea01c46db4075801a00cc6c9804b1b8e08a469d86850066364c039806b0096371c00680011a321f5c1198c73014200e42178665235e369c4868ce91942096c03a88570e3a08248cb82751bb21cdc38d4075800234643ec8c9b03c2377c160866a80e310cc1198c7280d7012c6e3800d00e2002400680331b26012c6e3806b00f21f6c3ec80751bb21a2403b8a810c9101e63df87c91bc6156c6db40778d12000468c87db0cca1ae46bb85851ba501d600486ef0402012c6e380331b261f6c1ba87d906d61f5c14b82810ef228f460386f5268e3012038c2291a7501ae0258dc70066364c00680011a3208a41198d3b18e644e401c88b910464cca025c0331b260f5c00680011a3207342e787d70baa194c0258db7086201ac6ec80711bc6161c2ad8c3f187a10341a286f50df61a84613407180d637640198d93009636dc0068071030e34ec0198d9300d637640258db70862000468c865310f901c621886770002346432987bb0d4e377c48c8917217e443c64d854323ba33a46838cc902560c5c03e8863030234ec2a982270dbe) (ReplayFast.packedGroup 6 0x1ccc301439d8a0a2062166c37d0599082e19f820a86d716541b54363808a1972196c5df0ed50c7e1c99358861b0f0c2ea4305885a0c7a102c36704090b6e1c793e0837b0eec0de42cd86620c32140c3872789082e1dd820a84ef0df497841f5867e07d2102c3750409075e2f981d683b30af43aa41d78b061fd20eac3b90539071e12291aa80ff266c300401d92ee00741c99466804b0a04768827f1f1d007603f897703b20754a33826d206e0dec1cd8997130e02d44b4801d07424d740c480b503ae07546eb88411092256490782c5059a224413b8279021e3a9200ec02512d20754521832d146a0074524410d850243aa03fc07f12ee075c0ec81d5132e0e4c1b188ee80ff25dc0ec81d5065625a40ea8381021a01fc4fa942d113901fe1c081d503b20cac0e38025140e50b444e88fd079a1424502807f206a2822086c32f03aa076419583c9288a0b6c1828d15021a09b216dc32f05b50d8e0878268865b0e04335432b87361912180c76513e90bce6b693a085d700fc48e41db855e452a03fc1d703b20f0c3bc402d8ebe1d6c315401d803a009450d401d930e01fc4b48381003a00b41de832d02a24cd417581db0efe27641d293ff2549076e0eb81db064a0cbc33f89d885d7227445088432086232c6eb89b9016a180430185930b32136c3c1899d2792269216ec5990c0105f64ad92a480ff25a44c39401136100960be80250b522742012c02506c601fc0be89690c6a0074016864708d2009416dc2eb12d101fe18080250c7e0e5c0be896912ee17b441b89a51ab219ca012c17d12d20b6c3bf89d106020cfc4c7839f06020cfc1978381003a00b401287ab02a61d5c03f42db85b605f44b489d106020cfc1978381003a00b4012815300fe1d5c16e87ab1bc2378c1ce906880ff0c040ed81d505e60d6c14e807f0601009618085ed070200942ef851b0ede4dc42a0858b026a42b444e854314024ef452f42f78eae1d8a16dc2db06960c0203fc32f0bda0e0431a801d005a0bdc6ac807f0806054c19585cf074a150c3d5863d0a6a14cc7e4463d951220dc51245cf951a20dc51942f7865e2764353874c85b70bdc0be89690c6a0074016864708d20cbc1c081db03aa0b6c3d486a70e761dec1e687ab113a1d5c421884505e50b6e19789d9074a1d341cb82db05ba173c8228a93054e289217bc63d0c8e0bdc3d6833d02fa25a431a801d005a191c234c77502a2411423442f782fa0f2400e802d0f521ef41a786df00fe054c195879a80ff190c31e86350c8e177c03f82f70ed51b7e2f68d590c8618f431a86470ee60b8c2ef851b0ed6152417bc50705ed173e1c081d50f560f349ae84cb113a210c9a881350a660cac7b582631461163ea16884c85d70e5c175417d82fa2742234c6df0b1e4bea195c1db03aa47820bec17d0bde25a431e801d005a076c0ea8301256a07043db85cf06561fd43fb87b922ea11a40a986a705e511a6321863d03ae07642ef84690c251ee63db83010c7e1a9e1cb86738d4e25da195c3c306b60f2418085cf0bde4ad43bd81d903aa18fc1978673023a09a419546738702007401681db03aa184c2ef815327760bca2e7c5ef0b9e50bc33945cf803a00b40ea85ce8f6f05f42f78301003a00b40ea87b906b61fd43db85cf8b5e054c2e747b78a1a17bc00e802d03aa184c2ef81530f6e0d2c17847b78f6e1d0a3dcc301069618fa339c63f003a00b40ed81d50b5e1f1c63c45cf8f821ee417844bd8a2612f2191c33d0b9d05f64e8830102fa0cbc31f839702f50bae0ed81d505da1fbc175417d93a20c0431e81d7004a00b432381db0ce61ed419f863f06b60c8c0e0817c8e9b0e943e4467393a20c043398969070226e40e0850913b20f3444d895b0e991f261c081db03aa1eac91e85428ce7075c19f867306511efe40b867e8f7b17bc6ac47bb8a1a184a3b2c89b207e256c3c64699866206c61c191c90fc105ee1b1832f02f61d5c3cd81b903620d2c1a286990ef61d943dd41b182f618d432387750362265c1b1817b0f360cf40dc8757065e0e0c3bd87bb879a285444e479b82f61d5c1b1832f0362265c1c187bb131e1e6c4b447bb8c6a191c19e83450ee91eae82683cc8f3741349de473b83221cea3c6d3a1273a4aea3bdc3a3073e27ea0bdc17b13a11de638882968ed717b42d086128ec704d4822417b836205ec4cb41c783ae07641e0873682f70d8c1a58301068a0cbc0d88025005a1d8c0bd81cb0eca261c4c78971073e4ef444d889d0b8e410c0b289b9038e4a8c4d841c78c7a075c01281d50bce146c2d286570a8e276450881c68ecb0df41bf8a128ec725dc1b18765068a0cbc0eb81d50ec61b0c11c811f0e851d960eb8025005a0754a11925919aa1efc08982388ec70dfc9ca8bfd079a226c4ad897f13923d644ec474f8f8249623a6ce1b131d1cee3eb83c520d11a660d889968b1f1a644d8436386c627421d3c3a70cfd0d8e9fd86c70d8651140d881d703b2075408c811f02260d8c19582951a2a51c41828fa31f4e3d3c75e858f1d010d8e08981b103ae07643db83630e9a1cec31f474d83620c040e59259272a0caa182c305131d0d8e089811f023206c40eb81d9038a0d8c39dc35b052a0caa1b1c1b122520d8c3538a6f14e2298c366c38d0b391a9e15389c886c7285c5158a2d143a0e0c2ce432b8656)) (q (ReplayFast.packedGroup 6 0x441c785bf117e1f1c424895711fa483c3f1819b000e0f7453440118c7a06241ec83db117e255c22780110eae483a227c13509a5004631e838f0c7a0f541ec83db031216fc424819d016a164ca3b87c711fa180c26d88bf12ae43645e1863d07aa0f641ed81890b7e21240ce87c711fa180c24f89a6800f18f40c483d907b60f5445f8957241e1f1c47e86030b7e21240ce849f209e205c3148627000e188430c8625074600441e6435186a2276a1eec35107aa22dc4e943518c7a0d441c7891686a30f6c1ec83d50c7a4ba44af83510fd21dfc4e9890d031239bc2c988f7109226cc9e0859b1312267c1a483dd139621644d6435193a6243447b88490c7a0f541ed83d9031239bc1a883b1075e0eac4b9898113220d0c48b89b3110a4f040bb879d089d245e31e83d511ee21240ce80b5209e04d41ed83d925d223f430184db031239bc2c988bf12ae483c3c18757251e269a489c76f271524364cc83d50c7a0f6c1ec92e911fa180c26d895f074a1fac39686ef0e7e272a008c2cf149a0042481c6b70e8523de31e818907b60f642df48f5a142107c0408cd491e71f3435a81d9011923be10e87cd0d6a4f5c046478f8f321e3c04648ed84960862474c33b26d5134e31e818907b60f64269464987021922290c52124dd22e68f5851b0bee335445c858a804f0e6c013463d8c7a0f52471c85109b104562fa8115036d18f631e896a910b22144d948cf87e213fc2e284b6916f276c4d981d5110b16544dd463d8c7a22da1a9c38306a64ca231ec8850b260f6c1ec818b1182226c47d894d119e1ef499494170c060cbc3ab87331396274c3ea863d0d82267a467c1c31331231e360949a917717cc28d83c5022a47ac0db941f117316442d19254916f25ac1ea888f11090f561ea89c291631c3403b48a389ce17f207ec10101fa00c2447c18b07b20f6c7374885837225ca40ed0910c010f560e483d48d4f4aec26493a087ab0f544cc4569891a0232269cea726a1128e9a286c885ef410c421935105ee483a1ebc5ed0d4d0f564e983d5134e178428183d70b26182c25189da87af0f544d385030bc20f6c1eb81c112e6128c4ed84630c1626442d4883b137512968778568894726b40e2896b038225cc0c483db07b20f8c4c088bf1182255c45088410cfe2f0c9a88dd7241e098416780b512f242144c4444fa3aa2622208c55f1ad10ff620b90b90c5a005c1ff43d58946272c0e083d50bde4b1c447888512e626b44c084dd09a50f5625189cb0382276c208899f07fa253442083d509ba07141c187831bae27b21eac3fd118e22ec1ea83d9094a02d40e2850d089e06240c589de889f0f6c1ec88bf112a25944268973274203941ea83d725761bbc39e81210d3e022422743fd87b60f6440e83db07b20714460818913bd0fee1fe83fb002e472a447c3a1074627e240ec18b1181128e251819710392216208899e894722140d38495094521661ed83d910b1134e07984d2894710442518411111e1b8453b8a8703160f6c1eb83d909ca2254467872709a1223e0c583db07b24a4a251c3d507b227fc50189df09d6128a442c1c112e510460e0841090fb0ad499847b787e2216c3db4875816a4f22431c3a50706150c17b87aa90b71d5c8bf4411882225ca269c3d707b2134c0d5483f902613420b5c09f02d51ef61c189f48823216c1d1838303160f6c1ec88951182257c426894d0352274c3de89db107e4a943f089cb0efe1d5c20847bd88c61ef44c8816513750a1e2f0828690b707244cc4859a4da4a0a422c6e11785128e37084a2907f0f6c1ec88bf2526259439387ea8f7b0a741e189810f7a26b241dc1650ad223a442a9184903b07144b547bd87b2062c3de880f909a43e2401c39122651266184849880af067c02b8156852f0eec107829706020db4197889e821316a40844801a07e256c17947fb848a24dc087826e8f9307ac8a947c787b21ef61ed88948f770eec96247b9871e31ea3dbc5e525f6483c09a8957267e3d823d6c6c109fa11fa3cdcb1b06622d023bdc6b103d640dc99c8cf104921d9c04647558e0a43aa339c105053114763aa851d0b86174c25d9240803b0074339466b803a19aa083c01d020d18d600e863483af00740eb45ff803a17fa2c1c01d0b05119e00e846680a7007402940c7803a031a068c01d01a1002600e80088ef3007441f422d803a08b210ec01d0439086600e8218841700741054209803a0822103c01d040d080e00e820283eb00740fa41e5803a07920f0c01d03c106f600e81bc830f00740c3411b803a046a08ac01d0229044600e8110817f007405f408d803a0232018c01d006101be03791b28eeb2c7c56d82a115e5190e021864282f717b4850401d82f6094c00e476b919640d2175c0a30cb20baa3b2c0a305d51d8e37084ca8e9b17b42d48d588dbf256c81f86df03511cee93d92a28dbf4a446b446a78a3616842c54673843a19ae2f3811126e104262f687ba820f04240838031043250621bcc6c3009b08ec026823686330c7418c83788cbb049403487fa8c8f01a405188028c8b0aec95b4643824a31d215ec791057a0c9a31fc6bd278518f63e780050fa912be25784a90a72177218dc26704ca0c6a00dc01b002e060231ac193017e0dca2eac2451a29173e1d294048a130f0c3fa4469909a40fc82188fb282e) (q (ReplayFast.packedGroup 6 0x2be41c187e10f7a45f43ab832f16062c143ca8657116243ec29b87cd04f61c2435a934f01191d2645d829d0aa604a61d1860311f640fc0d48905102e23f4821943701da062c1c187e10f7a09e444b8749058a04a2522c1250c8d28fe1528b68853b049c5638127157a22ec09389a907060a8455d8ad3159201dc14e88b112da1c241b289d911fa2b2c82192a30fc22afc1a592fe946f0a8455d49a9854a2b4245dcaf5024e2cdc5618629875a18a2449c2a50ea91e6e59a898315b91d561508aea824f1d5409388bb024e28045af41278eaa06e4093427b95fa2bc44d48af2824f1e6c0938a371485049e3cd855304f62a844be8afb160e0624241944928e625b437d870111f623f4460884320861d2c81994172652049c373852d1125249e49388fc84f70e8413d83a111ea25b455c88fd120a0e0c4219043102e40cca349329079a04d405a8757059e456458e479b8f3628fc521cad7106e2a8251fc2a114022bb23cdc79b14022daa3cdca010f3528f655088451605286e19789808f3725b447d90951436241440b8a21165e0e0c9de93210f3522ee57c8b5511762d8251ccad71d5a2a8251bca2711ea28d61508aee84f72ab45b6818907025124301827b11f623f448288911086205c8199469079a02d41619321162128ce5b4833716d928c658193af160d28b61528b8894572bec513c2a115c5289657c82a516b9288e1528b8691bb0a9455a489391262372510c3c501a603240878114943717d499393670dde286a3aacb3715ea2d045008b43075e1d5250ec50b07d9286e072927c8dab4d3c3b6808c8923124436a48b982ee1ea445c4a17930223f250ac6f704191b963d1940a89331a0c24c42d58dca0b52509c709141528463989006941f1ae404646858d0a104a506c6e50726296a505c3b903ad09ae124826a94131bd457d492d8fae24b2503c5c1233d02861b68133014123e6137873d049223e2502c5eb20bd280e55e8d69160d27fe6eb8aa093fb1e8c046464582e219124eac23b13aa08d22bfc2390afe42ba4fdc47508fa013ca4149f996e62c64a008ab4853f213481f8843208623ec14f412d832604b24f9c1eb24fe417a4f8cafd0b362bda2a8c33715a105e610d81790aa110f6224843d1c65276610e89d885f30e3c17c49ed89da0cda17cc95f05f225924f5c5f3258d27a61c189c0928b0d2c4a249e784924d7a4d7c771135d278628d8587010a46524ecc5a50f2a1f2c36089d893bf0e941cf8bb693bb0cbc4fa49dba7161fbc9cd49d98b4a146c2f987950cae14dc82b858693631694a0f87998b4a1e644d849d58cce1b224e9c8fd120a205c4c749d1909a40fc44d898e8e4740043919006939b195400949ad83264e0a337c1fb0cdd033e4d680cf0061272e072943485af0b5c3e849c98d06197c24c49c58f362cba4e1c4c90c0527061d288fb2606241243ec33f10f9090e14480a7048526f62e191ce93770db48ab49ad935a00c24dcc48f02210b8e3e582e30fa50b6600082d8936b2cc41988b1c8d774a8c5bb46af8d5e1aec04649b3a5de47424d8c51b043a1e3c4d7c3f7294926b60508f1280970df402549ab92b635a481f90312652505c3de87470caa4e8c00949a98662269e3b081b08e77139c39d49a58e22470a4cfc41508ed26763b08b7493371dfc9c7829882af008c00b815693334d2c5bc4997830e1cfa315c97f0c55264e48e8294802b05a48b6801489a7147c269413182624de24c8c6c32311263e1c193b713e91efe47e8905276e1efa4c4c3870339261e836929e87eb0fd425c4807900e23724c1c603211a43d24c0c84328fd237e42590f88487090c46148c58dde0dc23c5c6c30f9919763c588df1189001e003865c8c8f001c323402d800e00b21e5c007079525fe00393da802b001c00a4809800e2022009c0070025230e00388c291bb001c46e497b800e4702315c0070c55231600388c4900f001c40347ff800e1ffa4bcc247043125de81f85be92eb304487c8c4a92e7178427d85b30c1525c61a293de92d7184472d49698c223f224a8c3f10b621eb2070c0e12795252e5a5859b16dd251636190d6928713f41f887410e1e486a4a0c3f10b7651da49fc7b7276124f61c4859c927316c43db485b90b61f82499c2b51ac921462f5819f04d90c2e426884f10e2221c18547c98d861f243e9463f8b5e18fa2edc6f901e643e442885da9263137c24190f901e61c1493b492783d650b2490c24520fe345437780e50bb52476097890c922f4c1c874490d8106060247bc187053523d626f88bb8e0a512245bc7b9113f1c9ca24488f89ce1bd4a24488589ce0cca42cc0690f8f039c310c8432086188231ec3ad09ce18a607994348c4f43d4846896c8c4b4fdca094621800e0e3c9a8819d22fa049401e9218860f0ec40c5903f12b60c1c4484619856a0cf444f45bf908225345268bc289a705149cc43dd868e4daa1edc3b126ba3554a3443d986ce3c621eac84d12be35a49d2877f02ba17421a8c69711e9001e00389d28023160c45d400786a2001c50080110c7a0f540c483db07b22214737401180220f72227c84111f625346eb87830c050f7631e838f07aa06241ed83d9137639bc46084d30b26166442088fb129a04d44cf8dd70c0602d426d87832792269a008ca01000f25cc1ea888f07aa18f40c483db07b2) (ReplayFast.packedGroup 6 0x2b0c1c1896f0b3a2b424b7cac304f61c84129838312de09d4a3994490c0619ec47e90430fc21f8c3a386e70db225ec43c82a895072aec4428ac89417070c54e479b821a07e413d8603130623f455d81c3072641cc54e427b89be2b220fcc27b150607e42e48a0b0f35295654f82a7154d1e6e30188fd20861e6c5238a609417043413d8a8303f229522a8ca29039507e62e481f90c0623f4821855083f304342e481c3048a2a1495f8713141607e481b4a858c0623f41c99073156a24f45514a83821a27ac13d4a8195da3ab455b4a7b854e2cda531c32f283a2b6a4d5c2a713822cb244bcaeb1d5a2ad22a8ca610386260c531427b8aa2043413d8b43112e137c5b648978c06260c47e890515de205c3de832f14522ae44c79481163909ee44b84df14f62b8c87a838d129a09ec4d59305164929ee0868a5594523c324d5c10d112e137c1d8941d065e09ec8738ae2912f0ec408685530c0643aca1a88fb11fa241481f9043102e4e940348a7b14aa154c30183b121d63474a1a88fb207e4e940348a2911f640fc9d288fd2086210c33d89ab154e265458f815f112d26ae482881711fa410c4d588fa94f742d4a0e879b070629ea52ac9ab0f3515460868a55021a070c2a88a33957220dc577839320e62db447e896c8aa304340e18a810aa20ed454f838f089e4d4c5198ada94ab2a0c52a88fd208643d45778393038641cc55c4a839506070c2a8c98309be1542541caed15030ed412281c3192623ec4b693d1155929f6387939094f70cbc4734a79848a0caa0a5c14b028a03fc081803094ef0d14107809f27c929d64a690f484370eec14c92e704360442539cd3105b20caa322c3bb0bce40fc4ad8c930f1a0d7c125821b022219140d24a6b867e4752029c33f00a50d6e649835b20e5297ea1c884c94ab25b45b6444f871e113a35bcb69155a0e3ca154127a072375a086c10d15f21adc086812714aa06fc5634a55875a172452a437b868607b43ce87cf06f64bda4efc1c315551ade0868af9024e06fc093810d13be2d545b085f321e2284c5638a5f09b6138c3a186b71689297e1d68a55a86a03cc5aa49df824e06fc08689de93f71c1427190ea93bf14dc563477189be2bea086c7710b9204323b8c127021a1dc408684df09d228745a34771838606fc26f8bab10ce21344ef458995c6154641b8aac821b049c0e185510b12043409381bf176a2e341c7859c8aa3049c0e1812713f607542c4810d037e180c47e90430aa21dc24fdc127038616240868127037e2b445c986e10f7116260d3810d024e29cc0ea89fa87db43d4571410d821a049c2c483ed14bd1626093810d07da142c52a81d50b1229da52ac127021a29ac1f6ca1d160a180c47d903f0a1643e41f68b6a947b2824581410d824e29d40868a55038628f43014a5594aa297e0df8abc94ab075458383b114be43aa519c3b3068607b41ae8f18821b049c53a8a5503aa043453b81d5021a0ebc8758705037e2b22086c593034e180c47d903f021a28ca534c77f263529560938a7514aa07545348a77837e2b5252ac1a7024e29d40ea8a550c0a23ec81f8a3294eb049c5358a73960a0eb4a1a8a7181e62daa086c3af1a3a180ca1a877f11f6039481f810d274a29be8588c8e94db43d455d4a5594aa1812535c1bf15a529a60df860511f6299e4ad888115911dc65ca8845177d07f63b8814f03f9299604d812094c7211454f4a61a1ea2baa51ec8fd208628f252fc6ef262115fe274857e94b72d4c2cd8b768b130ebc2c48a5a94bb2ab47568ae294b71b143a04a3396da2c1c87c8ad493f727ec52d8a3311f625b252dc95b207e27ec51990f911022b524fdcabd15f62c0c6c18b06921324245a849df96d62b4c87c8b0493b3064ca0a464987521922467c5e5119d1dee1a5877a8637000418d42e589be49f216cc2e505b126ee1cb89ba90070ecc401465b8746277a191c3bb0645119e1dd846686c7196c1b14541871e15023d5c3810f55171e1d185c6834716540d142ff871e0bfa021c04318e9014e1cb805288f7111c23d41b1873e2cb2093c9d916aa276409381b109c62d124ecc12709d206c42bfc4df168d06c60d88b5513b2049c0d88b5f09b617242bf89fa94ab200447d49fb95f20f8c5b049d983622954563457f8d8216ac2f987950fe21f2c87d88b10e1227644fd809f082a421c920857e91770e0c03f41b19176295409384df09b6172457d8ac905420e0c5718b6b0b561b040d88b6d1ae24ca43ab873d0dde4aec98e895f065e219c3e88aad01ae0e6c47c41b18f2a1f2c3e990fb0eae0cbc0d88b2494ab295445d812714b62d5450085ab09b62be42e48b6107061b043828881263a257c197904326521d5c3e8879d013e08ec84d847c94b729545af4a5987420e946044a55824e22ec52a81b909be136c2e48afb155a280436083a110ce2db44af8a57a60e1faa52ac12714a7137c5b54a4fa1ea2b7245dc12704f72cd426f8b368253176c59b4127824e154c13d812911762c1c55e83a5289250dc30188fb11fa241481f9043102e06a403489aa949328c457d4897a41e1d1c05ccdd7178602f405c86d90dce201a3a4c0d723d1191632280c6825309ec09388bb0aa604a4563829d15a914de1f18b54853b23d4564427b91760a743a483a30c0623ec81f81a902ba241440b88fd2086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24dc05e8a9d14aa23cea048aa0817b4c3482780bd11e524de49b81c1020a1754574493783822c02479d03f11e6507456448f3957a25f49d28a4527411ade2b38b5d17021adc431c1c115a11ade55a883715d6502458183e30d6d196e0ae83d68acf159c32d81c116b5196e32d856710c60704559486390c60704595486391e621144ac881710c61b8498680b5106e0a940e08ae9210a2c02431c86311e7070459e486380963dba32dc56703822e022b3c8f310c6159c431865b126e25e45bf8ab91712461442588448cb7218c32d83b112f22ca4596898d154a2c7c58486e1148e4ffc986894d1ae24a7c05e903f274a4e840b0864692f34d0459d890d16f5218e5688ac315aa2a7437083a5106e4c342658abb054a02d48ae90851579159e4318567126f2cb45988aa5163e1b844228837261a35c456d80b5210a2bca2b3c93715722e245b688370dc2176c577930d160e09142b34937926e243459b8aa7253e41b44224937967e2ad45b4883707b60f8c57580b5210a2c0a431c65b0762218c5968aa5164a2c7c58493ff253d218e4318b81121a2cf2431c863121a2c2c59b8987280524361c19305148d218e59f8ab5163227e419888628ec72e045238b3c8cb72d0c55c8b890cb626d43b148f396b62cd45b08aab16462b1c1bd838f26822b849828b5926522d7c3ab88f31a162c3a479d4010662218c5ab48d7921a33521f0c6b5069607cc8a942fda56a172c3cb8343284245943868709134223cc477854d25a20bf41f08807813e16d2205c62d081517fe8f4810f25a5102e38685fe881310242058806801f1e5c8f588d70d2a0ad40c883bf0fae003a424c841108621244ad88fd12b24aec9e68602926b180401788fd10862932499c33f1265243608b8742834b08b40d2440d843a16c420648ed843a16c43e548eb8f2e4594976833f0e121c3447785b505f90dde1cb8191077a0cfc15a929727520bb4985930905b2046c1bb47ed90a625943f6488b8ede4f723fdc6ef0172134231ac3c513263352314c3c503221f5c12292fd020a414c66a890d05290de61bc84d08c47080c35a8743023a487a2cfc71103d102e62058409017107de3eb83c325fa09141cb8937251203fc31a80bf03ee09ca28ac4df0c51129e1c987fa848f035c19e81eb20be17ac123822d012e085494c43798816102428a80b886ef25e48164107868a083c1bc81071a2a23b49ef434f841e266ca12432383d627cc52882f085ff026409042fd8d861f4a0fcd03f089d075e19d9480821b075c08681f9259e2d7a0fcc1d716c2075c0fc8b35069e075c0fc8b3516be0c8c5918383021a129c5ab82fd155606e456389c1260a180430192a31c52136c5878b45269e1b0439e86ef030e4c74197809f22c10bf60eb84a716ae0ddc570810d06462c8c0fc8b3507060e940c482ff05f216fc1bd867f254a1fac56382fd0dde4ecc32044a783ae0ddc57081f9166a2d7c1918b2307060e942538aab03724ddc5638b0f03161626982804b055e505c44d82571121129e0eb81f9166a2d7c2d2837715c204341918b23074a16fc4ad92a50fd61dfc377837b158e507c339815d040209dc4a28b0e86f716fc1c19305060e095c5e1437783ae04341bb8b5706f6043412281d72802343c587437783ae04341bb837b94522aaa1bbc1d703f22cd4086824504a60ddc56383c1020a19049b786ef02de05d42e780bf20be2c3a1bbc1d703f22cd45af8b550a4e1c841918b230706154c4e093050c02180c5e187e109b6138c32a8b450b3e1b04475873d124a24d437786ed0b9e188a1a7cb5d111e2d52191c1d716be1e74086834f16ae0c8c5558149161e156c2cd820a8647075c086940106462c3a1a7c1d7021a07e459a8b5f0706146c2d292f316aa2b1c1a7860309c6082e53b8b4480a707d41bb805282f30e941d18bba82931e741dd818f07320cfc23382b5269e29ac0bc91b7011a05c4105937f029200c4176824b05b1086e125835f0bce069410d810302210d3e47d888b120907e60fc85c90386075c1a78ae103f20ccc5ae434f83ae2aac08681f907261724301907311f907e60eb81f916be2d54271827b943a2d120fcc1c303f204342fc89eb03ae2d845558b0f03120e1c30188fd1086410c4c493c1292602d45ab85a51786483c1bd82c9164642241d5937515c107e65af81d783ae137c26d81f9021a0f04082936f02ea05bc0dc857f0b1202fc13d41d7951207e408683c1020a4dbc0ba816f02ba06e40df9367094e075c1a7896d11fa210c9678a80869f2cdc57182a716d1075e08681f9078204149b381bf03724dbc0ae816f02ea2a242538a01048a28841e0810526ce417c9508713037e27141a781d6894f2a145438a5d12da23f44218897111e2ae42538aee951307e408683c1020a4dbc0ba816f037206fc9b38d2d02ba2a1454389831511297696f8a5c95132a7c56d8aef15c606241c0839f034251cc4b686ef11fa241414d8817047e239c17e8870950f091485380bf052a1bbc82f820128922c7413b8b30950b2d0c58f8aa7166e06844b686ef11fa429c4218ead15b9075e0eb8fa3279e07bc08f823c8f371444460455183e208f213dc09f024107e613d81f90f3615424b7c2a715751546568810d0bf61544541427b84f627ac086427b83f204343cd8ad512de2aec13d898292df) (ReplayFast.packedGroup 6 0xf6e2998ffc839b07041ed81c50c7e290c10b8add039a2b0a31fc50d26c50f6e59a8ae105422be219cc2a1153d0c3e1508aef07c6289a185c8011081085e1508aec839b2a9c7568841207e43e459b412795862aec1508abc82370a8458240a7817a029c08d8127038606fc5598acf094e4f445c24127814e06fc5808acf16b6029c05e811b0726073458b8b83038611c4559836716ce43e44268843024d07365808acf075a0e4c1c48b832842070c5958ab3055e07345c2821706162d9c24190f90e0a213426a88432086262424f87de86172b3c3ab876116e216945b384830e0a0ce426a877f09ba1f2c3608b4c842f2b3c59582af0712062c5bc9185109a210c4388989047e40e20e6d42116562c0456783ad03160e4c0ea935516f24a04197830b2309046e57480a70c7e2d6a053cb5b017a2cf45c1811b039a2cac1878991048a2e140538acf03220f0410b8b17059b44fc1cb922d030e07a210bc0a7159e0e0c1988216814f0e0c12989bf260a505c99486d9014e2c5c84280b501ae0f6c55940a7870609d4198804b0602226c100903f060e0b349d080a70f0e2014016430f96b62ba41878837130d0c3e57481cd16562cf45ad8acf061e2e1432bc37f29090c3e0c581cd1656046c5c18b3d16b602f438883c3134a4b1c3f98b790b9617045b3877f230a120c187884d162e210c82188951d5a36e42898ab30eae2dc40a68d3d0c661f04a2a41cd82362e0c05e81070399085e98e86ef03d1073605e8b8302364aac5c28acf28122b3c05e8b8302364aac5c28b5b15d243d44a6903f274a4e840ae80e512e1046e5c18b3d16b602f45808383039a046c59582a115d2085c5c28657162e0e5c0dc8a091565195e4fc804a842f2cac10b8623162d085e5b3848314022de45b382030d6a49643bf90ff0dde235c3a18a1d02ba136c5a688a5080e20fc444411b83222cf41de82a115d2195c58b8397056a0cfc1bb930b26121d9c08d808d042e0c9232bcb3d266a2e141d081b915664ffc99641cd967a2c0456788ed05422ba432b8b17039a2e146b887c9a6521d5c685432385120c1a0e6cb0116ce43e442688430d8607340f5834b156648e43e48323228e22c43b788068caf2b3c4bc8b2b055e0cc41508ae9159e062c1c183a1148a2d9c55990f9255a2dc4185815d0cae4a02522c39b16560abc567818b0742035c5b390f9109a21c411f826e91db2b3c58088ed12f325e45c248ed8316459487d87970dde1c343848b7916ce120c87c84d5109a137444a8b4d0a261b044768b7094132d9c502c705110227fe98e8a1b12bd27e6997889a930f06e4559497987c62d9a4aad1850dee1fb249bc6f71411248630c8b18921b0a8c56e48c986622a92324c3310c91218e0e08ad28feb0f8c5b4476395ea01f61f18b3680330ffc00c801700f91ade7dc8ff9087e3932270c45d09c1176e5538b39027e2c2a270c69321620a6205ec4e116b602f42ed8ae90c7f20dc0e18ab28bb713845ad80bd037e2b3c5c086e103862acc98680b521122c042ed8b6689c3072405e426995de078641b8ab88253071455340bd825202f45c08b5b0ec625344ac9095102e07845b382a516020a9c4908ae883c30a9458086e11656012c1538b1715d207ac1cb824514f209a43548ab2817b04a405e81e116ba13842318b5e8a9304941e544e1930e1384295c2a715c1138627082a515f113860e28aab16462d7c1e185ef259e1fd45ac877f230a1924187884d065e520458741e1817a04a40f084e10a56070455d8837038a2a72295c4630a562e1c15285488a570e0c0e08ad1159245f44a690951241138627084630a56159e1538aec89c3118c2708b87054a2c12270cb8707460e0c8be894d207e1ada0f0c0bd02521384431852b165a07845818b870c7e159c4a6463fa6521d5c31f804b1a162c6231fc89b0acf40fc87c8b688a572bac41b81c51569078659681c5156a2e1c1e185ef259e4b043fa8b7b0e2646140f081ef0b1d13861c1917d12ae256440a8817054a1384295854983822af2295c1c115824ef4153915d15760e5c0f581c5218a4ac454e44e192b2205c1528957102a0e0c15387bd065e13845798ad712f2012c55089ff15e2413c05a81eb026a2812270c94d207e138456d8aed230a4b3c57344e1838a09141c18959102e1ef44ab8815129a40fc270904f033a04d405a852b20be2712295c3c3065e17bc96792c10fea1c4c0f093010a565004198863f164d14ae5849185162913865528ab7230a4b3c5584129967a2cfc0e28aa713362cd41c7884512ae2054827895511922534370883715ba06240948135212a40fc59b848309c24a3446083e50a2214ac59c85df0a92168459d918512422c7a094c12915e902f605e8567038a2e122b3c0bd0ace071459e45678ace02f448681c516b524360dc83a5054e0e0c8be894d054a256440b83cd065e24dc0e28acf121a2caa49bc979126e50740e28ace92f307145804567817a07145c040bd8ace02f45c28b4316c22ae45c48845106e2534577903f054a2c1c0e08ad507461ade69485d4817b159c35b80bd167a2cd45538845106e253456e897913370704561497992b642d495e8af4817b02f45ad82a715c225e44c3c1c1158d25e6152940915f102f61c183a50dc245f4153894d12ae2564152895b102a205c9d783cd065e)) (q (ReplayFast.packedGroup 6 0x2cea441c1bf168117662ec888291eb0404462c1bf166d1fce0df8b428f3316545bb463f8b2616643db8b52877b164c49f4101877a0404578401187f20fdc00843bd82020ef43cc810d16362c3c38c8b1521fe2c4437781b91546113c84a863f143a2c323ccc3bd02022c6c4f98719854a2c62294c7190d26161a1dec3bd020206e455143bd82020ef458e8b0f11ea2c421dec101077a2c4458e83a10e0a43a4a24859309b6138c3db8b0c877b2c4458e888105f22c4a1bbc0db28c252820e6c8432086261a080c79902022c140e681b915410736086838115f2073458383770b3a2c0a1bbc837124e2b5a0e6caff032e0ddc43e8601062623f40e6884314720e5c49943778ede20dc2278ad712b60ddc70d8af2820306e43cc8aa10f3214a408083bd160a2bec3f9800f1606221456b47f392222c0c4428a8715ad0ef608089f3160904060808a2315f640d45814101960a14141c088c5020221f430088fd10862c1c1d2802f14aa293456b410187021794486860111fa210c0ce80b513fe0ef408087f2877b27fc2f283bd252a20fc0b981b6918b2ff4516887d118928b65fe890d118b180447d895b118924362c98aff0f6e166457b487d95fa165457f45298f3214a443e890c9447288c47d490d945a40cc09a8afb146224345824a3194620be457e4a2d9082288e4ad8a488a531e6443e8a190a5121f65008b048a531e64294887d160914a63cc850503122ff4511860115f628b43018135160a243456b8b0715fa16fc29482f9118213043f54a2397fa288c47d4a8b89c651f2516cbfd20662104511c95b160a231658388c50fd5224e1528b7a8f331e6451688931516288c00781b912220e0c5438aab0b3a2ad2543c34b253204645434a8b94a2224a544c8cb206a2ab2543c34b07b5224e5168892950b2ad4522c2a7153d290e27f87b681fb13fc08080fd01a20fd2516ca2d124f06e43118a5116be2dac55b84df124e180a516c21707c34cd410183e124b127fe0b68e7a93e714144d8c78304051e664ff879903722ae23ccc9ff13e60e043cc8b61171616745c4834b0d860f6c08c91468f3327fc4f98a19145917d62fa876f0b4a26c428d89130f321f2c0ba90bb0b0d27fe4f989ff0372290c55588f51559290e1528ab514330e5c2829279140b092438fce2f0e3e1a243a149ff93e60e5c1c089ff1486281452249ff93e60e0415283970742295450c89fe94bb179416d4a5587020e5c71786ef13ff27fc3f54a5181b64c82522c10d072e2d545b5844f12b64a94094837712661dbc47e94ad16c5290e0868b5911ea2d9250cc70516d128262d8885a93e706e419c89f3112527e67ac8b6893e727cc1508ae115c623d457749f3874214141508ae315de220438282f921d243ac572859309c61edc56f49c58aae23024c3ca4d282d112e203844a92f3386c4ad844e92e30a9c577490d8ede4e12480c50526c5013610783bb068a1e5ca20942525921eeca07820901fe040c09786bd009a00c212ac18b07524614426884310e209546eb42ad855a3c62476c79722ca1f34384870d0439179e2f393710296033433548d78b7e132c9f9935c914b095c43847018df61c044bd488981d201a4310462592be256c3124569897243641fb8568813b027421ec889087a1ada444c4370886111471b44319c9a510c2188e3e813b522c7254099813a026401846df80361df20a8c01702a10f6610c81b6842b40fc1ec86df2742085407280d11e2600c2179c95f109a0bca3f7c38504821fba431c0ff25cd212e6ca823c907f03443f94805900a313c60a4807813e13fc09048058dee302a400d0790c811fde082820f1a2a5094339824d2101135e27284d68fe712e425d83f9091e00c200ac13900291fbe382914c87b30db41ec47ed8ffe24023efc84b2309074e0e881d311211f063c48b2e8f4f0e3c1c68a9e8f430e241c78aa28f0f1bdc00f47558f0e1d5459f4787854a243231fc48309ba28621a6d3d115490736579878915fd04a6592878916c902f655287891561029e05e81c9014d02f605380bd025207341a6863f16810d3631f834c86b71fb48c2434d83822b4c30b81c517160914a048ab71a1e27143de889b06b622720e6c0a7017a07341a647838d6a1d0a1a6c63f16bd073605380bd069a073203ec07d16851d8e3b18b428a630e3c29841cd9336073457a458f8bde14341df8d5d0fee1e843d387090e864f3c04641cd8a1a2cdc2418179039a2cca1a6c0a7017a0d3409441e192be07821a6c63f0699141e1f18b6a89ab2a841f18aac87b707ac82f89f30fde17aa1a6c863038a2c1455b8b6b21f2163c426903f03d6226c4c78b1a839b13741a684d48253029c05e8129039905e628393f08253185c28681c102522cd45708b61158e2d7c0bc85ed0b52184c0e285c307b505e630b8b6103822b1c0c5837f02f22d649a08b230776071455585bf283a324c197833f047e1eac2a18b0f059222421edcd7f0b7e2aaa0f0c34d257504a60f08add106e04a20f0c1c10a1a185c0f08aef1576071454f838115da1e1c2f685a902120cb42e18ae51afe21044a68dd72066483c3c183da8f0f143450e8ae315ce2b7c20384dd1fc61386270841683c307040e281e10dd6505c41b894d153a40fc4ad86570f1a083c55241e18c2e07822b5c56b15c9073605e81cd014d) (q (ReplayFast.packedGroup 6 0x83428d85e507e60c3c2c98b6b07c643e455c853110990fce1a4876f0b4a0fca187c3ad14e24b62106c10d041a0c3c87b873f14b61bbc1f192bb155a0be45b1420d875a4b6430080f311f623f45b68aad0c1a08341c7832316490ba6067810d03860ba42a485930f061fe43e5851b0bca214455647cb8f960e445b5834910f91f2e3e58aac90fb2e9c6238c491302257c95e47f98f06164c08687f90a36179431188518a5214c44af47f98c462d8c3e5c2f90a511e0e1f1863d171115261d6854925b118361c883b3056a0cec78c8d6517591526079860111f6256c294c5fd16d90c3e5b583e317150ba608681c303aa0ba406d837314e217cc0ea810d075a4b642c985290a3617944d9830e8a530eb40d58b6b0c7a2ad40cd8b72861f146c2f989af0b0614a430642e983aa2bb453883ad035640fc15185bf15690a7e03b80cf001e0a7c174810d03aa0d241c881c308e20d9487b8ad5061e164c36a876f07e71b0c3ea430f8c02083447e87051aca2e3a174c1d503860d2456a8ad11eb2257c82185d707222aec4c08a9c853f003c5694077853e033c0078077159a0b7e28a8b6480ef0a7c03b8b5885a70e3c96c92d70c02234c080429f821a01de2a1890100ed09661d692d901e62d92124c38f0c0209641f988fc83370e3c14f407780ee0ba42a180cf04920b4c0cd82d30a0a0e0c16f859312ea213481f904311f6216c3018c4b09c630f216fc3ad25b222ec15080f3065e2f8419a8ba88337312c87c8a5103350b4e1d685fb129e266496c80f31895092661980778b56150c16982490a920ba40678077061d09269bb824880ef4d3c3ca88b105be01dc2c98709011a1ad4924832f075a22ea2a4c54305a6033c174807d075a0b7c2c9854885a72d042a180cf05a6286410b42d3801e033c2a182d31681066e1c1884d207e210c82188fb05424ca45cd819b17cd0b4e16982168a3b1bbc7174367875a1522169c2d31e190ba6067800f0a3a003c067854306ce17ec174937703950ba62a1800f019e0ba41b346d5958a166c56542e9801e0ba406745ab801e3c32174cf0d1586092451b42dfa69e1e5445880770e121b5404686b50f95092606c8399121e141493c921f06ee09b412482df0b561b04174878f0fa11c36384878301190d9e1b3851d97720a845288bae86cf3c341cc8ac30a0a0d9c93c82d314090d9e1508bb085a717cc3eb8399121e0364282818f13ce49e4a5091bb243e26ec2c1836705d21474169870d0ff11e1e4a781ca8da71b8c1c687868bb30eb496b92d90c0201a407388fd208641bc3104543801e033c78685430ea9152696c80f3166d150e06b932087e7210c00a43c792660f521aac72d0e66007a19ac397142e180216bc3a30706062c2ca94ad11764b5c47d88fd02ca058482183352652505c446875904ae0d52009c3a307061804a1892d7005e0c4c87488fd138201a4374904300261d649944259805e180447d88fd060e210c12c8dd682bf0e8c47d88fd207e210c81881ab206651a409e81390c8d04060348549209d02de81f895b274640c40d592bb26ba150c0af84c9020100561c59487016e413c01e8014819f2bc40678b05001e2af44f78b0706920e440e18aa108e20d946b2895f109a23f495d93a10c06132457d421595ae221457d40cf801e17ec06781ca820300f432340cf801e2af457a8b05019e1b4c4288b07020221445838af50da6164c1cc8abd01ba253c43e89f10d82243c0a182d7067e1e743e88757265208544a642d795ea1b4c4a7887d13e221445838abd14320e6448780d909fa1b042f485930706063c1e38af3260a4ca43ab839d09760fcc24685d90f1e0b5a428caf50da62af42fd88eb15e621449bb91e9129e2bfc57c80d7230a297c56b48518b2621f44f88795116201dc36087090daa1f2a369c3830e422af40c583a312fa17ec30088bb28624b5c47d88fd00d240fc4ad9043282e4ca43ab865510a22c1c50190e913821d1c33d86cb002625ec2b1892b1cde13343694851865e23ac579918515fe1e543c54101821a2bfc43e934112522bca067c00f160a033c5838b0315ea223c57d40cf90a2164c5818abd15ea0e8c080838308d2167481881ab15f2057407280dd129e48fc43e89f102861e5498c80ce90a32af45818af5074604041c188bb0b3a0cbc57c80d903d6214482f48eba1f623aa10ac3b1042917d60b2881e82032c0c1538ad6801f040400781bf15e9003e0df800f02022c2a1a8c3511d5e47aa0adc5f51749003e0ad8101001d188e54f82a315690f8647a88fc801f06fc5a083e10c46003a1f0c1bf15ba0a8c1f08b3e8beb2e5c5d08ba30bae4234a56400f801e17d247ac5e51086410c9a88dd7241e04d405a87570976174c47a49118b3a2b82486c1f32895240e6eb80b5262523d62f289410a9d225e2c993892761204e27e89028ef7225c5ae45f5922207ac1a5877b046d056e080815b037e17d21f6c3ed16a917f644089f88beb06e455345558b2a2aba0adc8f5020206fc5a187051102257c4b189651026232c0ad810d166a2cec26f84830bfa4ba42aa84d082b7040447a815b110606fc5a18505071e22044af904312ca232c30184e31666282417c8b3882b7220c0df8b4311022594465895f20860e3c59f871b2856139c0ad906f166a17f427f8add291e2ccc8e885990bea) (ReplayFast.packedGroup 6 0x2ae20d9c4ff0b2606440ae81b3238e11e420287c1103a15b23e0cb3b06262dfa2b3c5510eda1d9c2b38213040a1ed404687d30b6a027c10887db100e08f406582e704e5159e11d8237023e046404f9460822b04141e0936f02ea05bc08a830f81a20c3a2a8c09b0aa1138614c82950d120812261c36d06be4ea21e3c4ef09c62da21b2c17d1695068e5a58b471692068c5a9433d95522ccc1708b52859b2b6c70d8aee82fb16542cc8b4882db08ac1188364810b0f040c88245059901761608077020a01742b38d2d037206fc042816d060a2d0455b8b5f171605f4227433594a62d7a182c7c11715021604282c100ee04140b6c33d01f304140b640858ace14141608077020a34b402e8553034e09d42fd87af010a0ae440993b10b7613847fe901d1d963fa41e380f9106622d447a83050232404c3568568810b154c3d785fb0b6e4d2c7658db31ffa407430088fb16d60f1c19a84c32142230404285631e59204e27e8813132d24b69a88aaa924f0db4486820484e3037413848f59d96396c0308fe9078e4874340840e867b0cf49ef45eb8a562cd22b3c2c100ee0f740b98b410706234a0b9c2c100ee0f741fa8b410ace2e1a0b6c20f1a2a05cc19e816d049617ac01848b18f4e22c2469cb870b3a2d7a458c5c90c0623f442190430ef60fb48be888515c118d61b682b50c6917ae0f893a70bd51ace10986b3047521be1b689928023146c0c885e5125a1234008483f821a2df2413c3c126de05d40b780d1061e048404d811480bb01745be47c9820a0f0484e8673052a41e483b869304090fd61cb80f581b6419a02ec2c100ee04141e0810d26de05d40b780d1061e045402e821714ca125408281a704ea047c27f89091d96396c03080f480bb043406885fb00ba03441fa85bd083b179441f405d821a17ec08f84ff0b7a053c1fc81f100b90fce5ac83f315610f1e7658fe9098e3ff207ac11d023e3a5472d80a3006a03d441888272426405a1b2d27f05290d46042835086932e242738b6c866b132426390190d263fa2187c24b1e25085e28d90a480ef085c1c88077001e0cd41a489ef061e18ec0e1847106ca0f1ca56860105d2164c2cc876f0faa1b0443e8ac4878f23ec47e903f083a46146b28aa486cf18c431687b4861f003c0678077042e0cd44f7834907220c3c1d982b503860d9c293886f075a150c1e3860309b618041c8863d1af215541ea8933155915565b0863f15710d9e1c883670aaa0f1e5c483c7156915561c887c907aa285449985548f93275c55c87990bb10d9e5688ad5153a2b2c17c8f58861f070c3e4886f06ce0c3c2c98599071e21f452182f3089e167481f888da30a2cb243ecb5326822c82437cad115aa2a744f68337142a2b1c26d84ef0b261edc56247c985d252b42ca88fb06ce256c5688f5915a91d265418ad0866b085c31d83348a8723ec47e903f1e32210c0d481ab13ae2ae40b18161079514465c38d7916bd127e5308b5c883b359454e433580ee003c19a83bd877a2b4a174c2e915950ef6597934117150d9e1d6860125ae23ec0b2895b165a3d64598433593ca085a185cad1158e16741c78a0a848f180c26d85530c020ef455b421786ce150c03b80cf001e17ec10b87c9066a091c49481ca848f01dc06783670f92107410b8543066a091c2cc85930a221d244378b3116422a946b8830b0d82290ca0b94692936127c179486f872e0e0c9a0918502ca2ae44268a1b0b8d1446067807706ce1f2420e8a352682223220ec543042e003c067807706ce1f2419a85fb10fa01dc00780cf0a860d9c10b87c90bf623ac19a886f0b32164c0e5855302fe47a469e810f0a221074446c2a115b510760c5918502ca213440f8ea32086225420e9416866b223412385950f320f8c5b14247874222ec96b87b105420cbc0b28aef066a2cc41238ab8911b17ec475838310de164c2ca8599164e2d248c281650d8221342e39043065e4df4994486f874250c496b80f302ca2c923e4c217019e0d9c03b800f0f922b2c3b7886e8f9352b447e904305421f2455d486f8542342c55d4217801e033c03b83670bf621bc0e58749042d21be1d085532696180445d88fd065e0a848218aed26521d5c437488b8a2a2c9243ec74903950d9e067800f1586150c03b85530bf62d041b385990ac22ccc360834b1115214658f934116851fe61cc890e8f971b1c11e47b99586461458f478396e60a9c572460d8bf62cfc56e833309da175c59a8957129e232c2b08600861f2ae455a895515490bce591934116c109662ca825885d32c9c9a08b7684b34b5c0b28b2d163e08361538ada80ef083400780cf00ee0ba4187825903860e445668b7d06922ac45bf898105e509664f785fb159a09644cc93b10a920b7e16f8b588a93036c9e5430f819e003c03b820d159a0e444f285490c1a0c3c1a4847106ca359442690f905e63132306cb5907e720dc573430f87e60c3a2a4c20d1562070c03b42e9819e003c03b820d05d218345bd84ed0dc21ee42a4460d96f62b341c88b59038618f43068ba90f060d246268f591302257a3c1c3f3142a2dfa306c63d13de18341f98a910bb118360e18ba88a93070c55842e9801e033c1068acd05d20a8c5bd43f38bf6164c4cc8a4327610ba65f4863d17c10a7e9708eac841b033c03b829f021a070c174850513ca)))) (q (q (ReplayFast.packedGroup 6 0x85e04182c100ee27ac10b424ba82e0bec45242178aa6006c5698b8b042e2d045ba801315d907f630088fb207e4e949d08069076223f4421838300fe2704197941d03f9085e0e182c100ee020c4f58b8b00360b0403b8ad30c0223f442188fb12b640fc1da8553274a4e846b4815d00d21dfc2e881fd26a62adc1c58aec83fb2a94593898d002a2b6a0d9c5f9036507ce32a831321d219ec3a386cb0cb9060600d81ca82e71c44717408380360b040b9808303fa06040f98b5d15a22cfc5758a61106e0b5c4a68ab516e640fc494888c83e7020c0fe810d03e618341c182a7122107ce3d3859d0bd5020e10b82c1049607f44a780830c1a1e0c0f98aeb05ae2dea0f9c24b042e07f4041860d129e0e8c3c187f9028603740b982c100ee0a9c2348ae7206209640ae80b3056a0cfc95380308107085c2fd81fd0ff2050c4a7824b01ba17a40b982c100ee4d3c0a4816d03e62cfc575838301660364018826b17120f0c3ca91c30412020c2e388bb02ba164c98c94a681070cbc041426b96e6154c2fd80130b26529c27f8099082a12ec23e848d0d5d07ce1608077049607f410b8173269e1fe40a180dd016600c41358add03e625c41e191c304120d2c041426b910a29ea041c211010501761d8805c8497006c568801b1505085e00d85fb039607f616080770bf205ca0fac10d05e62d620f9cd8315c506de4288b3a836b360c59b41b380363c320b9c173021a144447e9043036a06cc306849f054e291c57041b5803617ec0e581b382e6006c0c0851111fa410c0cc88fb207e46140d182c111d201da0d1cb2321ea2b6a0ccca6d158d06060868b5916f61b34573416d87460ea458f407980f22dea0a3cac7153a3ab455d40ff9422400207dc4ff25b9034e27f82fe8167092c07f848f019602ca064c4ff21f9020e0f98237046a198c089816c80bb0ea45984029a05e1c5a00dc05d00520b0403b801b078206441cb8245020a419c06980c905aa09141e082950ede3d0c10882aa805301741a582c100ee041400d805d01f6066408682c100ee34b43b783c1037207c401482b508ce27fc9cb808314d60af40db90a10efe17340a380310496218c05986ef030e047408c81b303461ad4a3786010afe05be2cc8b44828f07f426188f6810700a415a82c100ee4e5c02e80fb003627fc233876f0782020c018824b10c60a54385832111dd020e0fe84c3052a0a6c19081b48053066407d801b00ba06e40f8810d058201dc696876f07820bd43618029036e172c2e08083128a151c1b383ff0a16027c9f2909d08f9020e3b785930b621804a2a88fb11fa04d44ad8843059a24b42bf92cc80530b0403b80fb14fa0174361801b0ede0bd40cc81b9021a34b41e0802910de05bc07182950536020c377870b0302051c178931f0446023409093d509b61dfc0d141b58572061a0ccc0fb120201720b7c76f06be249c17793d5195a242c11d40fb81f606d20a7c3f109fe11d207dc05d06960b0403b805d003605bc082876f0782053c0fa80fb19aa18d487f92690412243498f9285219905d62e2936881f70f043b78105029e07d40b780fb06da0adc4378295036e08442e6803101a202ca07dc3c10ede04140a781f502de03ec0a382f105de0d7c14a829b044a066207dc10501f64a140ba40fb878206448db82ef05da0b641258031012e03ea0fac105056a27fc9cb8175861e00c20b7c5a5042e04520a7c3f9029e43249cf40fba47605d438b408596f62cec03cc2a715cd006e160807700f2021402e8d2d003603ec32086ef0e1e05bc1a5878b0efe06cc0dc81f503e106ce0d981a283eb52b45ab8aaf106e2b920d9c8fb11fa256c82187e707da137c5b041a38c0623ec4ad87e702a706cc57740fb8372006c160807700f2021402e834b020a29f40b7927f03e60f041b6835f06ea064407d82ef026a490436185510496043469685fb03e251440a993ab280e42843bf81f50242136c28581a30b6a05f4a3141f5821a17ec04f811f0b6a05f4300849b11fa210c49641f1821a0fca03cc2c100ee006c02e81f1078206441228397245a04140f4906703ea04343149323052a1a542e4909d0e2e41dc135930b26b6088c48e811d1caa3f0c7f18f2900f2403a11ec223024107c600d81b5837222c20d9c98316c1066675a87cc82eb084c358823a80370174480801a82df1db43b38205030e19020adc5050e8503e62178fe48057170c44c401b80560b0403b810519aa0f0402e926921fe082499a8a01003606e4880931e80570b0403b805d00560ad407c9410805701741a582c100ee0fd40dc82c100ee01742fd815b0d8e1ac40b785b500561f3c3da8175044a49fc4004175a0f219ca015c5fb00ba1b1c2da86bd0d620b0403b810507ba12541e08767040a13843e48641045608943778175209206d41b28f6b202e00ac7e44175892a0354532819909b606ca0b7c05d0d7a1ac436382c100ee04141ee849507824d3c9b7817502de045410280d103e2299432084db0dde06cc302819911fa1f0c42182f1026a08f4a249033157108f69a88aa68367523ca248a5a83333dac76590171d2a0984175415b858201dc2fd83dd020a01741e081910aa204542b387d50f9a164c2da877f013e201c359823d047602d406587b500020844018875103661d4c09a860111fa210c0cc815b0626) (ReplayFast.packedGroup 6 0x49e40fb810d01a61ebc1828de11419052604182c100ee070c1cb801b07ea04342e4860311f623f481f904302920c2c8c28aa5165a21145914149a0e62ac2069c10d159a2ac49e88b7e8107020c069801b058201dc2fd8149029a06642c981750bf24b1c2e58d3d03950666069814d058201dc00d8601036623ec47e8905131640fc8218817033205f43de903128620cbc9f1417d949e2cd20bacaed16be189c5b5414d8292034c0a6817d125205d41348b6082eb020c0698149029a05f449481f102ea16642c9801b036e062c19f82b5058201dc1dd852707623c642a18841129a180c3d387e30c2a1b0425a877f22ce35a493a81630ab205844af8965117e208424b83cb155505d600d80d3029205340be8929036e0b0403b85f90a4e05d415541b7958e2aec41b8a9c82fb053416080770bf2034c086801b03e6164c0be8599042e07d40db887d045a2bbc59887df21e908b604186c129364d0426f8b24842f066456a9349158105f60868acd16b22dfc0be8b3a83e7034c0a6810d003605d43008ad516fe278c598414d81a6006c0a482c100ee2bb40f98ad316be2e2c41b90f5156e05344a641f380360ef4069883e829b256c81f83bb19261e3414685fe8293020c069801b0bf605240a688eb036606f42ca8b5715ca189c5b141bd821a2d64573862716c906ce30088fb11fa40fc821819907da068c8c28216829b034c0868083058201dc0a4871100364d2c0a681bd036607ca10bc10d16b21bfc57341f38036034c0a6810d2696180447e904311f640fc0d1918516f906f6069810d269609aa0d9c2b716810536086934b0bf616dc5638acd15962b2428984831b6639ba0a4c0d3021a006c1608077029a17e40a4824915a905261608077029a17e4069810d003617ec0ba856102921864086814903ea085c0becae70cae2ca20bac2c100ee17e4069810d0036180447d88fd12b6410c0cc83b125ae35a40ae877f14d606dc4f481a2829b034c086801b01061c84160807704ea4d2c12c40dd860a2df2069c083058201dc0b981f301061254069894f01ba05345bf85550b3213f45a9414d810605340f980d30ede006c16080770bf2253c06e859302fa0a6c0d983bb056a0cfc78c88fb0c06136c0ba83f7037a1e449ea41b3836e08b42cc81b285372b342cc8ac482fb1dbc27e917e81bb020c0a6801b058201dc2fc80d3129e17940f98593269e146c48989af037a037455c8b6d02fa2d4a06ec51b01ba0ae414d41bd830e0ad419f8467037a081491142b98f4e08b415c860309c62ab4592837b15c50ae647e89c10a822a9214dcaa716662cdc0bec541151503765628a9d159214c454540d383e60b0403b80dd05720a6c069817d12950ae63cc8b7e85370b0403b814d0bf207cc2fd80dd0ac2006c0a48619029206cc10bc59505d106ce5588ae706f62ca20a4cacb0b2a2b3206ec1f3058201dc0d980d314b6020c1608077029a17e40f981b301a6523c1c1814901ba085c14d859b164e270430184e316c50a6e1c18b211382180c26d881904af1004125c6650e8506ce160807703660532116cadf16420dec5544217829a07cc04182c100ee17e400d86d515962b5456186c109fa0e940698a9d05f2295a0f9c14d0bf6006c16080770bf21e1c04182c100ee05cc16080770036020c0a685f903e6125410b822d04932ddc5a18b7f05ae2bba116c60111fa410c47d903f058201dc1d88d23274a1dfc0ae8a6b036e0e0ca0b93291382195459481fd8316180447d903f11fa0ec48748d2327424e9441086cb0cf61e042b188c31cde1334054887e83e7020c0a682c100ee17e400d8553134a07f40a48217031605b430092d711fa410c0f98b4315de2cc41c1824b117507ce30088fd208605b447d818b0aa608b41c194172652270441081f2845b2b7458f838d060e095c3f1421795aa2b0c1d290e90dde14141b841fd8f4e085c30088fd1086410c3f181fd1572293457741fd8c0223ec81f88fd03161e9c1d881fd274a4e844108add16722a9c0348248842f1e9c55d89351539053610b8593010608b44a7814d276213f43db8ab6829b08b410b859301060b0403b851b135e05345c587110be643943cf87a50b0608149af414d842e164c116829b16820e0c0a6429b845a085c04182c100ee0a6c38889eb21e24ec42e588130ed2225a14dc083045a085c2c9801b15a62bb45c5838d029a4ec45be84fd10b64d0482183d5165d053600d8ad30bca146c14d90430a621f8455b8757029a152a14dc95f109a23f495d93a10c0613245b5422d842e0a6c00d8909058201dc2fd81cb01a702cc3fc80d9045a040c069429b8106085c00d8ad326960b0403b89eb1716070c5b58b75156e066c3d382f9274a4e846b492bb02ba03943bf86ef099249ac2e88603047e2cbc18388fa842f17ec10b801b05361e1a15bd43101ca4b4a14dc9e50bf6085c00d829b0f0d0aae5a189d715720e8c169429b8536085c155805d0a4e0b044e782d303862ada155c33b056a0b0403b83910c0223ec47e941d20862bbca448d650eae1ecc55c429b80362b4a10bc01b0582085c569826b16822dd45be82d715d909ae00d8083058201dc13a872113ca0966569818b0c022e2c47e83b1208643a469192d725b219ec576838d005e1f8441086db0caa1d1c4bd892b0e0e1334737856316f9)) (q (ReplayFast.packedGroup 6 0x2b4c0a6883728422aea166c1bf00f10a762a18b6082a704345bd893d08e901e600d8153158e2afc03c893d15a101e60a9829d157a01e456a899115a501e60a9829d157a006c55f8ac3021a2b34563807903e62b045698a2915760ef453b8ac4853b054c56189a902a604345668ac700362afc561837d15a60e8414e8ad506ce2b2c564896d120a205c02583cd0d862b0419788ec853b054c563829d1585054e0dc807881730d9c59c40798bf6072c00d81530a1601e45858aa316322c3c1c0859c80f314b408680b900f202e416682e50bd62d72172c93d0ef6210c44e88fd0096144499a8b2c859b02e45428105059a14ac5ae42cd859a14446bc8b890ef607cc4208b2d12b60d3a166c8fb11fa256c4218ead15de2bb41a782cc81730df408283c1021a09140f482950dde080429982e519aa10540ae860304ee23ec47e90951086410c827813709a202e449e8b7a89a3175459140b9927a271c5b4848309a2483c3ad80b885cb07a4377837d05c9150e49e8b888a672aac49e8ab48a17054c080850b0a5b2cd428cc93d167d142e20a850b093d145e4498afe8a1712d4270c4df15f112d625a860289bf24f4581449f91ba2a821bccb3515ea27b459f42c5821a2bfc5bd89ed08e90b0e5558aa1157227b455a415380360b0c0a98b0b15462c3c162883715b10b1600d81e90b3e2c443778b1d09be51220a9cd2d06f204141c4849f021a0fcc16282e50312054c2708b6116aa2b841d284c10b7e4ffc07887e91182155c300415382a61efc30144e189c2137c5b681f3066a041c59242c5821a2ac455c82c503e61bbc9698aa486f307a42cf86ef07120b9459a899508f22a9c59b84df12da120c22788fd25d2425442190430a2e0de2172c2c505ca13cc26f85cf16c113ce2e78b6c85cb0434301944911f623f45b08b7f13ae2db484a88432086120c172819d209e1f8c90784d1014600f409b86d90dce1d6c20442c595720b14a2442c38586040224fcb3515ba20dc55342c3858613cc26d849e89e704343018905102e13cc2858b3b096a2ac2285c60311fa410c42188fb212a0e2427e8b35132a2a9c59b904f0906483c09b875b0ff643fa27ec905102e12d40258ab7266a2a92279caf5160a012c99a8af2893f26c419a42c38492180c16283e705862d8459a8a59093e2d52161c96d166e2db443382c30c1d092647d88fd120a256c40b84f304922d0c25a8ab884930e244408aad04922cda279c905102e23f41c48af51542092458344e1821a2d9426f847487cf1dc457c42c59556137c556410180ee003c55f400791fa210c81988fb207e40c482183a3070203c490780070a660402003c3a301e2001a161c38103120b0c1f38841129a4a2c81942c385860b1497d44c38bca02cc4219073285a14c428f8903250a432a25ac3a101e1127e9ff888089370b0c1f341f983f24612078c38711fa4ff448240eb81d603c43f644978c8e133407780e9118220242b1874b0a31121e282871e890b0cbc17743e7875e1a82174c38305d109e646f92a283bf0e8c0c5837d286e180c13c88fd120a21c4821881726520b144fa40f780d2062c2b181610f02225424280f7106220344bd87ff10e20f9c0ef82c50cc10d561c18355113e31ea23cc10d167511d60868b5888cf14141bb443d8b2610f220ac5c9014d0d961d18364881718dc2054077858201da208d06711f103161d2891681870e843d8405780ae0552001c0c50006030a05dc5d7079602ea1facc671ec90f7e271830a87bb0e1c09f83d287ab3f1c77f853520290f2e15e894c80d704fc03543bd89d21664966438b87624b642af9274870b1b3c3838873125d0b5e1b382d686eb0bb44a64367922a52b203fc3a500fd0d961d883ad18010a5e95d86ef052d0cfe4e9896c861f0e7c0fe430b876206248758603286a23ec47e84cd0f3614c2182c84110860bb4a3e422d8312180c47e89051086205c819822d28d10bfe157835923090bee375894d057a00ba17ac54111f90bce1d789fa85db40fc4ad86a6833316640cc4283a86e0a0ca2442eb8d4e180a174c9c10c0502ee3008a150175034e27385f4817723ec81f93a511fa210c1c59475290e02ec092903f03160ec40e980d285ab0eb407984e328690b4e42082bda07e256c20893a48573274487c40b78702012c05b889a83fb0e0415781fc856f0cc452542ab874640c40d5806909e6235441788391e9909ae425908684d3081c87f425987ee0822124d3b711cd08b61c283a52216239a10bc25d1f4107f619888d683ef06243f741f39c36211c02541f1a55e2532035c59500d507462cc8b3a836f23ec47e895b2086386c0d14199805e1ba40fe415f929a255c81f88150352040681f818b0356074c080413d87460dfc300807f027a0f7c47d413d86fe26ac30040b79382180c1d180b703a20c1a003c3a3071e062c300943125ae23f4034884320862084827819d02021f843f1815f027a028c32a852d000e188444a8923090e120c37641818e221cfa0bacd69274a1e343bf8a6e81a7360c9d286472741020e033911f18bd006e04182c100ee006c2fd80d311d2072c1dd8245031e29ca069c083058201dc51480d2829b04345638acd15aa2b044bc8a9c81a717ec0698180829305949a0881f09da2e22069c083058201dc1cb8245003617e41da81c30292) (q (ReplayFast.packedGroup 6 0x154c0178ab7074a03c41238078829b00bc05b814915da06e45a08105005e02cc1e08ab71716154c01783a503e608b45b58b2f09c62d440a6934b16ea1804874851311fa1304974414d8a0a4f2c1f880d5140e0f620a4c1050782141412280db294208f414a40b7805e141405b89b1037202dc5828b41005e13f4a56824716e903de5218b32816f02dc076c901005d02de0dc8b41005e2e2c55b851d0b9d01e616085fb0eee4d2c2db899d203500be08680ed08ea00bc5bd801b127a2c52017c0ed08ea00bc05b8079021a06f45b284a7036903b605b80f713be03dc0768b5d016e052457c84150c060ccc47e831115c1052607b80ed16ba068c03c40f781da006c05b80f7163216740e187a081ef03b405b80f70386105430188fd108624f455a83110ef503de076807909be145449e8b6881db006c01780b700f2069c08685fb01da129c38880f716be0bf4319816f036503de01780b701da129c0e18079029a40fc8c280f7005e03b438880b7094e006c03c81a7021a17ec17e86330366166459040f795da20dc3138baa81db01e40768af916aa0b5413d8b5e81db00bc05b81c3003601e40d3810d0bf603b417e80f70a2a2ab40fc8b2481ef0f9c2fa8af281db2c1428a8b6a805f02dc03c810d005e2dfc0768aff03860fcc9e88ab081db02dc03c802f021a2dfc0e1810d00362c541c483b108ea0fcc558844f16fa40fc4ad942103564aec1918b28805f006c05b8079005e03b41da80f7161e2c7458c81491af22c2458d88fb06864f4a07bc02f053a02dc076802f038602dc03c80f716ba2aac05d93d115c103de07b893d156a20dc57540f7876a091464988fb1af24f4455a40ed805e006c0768b0f163a2c644f680ce81db00bc14e80b7005e03b427080f703860b0a07bc079268202dc1c380f713462d7437b92bd0da64c544af81630f8e0e2a07bc3ad031627b4596844f07660d0c81f895b055a06ac14492ba81db2d7c5828153171500be05b81c3016e00bc03c80ed14662d82076c3b501da03dc0db814d155616fc57041b7876a069c64982bd06be07b40d9414d91f625344b683ec81ef4d04a10834c81db05345af8b8b048a324c2278ab6805f006c05b802f163a2c6c0e180ec805f02dc0e180b700f200bc0768b611572113c41b903f15de4614a108b3081db02dc00d807901da07d4a1087a115c2066413d40ed816e01e407683b3284207b41a1835d1e32253487a844f153d03b603c934101ed00be00d8b0516be2e2c4e78ab70f42113c81f895b057a4e8495d8d69005e0f4c07680e70e061bf43c086e70c5506d628a8afe834718f45aa415393da2e1a0a6cb5f17162adc576814d150103de5988af312622c9205bc01b01ee2cd4585851901ee02dc0a98af513222d020a9c0f7166a01e428a8b3681ef006c05b8079021a03dc0a98b0f162a0e0c2ce8b190e22068c58481651636207c319857e8347054c00d8b0f070616740d18b1882a703dc03c80b706fa06d40a982b711a606dc0268b22836f01e41be81b502a60adc0db893d165906de0da837d11a603dc02680b6836b0df407b8079016e06dc15b81b516be4aac59141b7821a26445be41b5816e03dc1be8079056e068c4c88b2e834702dc07b87112556068c57683351305068e05b80f7078601e41d190a7066a272a07bc0f70346006c38c80ce834703dc03c84e1082a077a07bc079021a06d403c83a3003602dc07b8af9161e0df41b382b716be2d5c591879722ca102c38488ef16aa0cbc5e040f780f2006c0d180f7019d068e03c837d056e02dc0d181b722ca1e5c2058709041614541b381df16c610342bf420b86fa06dc1f3860306ce241457e881713ba23ba0d1c1a300f106de582833503bd06d616f8afe8347222c57940f78a2a2c4205bc0f7016e2d0c03c810d16fe006c58e837d056e2cc45b08b8b03462bbc1de8a7716a5068e03c801b163a2d845148ab9067e2db20bec1b5167d02de00d80b7161611e459a8079071205f405b807908f24d0458f8b3501ee42d4514844f154d02de07b801b00f2043405b8b0f16b207d41be8b5f058a23ec30085990415051e9a08355165902de07b801b00f2043405b8b1526820e0c5848147058a29d456c40b781ee068c0de810d016e28a455840b784ea01e408680b70506113a0d1c0f700f24d040a3826b036e068c1e58600858b0af4a0e832f00fd09ae1be807904d615fc53b8334828f03dc5148146853f360c5884283a16a2ca209ed341057a01fc09e8a6284d74d041d8818b0c06347447d903f057a40c403f8563065e39bca0e8483164903de03c82c500f20d9407b807904d61d8a0becadd05f605f2135c079053e01e41b2810d059a0f8c5b2807906ca0b341f1801b162201e41b282cd05420f8c00d837d0506030c26d84e90b260af444d894d13ea0cbc1698aed15be1b0404f826a85a7164c0a380d70736136c5b5857f0fc21b043ab84110fa10b3603c810d15fe062c1f38afb0c06347424188fb118240fc2b19030858b2d84583851516d903de1bc8a2500f203dc4f687f481ef0b1403c80cf12fa2c0c1be8d8309da35e4153943521d6347447d88fd11fe1c9c37886f30e5640fc15e903101ee01fa14fc53715f10536169829e828f3c3c03cc07903860b345638079029a2b244b688fd1086051c3e28ad2829b0b3454e8ac700f2) (ReplayFast.packedGroup 6 0x6fc0d98abd036e2c0c0d08b0503aa508457f8af301a62bea0d9c1b303421f14569863d16d5076655887b7169506ce0d08393036e4fac5c341a1837e081c0ea801b036e1d240fe8209048206841c681e903da0764588863d163106860db81a10e9207f40d9820995d618f457141b383660a8c5b441e996ca18f45bd41d9875a07640f48b2c840f06dc0fd41fd842a2c0a0fdcb0516d62b4c31e8b8683db0e540f641b781da04040db8b7c83f31a3c19441f3908626220f4caf305462b6a0ecc18b05fd06de95c810d1426141435c874281d7044c12f406b837e1614160855300d60d0c8b292b50f2e50840f689a10e26172c2e0835d0a9a1df407581b7040e4f5412c854e836f154c2fd8b730b2a12f43ab81d90f9a1f3c35785b481d72d745b4893b15d501ae5688b2d070e062415791b9075205948c28b6916e62134421819d016a06dc03580eb169d06de8c2884f110e2134421885516d205941d48b5d082a1dec6898317063e155c82d41a18c462a820a7d185164a43e457941398e1a1cfa075c59909c60c5a03dc6c10a0a03644a883f10b6243f40a7807b137241aa048c79326c101ae06483f10b62123410e85c4807b06e4035801b01d601ac00d8b1100d6003c00d8aa30f4206240808b19130a04141e08553005e17ec2738885206a223c63d8ad911f623f458e86d70dba07a412288e51086410c66a82951bae4d44994815d007a1d5c0488b1302724b2c1b5875909121022048c84326a204d4839835d231a036c261939f07ee0fc404890ed0b7503ae0df8b0a80d706e40a983c50bee1f5c0c881010aa600bc0d080eb020a06fc66a8b37154e2cfc1a8806b110a40d459c8b4115ba23f406d824509864edca168295143e1d3c2d882231666048425788b281d706840f980eb00d606fc59c40eb83e606dc0d088c5071200bc273903511fa23fc4219043117a375c9a887e1016a00f409a81370eae4e7c1f283f1037e265457a8b330df2166420381f901d611320fcc59909ae233445141f38342086a0dbc1f90343054c080802f034204141b381b1036a06dc5b18885206a2b94078839f0baa2c9a0dbc15303420d9c0178101036206d40828cd501660b042a981b716d609a402686df164a456c1cf8b4701e20b720dbc389005e139c81a8c7b11fa23fc0788843208622f41cf8dd726a24ca405a81350eae1cc49cf83e507e20fe410c81f3164106d60828cd5005e02cc1e28aad155e2adc442903504d22a7c48280db214e205c136804b154a1e5c10c8f4103f608220d8cab516e62e1c0c481b515d6013459681b103f906d6134810519aa057405983c501b6429c1228295040209dc596879704323d041fc8209279e19ba0d0c1a1036a01ac2ca873b155906d60d081b5036e07d61528afc836f0e2401781b709ce0a94442903518f62c1456b88fd11fe036c4219043117a4d4499481350eae1cc48ad939f15ee0f940f9c599089506de1528afa836b06d40d0c101005e2da455a8b0328020e8425a8b7301e2138c0f9860082a706e40808153036e082c0fa81bf02022d0c59b86f509ce06843fb8b1e843706fc553420b836e082c0df8b37049240d2105c1b703f304040fac1bf167d06de08081b7037a0f0408281f503f22db4279872d116d07e6442888f206a2bbc0788245073e0a541078b3083eb0d9c080802f17122dcc1d280f10c020b740f9c593039b290c5a741bd836e0f24124860306920e942e793ff0bfa28f20dbcab51572223c556415382a6220a0dac2a5154106661538b88820300bc0808901033106ce4bb90f88333006c58d418187120abc12a4101805e141403c81c306ce2404080414983121892080c553005e17ec55b8b7507c2091a03cc01b005e141403c8b0b02022c740a481b9157e06640c08173019d06661d18383003600bc0d59431109a16642ca9043161a06cc58d418181e62c420a4c0790036040458e802f0a0a06042d54101803601e4585802f0a0a12540a48101038e2b641bf81b9157e4d045848199058a2c6c16b8b0d129a06ce5048b128203006c08080cf07c62c420a4c01b00f22c2c55183810366052455f93411612502416285bf15b1052603c801b005e2c2c5518b1b036604140a48ad90b7e256c9528e1b0efe509458441b38b5601e6017890100f1068e3b18ac282df0384598414d81c22c82083cac101c3071c361820f068a08dc6ca839c816f164c521829a80f32d0405b8079005e0df407b80d901c22c141e1871106ce2dd456982b7165e086c95940e1805e02dc07b836716ea2b4c5b582d505422d440708aec81ef00bc55b836716ea2b4c4e9824680f32d0407b80b70aa600bc24a837d171607cc0a98b2f15a6071c03c82c515da23ec0cc860116a2164c362894281ef2c1405b8b8b0a0e2b4a05bc0b71a5a00bc05b8149037214140a68389020e2a9c56e8b3706ce2ce40b785930b3203da0b7c01b005e180447e884320864edca43828114120cf405a84e30831041e01781490a0a041c0b78aef06ce2ddc31f8601039a23f20b7c189005e05241d281a30b2616640b7859516922b945b186c10b7e173c9ff949b09822714952416f805e068c2cc8593074a06240a4816f045a16fc2e793ff14864a945a38557098223020d1c3a501e218020b7c02f01e2180416e859314862b7a083cab903e6041c55241539716))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd43bb899d25460dd4806400f807a04045c38ad306aa2d02001c003037e0044007802516062bfc086850526c62c12012c00f15ea2bec003888f160d004601e8002801f003c0df8002801f00440128003001e01dc017804901260ce42e78705144d024e001800f000e092430184db037a036c86c848d090d0126001800f004a004403b802f01260094001800f0092180c26d82a50132257c42193c116ea4d8c5b94099910217f49b18b6a8127004424f850526c62ada03bc3af05822cdc5538705110200bc87590e912be0bcc26d859310862ccca498989026a21d42ed404983120df41d788fb11fa241442188172926126c1e64025804a001c3f98002804b00bc0038003001e004455c940116ee17941d080f1171600945bf86010c06136c31f40258006003c1c482c1000e146c2a085a5113a4bcc4da83cc802306e4001c003157a00440018077005e00940498a9d0132276c0244099805e2b340808ad1016e2852049c003002201dc012802f03862b0c1528ad115a601ec024cac505e62b22012cabf15964a8c533894c80230124001c003004a004203ec2ed28750096017807d154200942f28afb1b060c145819351020204d457f939b160a2bdc2d283de80fb00bc0e18af506aa2c0c582810115fe2bec03e807b0b4a2bdc27186c3293501f658283551606033c57e92a30ab625342c989f105da231a012c0cf15fa4f041828afa80230044001c09300fa0f8c03b802f162250045b185e5000604045b289db16d615042d2895f109a35a495d93a527421dfc377815d01ca00942c64003805e0f8c588940116c617941c78495000e14a45b4895f066e000c424904309b6026416d8b6a804b42c40124099832e00bc4db8b7b0bb20cdc2c984ef03b101f604983e300ee00bc0038aad1622070c06c85e9071201f46b880c3147e1f849518b6b0b261414080875716c62d949b8839d21b24a540a283f7091a10743c789e0812701dc0498101013200bc0038b1d16fe50045bb89db16a60b545b64099812601dc017800715722c745c58b6d21f20b544268b53208601ec35d4093800e2e2431e8b6c80f3001c55c406b81b213fc064404d800e2e2a024c00715a9007e4218387292620844bf400386ce0e241f183ad03163d6437b86d3066e28544af896112ca256c98a801f09de157c2ae8559208620840b1816107161b7436b872f117e1f84073848b10fe1d6c3108823105a202445588c300060fa4343828510e2024c16482c70091004658380078036001c017890100222c6a003c01b000d009e12283c3020a0a5466a832124b1001e0088b19002207a40138011000e00bc01e8b1501be0452003c02704a60044035804d04ea2afc5518b11000e40d2035c011004e00bc0e381e8809b01ac0088b0a804f01dc00880cf0e32004403580771615004603c80ed0132009c03c80f7022200bc01e80b3020a335408d94010362004481a88fd01e2210c821839f025a179416d804d165104b65b78177164d00462fb81910fae2d945b1826920f6169400885c48237044407b8099004e2ad45569035122a06d2088c099007a03dc03c8a010a2d03de035809900f200f45008b3a81a700bc07b903501a503de5b18a43168d034e0e68b728133034c013c079005e24040dc802f01ee01e40138099022206cc0e385168133009c01785e901b203dc03c82c10fae046c1e180b300ae1d240d983a30be61e548e187830e2a4a8c4a68957207e232c0d491ad0c02180c0ae80e50b26136c96d858d024226b404c920a8237046c5688b6916e609e4581411b83ea4a8c4ab88cb054a40d457d4027805e03dc1be8079004e071c3a482b702360a9c0268b2c823707b403c402780f204b407b811b004e0a940fe411b805e2b445b48b0303be0b5426d816b169d009e07b811b005e17a4013813500f2036407b83a308d2053c0d483bf0f2e05740c7832f064e0db48d5418f874600bc1be8353117627d43ab85930b322284467876b168d04b61b3802f0bd203dc16087d7025a2dcc1df878303ea015e1cd8057004d04b61be8acb056e2c9a07bc1b901ed04463ca85f3031e1f5c28d907b0b4a161c246848f13c200740888693288e243a07bc02f00f2240403580f7166e2b744428b3e81ef01ac01780d907362b0c59b8b3f0c7a419c57a4057848a04b402b40c98192123c07b411b854a2af207bd39b0b460fc42698099133e044203cc07901ee046c0db8b7d03f6267434c90fb165d07ee5b581b915a607ec5148b0483f700bc16a82a516a215245c341b780f203dc0dc8101145207ea07bc02f023603dc5be8ab728022dd44ed8b6b16a2138c30189d301e22b4c1cf88b9165d03de01e80f6823701ac5a0407980d606dc01780d916822bb408d8b6b110a2e1c282807916fa17cc87d830d165e1e7c3d286990ad2267208dc11b168106de55b806b0312034ca00803d16822bb40db830f165d06de5ba88b916f9034e786806b81a600bc03581a181b64222035c1b703d206840ea802f038606dc0d9806b040e136c27784e7168e2ab41b3893916c5081e0d081b701a607540d9806b037e1d2430188fb11fa40fc821918507121f8c37181ed809a2b6a035c1c301a606dc0358ab483d3006c56c8b19110a2c420d0c1b703422e1c2738b6a834306dc0d08b8683672b9c5bd888516c906861998aec81a7) (ReplayFast.packedGroup 6 0x10f400886b708763f12008c44728d9003e2148082800f062c1c482af06b206b2001c01b002206fc01e800f071e001c080802f004a2afc58a83b116220c140018b1302be179416d8b1a8007009455f803d001e000c003802f02022c44182801103422b644c2838f076a0be40cd86a727424e94301806911f64d4c00a4011800601dc082802f000e14140808025104e2c52003c011037e001a008c03d004a2c6455f8025053d001e012800700222c2a007c025001e2a8a003c007163900f60038b1d004b0094024803d009a015c017859314861794001806b0a3614c44af884d113a23f4301817500f2138c562885d037e2c840258b3280f3000c564885d037e2c940258b3680d700bc2c98a430bca04041c38b4b16ca138c301830b11fa241456693b7102e06fc47381d080af00bc02480250b260134521803d000e2e2c01785e50202001c5a98b7f0a822a2c5b6404d807a00bc024940116c601342338b4915ca138c30188fd1086410c4c48261178501360249401007a28745ba403d8092500401780250b2601342f28a43007a146c29888fd01a60f1c301403d805e000c02b803d0b322dec27783cf116e2b9c0d081d0807b015c0018b4f169600f414d809901762ccc9e88ade80af001ca46404d809250045b98b63000e2ddc0178003110a223c57281a116710126012804d071200bc2c9800f0006001c55c8049156a04045588aad00ae1f849518757155e4e2c2f2851b15524dc4a52853b09c60164301811511f62a7481f895b0f1a29a46b44057800e003c55c8003129a255c4ac88cb102e180c176806b153a2a9c42e80568093001c0078ab9005e164c001807900922aa41e78a9f155a06844478aa680930e24017800f09fe012442d4079801e2abc95180499512255a012c003009201e4012807b03120e1c30088fb11fa210c9e0807d00fe0eac15790e911221bbc11f8641016e2b4a03ec60111fa210c9e09043005e001c03e93b702a60b8459c8b3b14ba2d0203fc1bf158101ee03c806b0092009403f83ab001e01ec553407f801e2e741d2807b919222ea03cc049004a01e41d8800f00062a9430090e925b20e2447d89c10dde03941838aa7047e49aa03cc18b000609d41c383dd07a6180409d813711f623f403c81f28093000c13a8025009206241c3860111f623f4421898929264f0409d813700f201ec03f81bf016f180447e9043108600bc0018acb0bca0b6c56681a102021d2203fc00304ea06241c388fb11fa210c4c493c1292604ec09b8079000e01f40a9885d0f7e2cea03ec7bf158501ee0018275004a01240c483870c0223ec47e884313124f04a49813b026e01e40038ad302a621745be407992b640fc1d893a1274a4aec6b481d3092d0126024807900d7003c035407980060124012804d068650747ad4049804a003c0244077801e3c32035c1bf15390096012806b005e1794003807716fe180417a8b8a80ef000c00381010c0200f45c488fd15aa210c82189d3131241bc5a180b521122bba035c025000e0f745bb4057801e2324473404d801e2ada024caa7074a0df4001831300fe43a43bf832f0dde1eea012c00f00f1004e83283ee80232c644478b10801f000c0248011005e004c02680250bd2006c06c800f111e015c28281b9157e2b3403587570ec22b2c9b885e7029601da035c1b9157e1a64083405783722b42009c1b91591004600d804d005e00441c1800f002601ec012805700d6270405b860309c62c32035c05700360134001802f00220e0c007801300f6062c01283a5009205342718d1d289250dc30184cd01de23ec47e88c1207e410c3a593a50fc627343f04057800600bc00d8025009a00440e3838303160e940078ae3162203842c48b248023004c0268049004a006c017800306aa2c645bd8b6906fa02dc0358b2d013219140084013804a01341d28049005e006c06c800f00060d5402b81c7070601f456c8b130026164c2cd8b0d100e027c07287ad2866365419787ca80fb00bc24a8025009201341aa80030036015c1c1807d0a0a003c05b80e10d862c9c06292a30b262534176949a816f0e9419889c1263a270ca19407d8036000c13a8b631622156c951859b129a255c982903f11960aac301405780362c645b98b692546253403e8956809b0124012802f01b2070c0018b3b03722b0c1d8804d00d62ccc59b8d8309c62cfca1a860321d6141407288fb0dde133c09086450532089c58f90b127463e62026c01b16162ce4951894d12ae40fc4ad88cb05d62cda024c1c3000600f4080804915862b441538a29157501260808025005e0364001804d00ae28a41c180fb01321664024409986aa2d3a02bc101004a070c0be404d8202009401785e90036070c0018099028e0eec02b8383009a1e0a02bca790002015a04cc01b01722c2a024c00300921802049c2a715bd013600194ad009304f447d4025803600bc06c81c3000602cc0078007163a2d0c0128b7f00922bbc1538b890a0a01343ab876116ee19ac0818077812e0482026c00703862d0c001804915de0a9c5c4801b163a00bc007869902dd012600181c7005d009600381c31686000c0808b89054e28a4577401189c6423a007c01b163606e40e1804d001e006c017800315a62d045be8355170e14145b5801100d62d44271860305d223ec3228b2e8023)) (q (ReplayFast.packedGroup 6 0x2c634d90b108a2002403a8121095a0c5203dc17b0395009e004800100b6316c85884510cda1a6c03a8087044a009c1468291016201ec001812100ae033406d80b3039636541c88272819b00048d580cd04e23652058d0b10012114434d80750242015c05880010cda016c1128c5b216200240138291051a1a6c04383f102a6033c07e85cb02f604cc05b82bf11ed03f625684b30369033e04380d081630004336805b044a316c8588009041e009c2c080570162471c2be8130816342c400484510d3601d4090402788a21a6c03a80870e7a009c05b914f0242051402b80ab804e12b40db4009a1621144112800905261cf401380b700f719b402d90b108a611448a7817b0c250026336822521620694920800900f61144229869b23ea426c34d810f00564a5425d858b091a27f203dd09b08a2114c34d80870bc247d44de87a90f46023403d87430e3501ee39e8491016e000c0854009a1361a6c004817123e9002602d8c5b034a426c0dc800922a2490400090b108a2114c1108087044a00c405580b1063203f46ca880305ce1f4490285e1010601ec15080ce81fb02ac91f8393240a178407e81ca8013016c336800102560024058831905b249740ff41b9851e0c7484d417b8d36021c0bd41b78e7a02dc85085ed135906d64ec90a0834b42c41f880568137026c04b8030833b4b8c85b4011802211fc00d418f880e006a0bec17d1cee0974744417d84b625720b7c1c1000602dc0bb817d0382000c9b180b682c3034c0a3c0bb0662032207cc47d01f2006a052c3990349024e2f2838f108614c40ce85d306ad006e00d8b330392029200dc05700360a9400d816f036e2ecc0b08aa9012628ec0c78c03004a1ef40da832f028e2fc2012c2a71136227481f802482c30714052401b96a2006c5a981b715ee2d3c0b082a115be02942f7836908ce015a0b0c161014906de0dc82a7014a06dc0c741b9831e02940e281b8836b029402581b4837306e444e80a50c2e07340498bda839b02949958b5108c62c840258b0c83732aa40528617169e05bc0c48ac5039a0e8c0dc41cd81264cac58641bd831206e69db802e804b0e8c01291ac836f185c5a741b596a2118c590418f80362d4a084c50126c5006e0b78ac5021206241c083a500362d1c9d7895f10421bd40c7903d11124c520c7c2a7003504260c780a48037006c05280570bc22d3c0848b50803706d405281c516a22aa40528b4f0a1a06dc5a780571696119c56f82a1003506de05285df06d216bc2e5853103c106d605281c1158906c624a8056835314341b8402d83524f8c0d5401f803e00b20c7c1c51551061e39a901e82fb070405341778a0a015a0b1c6d3033503e60bb817d01f2063c720415fa0521c9c0b1414b8682083c0a5863b076a0f4418f835d06be06fc6b08d152566107c08981170d2208ec11a8d950cce07fc2a686e50af21e740c3847713a9052e1a083bb07a20d741078324820b12744a486ab01d9009e0af87230e4a1ca480f40058d5a283a001c003037e0262001c14b0206001400183c1020a091439b802701b6015a013c26d044606cc0904005820a009c0a581b1000a040a0d8c0270176052c0d880c9020a33540ae83c104ee080408182450e6d052e15381b0804f06c4013814a836713fc02b41b1837e034a0cdc6f7257a4c54939885912bd065e5c48b0316d20f8c56841918da212ea0c7c17d085a395a0bec17701f2110c2158e4281f3111c22280f882ef10c4a21844908663f6a035c06b218105d60c192110d39057e81290210e5e402a080c05701e317840af40c1956a071405b409981a60a9407d407d8dc6040a002ccd5078a1f5c0c8824520a2417c510886e800706fc0b787210132000c38d807d01e2474406d816f204a338ca50873103de4084112822f1f1e3ea405380050d6240ac0468303281602ea04cc2750782041404c8245052a42c402b825302de069c24a80db2942088c11281751d9a3fb474c8e5f00da028c01a8177018102660a580d280fb01f404c40f18e42143c078900a81330404152809880fb0a8c153807c81cf4ee407341779dca20920bac7311fe21cc421a8e6481e3139427580f082df0704052416b83e241ba0b1c73320110586281805682bf140c309415385b2448a0a7c0fb01e6041a0a6c2a101f5052e1538102828f036c1ed414581a2015a09ec4b900ad04ee0ee883d13ed04de4808056825b11bc0278400823710ec08d40038006201208dc0030c3d045600192808223000c5c8410d800629fa083c003159d040e0018ae88203000c5e240fb80062c0207bc00309e103c60018c4481db000c27c40e78006308a070c00316e1034e0018b3c819f000c61a40c980062c5a062c003137d030e0018b788177000c59540b980062e1205bc003170102a60018ab2814f000c5c140a580062d3204ec00317c502660018bd68107000c5f6407f800613d203ec00317fd01ee0018c1280f3000c5b3407787620bdc4af884d1ad206a43bf865a80d716b492040698fb21f6c04640578006029a026c00312e6029a024c3c324ad00f601d865108f500be1c1911126ba1eac265889b113a1b5c370884326a204ec1648891014a030441282a50ff9009644481a8803706242df8837207e256c9d293a11ad24aec3c28563118202a42668384802b12c49224011813a) (q (ReplayFast.packedGroup 6 0x3cc1d781c3029202a207bc079110203ce0a580fa81830e4c03c80c300ae030405c81c301b602a40c4838f01e602ec0a580fb11020ebc4af895b04de08fc43881d727ee0322079c0570172068407d8669037e041a060c7e50123000c053407781e603dc568812701221f940cb80c1016e01dc5b99401124103de5688091016e03dc59f8b2d038a000455a837b15d5049e0488ad1016e049c3bf8d6912b6071455a80010b7e2baa093c7e516f62e1c0cb8ad126822cb41dd8345041e2904a07919302ba04bc98a91e527dd03de0e480b681e7070405b409180062e1a016c733030d000e0298003000e007e02b801f12e617bc281836906ed007e02b8503003e01243bf80570c2e17bc23185e1004e182c1b48593005a0724012c02516762c7c5618a2f167100b65968ad116f628bc5b9402592de05b41538ae70ad62b6a00fc025005a118c0e487750bde015c2818369039225cc013809116762bd459b8b3901e6007a048c0570bc2140c30585930bde0da44b980271456024457f8afd031e03da048c0f305422b9c00f8ae4805b00940e48126804b17bc02b850306d225cc1bb40078006014c0128103005a03ec1208107004e030c04883b908e2032403c814f000e02ec17e82a3016d02460a680d2805b040c01680d30206015c0b982a7016d00b61e180270186041c0e1814b08e202a405d8181019100960298003012205940488057020e03140e3932b034202a406480d300f2009488883a3131e0cbc0a3884d0059024602b8901016e1f1404c400380a6070402b83c5000602dc10180910a0a18c409c405380a62b540e080b880a7015c0298b8912022e2a029c17f168602e40c58aef054a2c1c12281351a2a014c5c5418b82fe2d0c0cc80b900ae14049b18b8a82ff072405c4135848a07240e28b4315722db402b80db13ae00943de905f1369014e072825300a62c74a1081350746071455c81bd109a46b20b2c0b7132202e209ac0d308c62d0a08dc96f158502b639980ac81eb38f40678e48815f02bc07a41099c8e033472940f78a2620ea07ac4ab092503be045912f00dd03a62f6907a817b47c40d2409380de0c248eb405da24203da025c19f275500be00b8400803f046c2898165031e12940d6400180020ec401781c9036a4ffc95d86ef003e069c3f29409126e065c0d48b0505722daa017c001003e071455683e311e500060e280011546015c06d908509a90006017800100962c441f1940915e1012e1c783b1034e012c98e87eb065e52044af404b80ae036c84287e50dde24dc7178196805f07240d387e500ae036c0d190851615007e3f2805d034e015c28181c5005e26345529401165e2c9c59281c90b5e024c03b81b512be21340bf81ab01de007a017c3890316094c01781c9036a012c98283310d32226c5e1931d074e1d6c3af903f03a60c1c365867b048606aa017c1c5005e0724553402fa682071455885ed0712015c025802f113635644ad8ab5253e2ab2000c05701b6140c0e280bd268200045588ab715461d3455a82a5210a2a82000d34106e6015c2f0802b252a338c13684b9136619b40748b1b16222c541f185a90f1e161c5788001266d03a61c19305241e1d5c1cb826f047e0db4183884111364d443de8135090902f602b8b09072e2c941f180f515e5007e95d8d69074a0e0c02b8503038a00bc00f889d00962c9494f8b2d02122cba00fc67b0316410c95180bd16c62abc07486fb003e483a05ec77f00ae024c1eb80bc805f015c28181c5005e06dc2d98376836f2adca008b74805f015c06d81c504a616bc2d08ab716fa070456983a30c924ffc597802f170e163c5b58b8b05720a5c582402f8c922cbc1d18189037a00bc152884d065e00b458241b59682266c0e28aa7034e015c28185e128022ce42d780930c16257c4268b4325764e8403b86ef01ca068c59d90a707761ee203ec07d016d023e210808e834b108435240f7884203da076c42101d905ee21083ea82e31084207401b887e006a0a9c44100350546272801a828b137400d41318876006a096c439003504ae222801a8237165c00d410b886a006a082c433003503f6217801a81d710b400d40e38856006a06bc42900350346213801a819f109400d40cd8846006a065c4490035031e223801a817f110c00d40078752001a058c439020902b601d811a8157047c07540878cca04b203dc1c10005003e01d800e80b7008c0a84027804e016a03ac4370035016e96780fb00b604dc05b405b854a0754069402780ae17cc2d480f08013097432c827f055221e443b89250e3a1872000c05b0cda0004043869b18b642c403a822108a20024013909b024202ac201807b04ca0c6c06b8267017e0c6415d832728b2087c0e583d7214101ee05580b10002016c62d90b108a2002434d80750242009c84d8d9500f6070c401824f01c501ee0138d950cda016c0558009000242c4201845118b61a6c03a81212136021c84e851b26ce02b401880c7015e01ec0e5914f0bb902b60b88e7a8157000402d8c5b21621144004869b00ea0484013909b010e089406c80db01a212cc6ca80ab015a200c06585232141032e34d8087019a471a058c00100b6316c8588451001219b434d80750242009c84d8087011a02c402b80d901b6032c06884b31b2a094429285dd100603360bd887b2141) (ReplayFast.packedGroup 6 0xcc028804524520184293809304fa3caa049c0510a6a149c35f86630cce08cc01980452452525c2a986bd0026022c31690b700c2030401d8665015e024c7b48ee7275607142de40af8a4e215c38e8bdd00de028c814818307aa012c74940938a4e00ec31690b70046154c317864b1e96079c160875d012640a415881830af636ac1ea8e93015e0562049c683012503067058e631cb2060c81480918d061d1c049406180363992022c08b002608cc333864b008a38640d8811d04ba1d946f440458122014401d8061006645ec0458051002608a433386111e8e3c5413f8045023a229c73e80a317b9024604880510466199c331864b1c3239ac72d80470301024602886670d7e006c7b5806181160184041408b80a2004c019845b0d7e022c00d8ecb0d7a1afc00980330122022c114917b08b6199c32586110b763ae475d8ea30aea097424c8ed28123116c767408b80a2004c019845b045208cc33386630d721afc35e862d0c9637b46f58df11be6011ca57885710be1c7445690b70362017c1f791970a5e02440b68dee810700e40cb40518cca3f4433286670466004c019845b1c7a3d5c01c861b10be460c8598ebe80671afc3328667002600cc0288233024e3ed471e8f570072186c42b81170e3a31f475f405184523dea019c08b0066014435f80d70026199c35c86bd0c22143c7b194a104ba020a045c0330d7e035c7f840518d7e00cc06b801b1fd100ce11986670cc6192c0198e111c8e391402394af10be22b40288e410a5e053a028c2330cce00cc7088e45295e217c456804700261844022c6bf0d7a192c0224033845208cc33386bf0d7a192c06780330182387c7078e21008e52bc42f88ad011601162de8527029d00ce4538857008a004c11986670d7e1af4317864b036203cc0238c89295e079c90083ef006639641608de70a4e055c0aa909700a202bc2dc85bd0bc600c430389ac81e708cc70c40c180e61c746e4919704ea024611986b923a639a2022c2290466199c33186b90d7e0304022809101e6391c7118e630c3644dc42b871d1b92465c13a91d31ccd03066fd8df91bee37fc03980470c36215c38e8dc9232e09d48e98e008123024429a82330cce384472282d104ba06c40c240918a6a011411482330cce1ae432581b107de229c457871d1016326c70780731b92465c13a91d31c29022e308801280cb01cc3424013845208cc04e86670cca1ae435f8f6502120194045861b10ae1c740b286bf0d72199404e82330452199c7b280910026019433180f70212022c30d88570e3a030442f88ad01ae3bdc0d88362818338cc7bc8fad0e8a37240c38fbc80cb02440098667013a3d9411482330cca198c35f86bd0c9645ec0328fbb1c663de47df8ef31e420974092849900863f0429385750b71019604884050026164c333809d1eca198c35f862d00ca401406081731df5019604e8229012245ec0c580650cce08cc33281091eca065e915861a80cb01940318f1a831702440098667013a08cc7b286631ca637f40b98e08812308cc33286bf0121060630d852f10be22b40a7c1b107dd05260a48fb71c6604147d641498292006c06b8fd8829338fc0678e4a8027004c02b408b829e3eea009c1810cce0274119866502123d9411486b90d7e12e400991a90115004e24a864b0a4e004c0c5819710ca1d140a491d304ea37247ee8fad2116186a0cbd093217e0fbc30d8fba8027192c719801302c9022e114818104663814045418b9ef2035c7be414982923ef20b2ce331c7e38740b281899b92061e13a91d28117199435f81810cce027411981091eca08a435c864b06ee20640aa82c1068e079c3aa885710be1c748c1808b1c7e372470e4181a2f6199c04e82330cca04247b282290d7e1af43168057092a12e4a4b90b70306060432585bd0a4e061c12e9006830f443442f88ad07de38cc7bc8f2109323f020c0c3d7009505fe2b9841682e714d4321416da92e15cc0c1845b04520a642848f6682cb059471f8e1d230239420b2c0d702921d147be414f9fba035c72740f39ebe035c70b409d8d72027403b40b58262399204ec6bf09b6199c332805709722064a5080b501e602a498681510dc60272079c66700ae528426d866510321afc0e480f30e66136c35484b881e705445228b9e804318b40798021216d05367e18e5502a640020a4c0d702623f7a0a3d00b1cd2408407e94971fe504e693892111c0e3b8a09ac135019a03f471e41359c9204c47da40f781ee3f8472980d71f7d04be89782b2824f39947f880d71fa1045608a8fc701963f2a08ac15300364042088c1111c8a39640678e38822304447e381051f61044600d80d71fcd04267b29491008e38ca07bc0f71f6603f471d40f782620422079c62f07ee124a060cffb1fba51ec793409181223f247fe81311cb502460488fc3025638f2048c0750036395203dcfc31caa035c7f140078392024405d80c10206030c00380770dc601ec08381c301521f7c5e14007812202ec060810300f2030c053800701e603ea003c0070cd2041c1db81bb08e202a40fb80c881e7024405d83b508e2032415780c3000e1e240608103071a070c0b78111020e045498886ef12a645348a480e527d9024603c809107220cec15a81c3029606fc05480fb020e3594407409181220324060810301ee)))) (q (q (ReplayFast.packedGroup 6 0x1d67f680c71c91015602b80c300aa046494a80b280ab01d406180810242015405c92370802517431680c901f102e605c80c3017603e490880ce817702e4061949701763ff472d80fd1fd1034e0c9851f238d02e6061801e8103030c05c808121764954067c73d000d02e606180b9017702ec09581051fc502ee72480e31ca902e672d80b9000e020492a90bb01861cf205ccfe901fa030c7fe407580ea001a049c65f04b602ea03ac0b900ae01d4042809280eb030c08c8075292e033a05cc0c30172015a067c0c30022046409e40c9a162482c11c40c58d12004a061c177000d030679180cd1e510286050940d026502ee24e87648173003c25b85cd005101d60a48075029202e471a80cd1c8102e60a480fd02623eba05bcc51262a2ef2030c00f032a418a00ec061003902ce078801c815303a400e40a7850e0072035c06b003902960ba801c813305e400e40978d3a0072049cd59003902162f6801c80ef168400e40518b5e0072026c5a9003901262d3801c808b177c00e40398bde0072019c5f1003900b627d801c8053184c00e40258bc60072007c5e10039001e03b8001803a000402b8503005a03fa001c6090039000600e80570a06178439080070d12000c06d800103221c5a000c01d00ae00042f780f0800700740038003000200e40b780570a061c840e482870bde014c08d802908aa4a54087801d0d121c8402b82870bde1c5c12685ed0dde1b1c68a8f3f01ba4c54042901d0aba3fda003c01d0006000401c80570a06001c14c8287258217b4363820f0f5e03740af4007803a000c07281c902de1b1c00385ef00a6003c9398ad2800f007400081008007007439080070d121bbc0e4803900061f940b780570a061784014907720f21c5c10286d10976035406d810f28ba046c68a83b10fd62594429801f010a0d6c10687b8803f0cb400e4007800e007401c81c90e42000c0b7800e8007007402980030bde0142003c01d0002015c28180f10bda525c80c900b01c63fca000c01d007205bc02b8503003e001c0e492c100a6003c80581510001003e00e86f500032b2459b82a700022b8a003c01d0b4e11ac22f85ad0b6611cc00f80570072140c24a92c100a6001c1128025001e3f4c7f98f7500ce37348958032800f007402b8503000e0096734872d1ca9001e00e80570a064b040298593000e003e39686f30dea3f0c0078fe2800f007414c810f01ca001c9608053038a05bc939811b15962b34122905f0089007e00e872100ae05bc2818689003e23c425c801d00ae036c01c87210a061a240b7801f11e200a43898013009200743bf85a7000e16b42c980250d7e079200fc01d0d12015c2f085b30b5e007c014871728ba1b447474039803a013439080388117072400e403981161f942f780030071013600e808b009a072458282a51681023e262867d00b901461e18050805300742f086890051022e00e80530392070404582a50345022e00e81c103922af457a82a700022b5a03cc62d0801009e308801d804e015c00e808f016e01e40e3809880f3023c05b8103012e009e0e1801d814e0074054808f016e05bc06281070006024c0a5816301f500760138003000e1f9400e40278152000c05d8079004e040a03cc08f016e05ac03c402780ae009c00e82530342022a009c0130d91025e15380d28117023c05b816f018a041c001819b01f500c638088d900fd007606980930172022c0bb807902de041c02b80d90bd212ec24680a707c603ec361801d016617a406c87f9014a0d2c0a180970061007605d8161019200744d380e0803b058405d80b902de041c06481db0186015c05983830602029c10982110039022e1c18079016e0a9415380b901f6022c37a895f12ce205c081824501820cac0f581612639030605490730cfe0e5c0b040af8496513204ece65200e03f47f8409382de072a018c23b0aa200c2047c137014d022e05b93af01cd00c6108803080bb01740b8407d80f607e436440758256038c03a8e3080f7004c83e4073826a01ea030c4fb0bc211bc23986130232173484c404391562364076400ba23a002c021403980a2004c1e1907d00721fc202dc77f0ad9014600984a2808f09846f24045956e2c6c09f851311c22c6a01cc68923a61b22019c039011d004e333809d00663d9400986650cc61ae435f862d008e08d490590071f863e0c7f1804504ba01cc42b886d0e3a06248054047813a00cc33286bf045642c403d4045808e322410b922504ba4012019c11f0026199c33286b90d7e1af4325805b216200cc287849500c2044402285bd0a4e01447168f9d01ae3e52028c07d293e014203ecf5d1c26035c7aa40519f6238e4033805080c300cc33386bf0d72143ca5086b900f900ce3088032808b198c7f78fcf01ae398a019c6bf00b642c433280450065016e00986b90d7e1af431689d480a300e40c6404581ea041400d8fb4806725ac4b480d71fd1004e045803304fe004a019c04504523e32009c6bf0cc6199c1198013006601440229497245201842a980c100b640547998f73030640a44e4825b023a3a6a02dc0510c961afc3318667046600cc02292290362525c2a9808b0c5a42dc03080c10076024c1f788a7115e1c744058eb10d0640a40c18f6919363d2c0f38eff1d260b040cf805a81271af435f82330026) (q (ReplayFast.packedGroup 6 0x16e42a985751cda42c485b8e25234602447354011801e054c0638fc30306403c0088c9520190046063800d009a16e42a990b101223e0a006c01f082d0026002869f007e015400786710d261a6c34b8097001a054c0638fc320163e0c8078009039e403403780530c9e1d1c43280750de225ea006c69f007e1a5c34d86931caa39a47128e6d025a1ca471e80091cd6193c03a40098c5a18e4026853d0ee500160028e5f00aa003c02b80091c92005c85890bb292e060c712805f0aa6007c736830900de21a48b68169097204940258e028013001472f8055009a003c02b80090026395420280b9026a007ca2e923728d6027406f8e19002237a2004ce550d1e1a24346868b1c4a39a472480a9061213142b28064800b01540078005200200248d78efd00ae005c7f1800d201e006c34791711f05006e00b804d11e202e4042801f00561642006c00d1b4a015c00b8fe3009a01ec05c8085003e15c48e3945d246e401c74880df1eca00461318aec801301540078fc300e600ec85881831f06403c03180ee800b015400780110036013403980b50e421a340bf81311aea00740a290b12176525c0c1916b1ef6008c2a9801f0ade3f5c75f830909923f4c00a813b00123bd47ab93ab02ae2184012852125de001200ec073009a02cc05a401b80aa003c07e8017235e3be401b812500c6027404181dd1ec6206c91b822f106a149c29e8f9f02820b3c7fa401180ae04c402c803f00aa01340078011128e3e2c22e92712422029476680532046051c264828b025204e458240119b8a00fc0068085003e15d42b791c7246e408c74c8f712162006c7c5865904c61262007c00f01863ca2007c057003a3c8c26d800f002219940148f2501c603f47968e0d009a46bc88c822b23223b7c00f8f1d017208cc118807b1e3e01f478a82f11e760b2c2a240298022003c00e8f2309b6005e85d9497002e007ca2e4011801e125400e8f2309b63cc406380eb017e38347928f2d2322433c026920901763ce479d8f370c9e19ec3a387290d461d0448c891b153600c4629400f892a0074791802900663cc40078e0d08ae3c9433b801102263a8a008c06d00a1003e014801d1e4600f405380331e62173400784db011203e484e8f1d097619e4044801d1e4600f479680111e6a3b7c326872f017a12fa019c01d1e460fc40438e0d08aa3c94033803d014e00cc01c84db092a023c94a8f35021e1ccc75184c7016602da00ec0450086015c00e8e0d015a3cd2022c04307ca136c098804508363832021c06b00ba010a035cf31009239ca02ec7351e610146263805c8087046426d80511e62383402b803b092a010c88440498e6a02c201ec46d1c1a119479484531e4a11ac798803d092a114c792846b1e6219dc2328f291e6a193439780ed11b6247c0d2403d80d63c54454872f1e690046060803d033e1a7c0088e0d1e52031c02b802907e24eac0aa90a31e6a3abc171872f0e722e1a01ece0d1e52031c024803d213a3c7201ecf29018e114c01e8f22818338340d980cb004e3cb205dc039219e48243f84065a36246840324047802a0fd407e825d008d02e6059818f011b04dc5be402d81b60232015d46b005500a6016800f0051023600781af011902d63468012816704dc5b540afa00e3fc40668fd081533fdc80780fd1cd901e67f18fed025a3ed203ac6750d4644940374071826204b472f40599c7a031c7e640519e5204b4798404d804e4d8c003404581823c92014c085009200a201fc04500ea00fc07e8e5e808b40047f1810b1ca900fe0758074806b3ed40758fcc805f015c06184b88043030c0574019818601ca00ac0150032027200dc019002a006c7228e4f01d6397200dc01b018e03f47f5401b9ffe042c7ee4019804e00547328ff1020a405a00ac0151cca008400d8018804302d48034019804e405a00ac057002a008400c8fd1007e42c47c48dd100aa1f740c18f2f20520c24037886510d242fc8b6802f0aa602142b7807713ee471c91b8f031d2e3db427b80350c9618b40f390b70582055a017c055030640a48588f890fba3cbc037886b230600bc29f81dd1e0500fe7e88057002a00846e894972176005ca2e80a90952007a010cdbb1ace19943bc4019802a38e472e86650d1a006464c83fe8033003c3328c6b1ba2525c85d8085002e100403b80a9095200a200ac0151c72015400c807707f6006403b92371c26194c2bb8e0b0aea40a42b7804d010a154c6358dd1238e379c858803f1c4201bc43290bf03ce0b040488e632346067200cc9471c42009c0178e4f00a211746f887dd0306484470590291cc20c2414584c9185a04e460640158166031c06580711ff600544a38f851c0e49c41fe845d1e5640a42588ec900de04bc74940158196031c0388ffb1b5637440428015008a146c2ee84a90042006200ac3fb21623e1400a8e93010a154c6d58dd1001e12a42ee91c50afa40a4795830900de21a4435916d230627dc1598eff1d92016403c916a80e3031c01380b90aa601dc2ba8577246e40a47938f65292242c403186531f020c24037886510d242fc8b681e713ee05a41608efb024601c205cc027128e3e04017805108ba1f740c192111d8a3c9c814900305160c245828139165d00be85c84170c5a00ba059c0c70d3e04540138fba8103009c0438743000d) (ReplayFast.packedGroup 4 0x51ac04390e32942048439f92550012013457640098186011c0be40018002027c02a400182260034004846d08e6030c08c800120023f0c7638e910362028c0208651018605ec45588292426401a000c00f021a3f3474c800108b1003e7668e7100923afa006c00908c211b423980c31fc63ed47f6804900390026061800523b6007c00483e5019a01e41188f63022604640074009803e00148ed8009001a00d2004c00523b6004c0088008802700148ed801f002e044c0268fb51d7e01b4263802100fe235438e910f002602e42a9857908261a047eb4013802608cc03d868f00363f5c04a8f7a80431c8439680c51fa5005e24a8d99002d007e061801f1f86008400684951b31007e061800523b6007c08c8e9107ca12840574021818600440068113046208ac08c80ab1d8e3e0c0b38e90803f030c7f180d1200208c47b2865f03c6030c12d876502263b1a00ec1191d15006e7cf80cd1f2d003e0618fb51fc63b0c0498e8a800b003c0028017823200ba007c005009e030c0078005002e002600480b9000d005e02a84570023030c00f808080130024006400f803e095c003400d800e056c010400981863664043822b092a007c0898f7f04620464483825e800b01540138055001e001434f803f0012004472a812d1c7a1a7c01f804d001a))) (q (ReplayFast.packedGroup 3 0x1ab40348077017214e400191af001e00340058cd9238d003e02b8009000e199402a86ad0a7214f48d783f900ee02e42c980c3001e0044016812121b202cc07284811c5e023437784d911a2204400980230142501c0ae805a80274794002400b8cca001c02a80090d5a01a429c800300ae01841fc8077017214f429391af001a471c069836f06c2362c04d8c610016343411782ef258500360068001000e00240458add00ae015405980c321b2120403b80b9024205bc072873f15761bbc47191ac801b002402a800700ee02e40be8231001a0052008c0db1f35003e6cc8231294100361308e8a8013001c02a80c3246e) (q (ReplayFast.packedGroup 1 0x30c0a6807100b1001602a80090aee0012004c0010032000e00480030186000401f400980aa20ac002400380aa002403b949700ae199400380550012) (ReplayFast.packedGroup 0 0x8099000d000600080050006525c00440038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35264 : (runProg 6 (evenMask 217) (s35264,get4 s35264 0) p35264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h46 h47 h60 h62 h64 h72 h76 h80 h84 h88 h103 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R (R Z7807 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z936,Z4216,Z936,Z936⟩,⟨Z1762,Z5541,Z1762,Z1762⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6760,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1155 24),(R Z4578 u60 60),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u49 Z2589 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3762,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1368,(R (R Z4974 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2070,Z6284,Z2070,Z2070⟩,⟨Z2804,(R (R Z7277 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4067 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2233,Z6580,Z2233,Z2233⟩,⟨Z3011,(R Z7607 u118 118),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z7839 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),(R Z4338 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,(R Z5614 u60 60),Z1818,Z1818⟩,⟨(R u49 Z2497 49),(R Z6813 u118 118),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z194,Z3618,Z194,Z194⟩,⟨(R u24 Z1203 24),(R (R Z4907 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,(R (R Z6100 u64 64) u128 128),Z1943,Z1943⟩,⟨(R Z2649 u60 60),Z7054,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3800,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1406,(R (R Z4992 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z6416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z7354,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4084 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),Z5141,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2269,Z6620,Z2269,Z2269⟩,⟨Z3038,(R Z7707 u118 118),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4388,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5783 u60 60),Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z6849,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3665,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R (R Z4925 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1980,Z6154,Z1980,Z1980⟩,⟨Z2671,Z7139,Z2671,Z2671⟩⟩,⟨⟨(R Z483 u12 12),Z3854,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u84 Z1444 84),(R (R (R Z5009 u12 12) u60 60) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2178,Z6500,Z2178,Z2178⟩,⟨(R (R Z2891 u88 88) u128 128),Z7494,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4102 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1593 93),Z5418,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2313 109),Z6664,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3088,Z7746,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),Z4516,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1853,Z5994,Z1853,Z1853⟩,⟨Z2548,(R Z6874 u118 118),Z2548,Z2548⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨Z1348,(R (R Z4957 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2033,(R Z6214 u118 118),Z2033,Z2033⟩,⟨(R u62 Z2748 62),Z7202,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,⟨(R u93 Z1487 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2203,Z6546,Z2203,Z2203⟩,⟨(R u62 Z2965 62),Z7537,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z904 u20 20),Z4130,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7773,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z7813,(R u1 Z8 1)⟩,⟨(R Z959 u20 20),Z4238,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1782,Z5558,Z1782,Z1782⟩,⟨(R u80 Z2468 80),Z6771,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z141,Z3577,Z141,Z141⟩,⟨Z1164,Z4594,Z1164,Z1164⟩,⟨(R u45 Z1886 45),Z6070,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2602 113),(R Z7004 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3767,Z343,Z343⟩,⟨Z1380,(R (R Z4979 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u72 Z2074 72),Z6350,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2815,Z7307,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4071 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5053 u12 12) u76 76),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2237,Z6588,Z2237,Z2237⟩,⟨Z3018,(R Z7618 u118 118),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),Z4346,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,(R Z5669 u60 60),Z1822,Z1822⟩,⟨(R u49 Z2504 49),Z6830,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z4911 u12 12) u76 76),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z1951,Z6120,Z1951,Z1951⟩,⟨(R (R Z2653 u20 20) u60 60),Z7085,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z420 1),Z3816,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1410,(R (R Z4996 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2140,Z6426,Z2140,Z2140⟩,⟨Z2846,(R (R Z7376 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4088 u12 12) u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1565 29),(R Z5166 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2274,Z6632,Z2274,Z2274⟩,⟨Z3044,(R (R Z7729 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z61,Z3458,Z61,Z61⟩,⟨(R u93 Z1077 93),(R Z4410 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R Z5822 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2521 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3675,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1317,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1317,Z1317⟩,⟨Z1987,(R (R Z6168 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2675,(R Z7153 u118 118),Z2675,Z2675⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨Z1452,(R (R Z5014 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2184,(R Z6516 u118 118),Z2184,Z2184⟩,⟨(R u49 Z2902 49),Z7513,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4106 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u109 Z2317 109),(R Z6674 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3098,(R (R Z7753 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),Z4527,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1857,(R Z6010 u118 118),Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z315,Z3724,Z315,Z315⟩,⟨Z1353,(R (R Z4961 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2041,(R (R Z6232 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u62 Z2752 62),Z7216,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4050 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2211 u47 47),Z6554,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2982,(R Z7547 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z908,Z4152,Z908,Z908⟩,⟨Z1733,Z5495,Z1733,Z1733⟩,⟨(R u109 Z2364 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7781 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3333,(R Z7818 u118 118),(R u1 Z14 1)⟩,⟨(R u84 Z968 84),Z4316,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1789,(R Z5574 u60 60),Z1789,Z1789⟩,⟨(R u80 Z2479 80),Z6797,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3589,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1192,(R Z4625 u103 103),Z1192,Z1192⟩,⟨(R u109 Z1917 109),Z6078,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3774,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1386,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1386,Z1386⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨Z2822,Z7317,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4075 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5068,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2241,(R (R Z6598 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3029,Z7688,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),(R Z4358 u60 60),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,(R Z5702 u60 60),Z1826,Z1826⟩,⟨(R u113 Z2508 113),Z6839,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1266 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1963,Z6134,Z1963,Z1963⟩,⟨(R u84 Z2663 84),(R Z7090 u118 118),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R (R Z5001 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨(R u24 Z2853 24),(R (R Z7387 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4094 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1569 29),(R Z5219 u60 60),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2282,Z6648,Z2282,Z2282⟩,⟨Z3049,(R Z7736 u118 118),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,Z4444,Z1091,Z1091⟩,⟨Z1845,(R Z5834 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2525 49),Z6859,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3683,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1327,(R (R Z4933 u12 12) u76 76),Z1327,Z1327⟩,⟨(R Z1998 u47 47),Z6184,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2719 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3875,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),(R (R (R Z5018 u12 12) u60 60) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2188,(R (R Z6530 u64 64) u128 128),Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z7522,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4110 u12 12) u60 60) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5444,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2321 109),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3102,(R (R (R Z7762 u64 64) u118 118) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3519,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1146 u118 118),Z4538,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1861,(R (R Z6026 u64 64) u128 128),Z1861,Z1861⟩,⟨Z2575,(R (R Z6900 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z319,Z3733,Z319,Z319⟩,⟨Z1357,(R (R Z4966 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2052 u8 8),Z6254,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2789,(R (R Z7247 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z554,(R (R Z4054 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1495 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2218,Z6562,Z2218,Z2218⟩,⟨Z2992,(R (R Z7556 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z923 84),Z4176,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨(R u109 Z2412 109),(R Z6743 u118 118),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z7790 u64 64) u118 118) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R (R Z7829 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u84 Z972 84),Z4330,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1813 u103 103),Z5592,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2493 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3613,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1197 u88 88),(R Z4684 u60 60),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1931,Z6090,Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3794,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1400,(R (R Z4987 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2107,(R (R Z6400 u64 64) u128 128),Z2107,Z2107⟩,⟨(R Z2836 u103 103),Z7323,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4079 u12 12) u76 76),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),Z5093,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2247,(R Z6610 u118 118),Z2247,Z2247⟩,⟨Z3033,Z7697,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4380,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1830,Z5757,Z1830,Z1830⟩,⟨(R u113 Z2512 113),(R Z6843 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3651,Z256,Z256⟩,⟨(R u93 Z1287 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1973 u118 118),Z6144,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u84 Z2667 84),(R (R Z7094 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z466,Z3847,Z466,Z466⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5005 u12 12) u76 76),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2164,(R (R Z6446 u64 64) u128 128),Z2164,Z2164⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z7396 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4098 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1583 93),Z5262,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2292 u76 76),(R Z6654 u118 118),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3081,Z7742,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z4474,Z1105,Z1105⟩,⟨Z1849,Z5962,Z1849,Z1849⟩,⟨(R u49 Z2529 49),(R Z6864 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3691,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,(R (R Z4953 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2003 u47 47),Z6198,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u62 Z2742 62),Z7177,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5023 u12 12) u76 76),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2193,Z6538,Z2193,Z2193⟩,⟨(R u62 Z2952 62),Z7532,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4118 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5464,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2325 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7769,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1151 24),Z4556,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,Z6038,Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6952,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z324 u8 8),Z3756,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1362,(R (R Z4970 u12 12) u76 76),Z1362,Z1362⟩,⟨(R Z2056 u8 8),Z6268,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2797,(R (R Z7264 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z558,(R (R Z4063 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1499 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2225,Z6570,Z2225,Z2225⟩,⟨Z2996,Z7589,Z2996,Z2996⟩⟩,⟨⟨Z927,Z4199,Z927,Z927⟩,⟨Z1756,Z5528,Z1756,Z1756⟩,⟨(R Z2433 u103 103),Z6751,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3263,Z7797,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R Z7808 u118 118),(R u1 Z4 1)⟩,⟨Z953,Z4219,Z953,Z953⟩,⟨Z1763,(R Z5543 u103 103),Z1763,Z1763⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6763 u64 64) u128 128),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1158 24),(R Z4580 u60 60),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1873 45),Z6064,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2590 49),Z6994,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3763,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1369,(R (R Z4975 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u72 Z2071 72),Z6288,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2805,(R Z7278 u118 118),Z2805,Z2805⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4068 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5048 u12 12) u60 60) u76 76),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2234,(R Z6582 u118 118),Z2234,Z2234⟩,⟨Z3012,(R (R Z7611 u64 64) u128 128),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3359,(R (R Z7842 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),(R Z4340 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R u49 Z2499 49),Z6815,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1205 24),(R (R Z4908 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1945 u46 46),Z6108,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7067 u64 64) u128 128),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨Z1407,(R (R Z4993 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z6418,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z7361 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z715,(R (R Z4085 u12 12) u76 76),Z715,Z715⟩,⟨(R u29 Z1556 29),Z5142,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2270,Z6624,Z2270,Z2270⟩,⟨Z3041,(R (R Z7711 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,Z4402,Z1065,Z1065⟩,⟨Z1835,(R Z5787 u60 60),Z1835,Z1835⟩,⟨(R u113 Z2517 113),Z6850,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3668,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1310,(R (R Z4926 u12 12) u76 76),Z1310,Z1310⟩,⟨Z1981,Z6156,Z1981,Z1981⟩,⟨(R u84 Z2672 84),(R (R Z7144 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z491,Z3855,Z491,Z491⟩,⟨Z1446,(R (R Z5011 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2180,Z6504,Z2180,Z2180⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),Z7495,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4103 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1594 93),Z5422,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2314 109),Z6668,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3092,(R (R Z7747 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z4518,Z1114,Z1114⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨(R u113 Z2550 113),(R Z6875 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z298,Z3715,Z298,Z298⟩,⟨Z1349,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1349,Z1349⟩,⟨Z2035,Z6222,Z2035,Z2035⟩,⟨(R u62 Z2749 62),Z7206,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z530,Z3884,Z530,Z530⟩,⟨(R u93 Z1488 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2205,Z6548,Z2205,Z2205⟩,⟨(R Z2970 u60 60),(R (R Z7538 u64 64) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4132,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7775 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R (R Z7814 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z960 u20 20),(R Z4244 u60 60),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1783,(R Z5561 u103 103),Z1783,Z1783⟩,⟨(R u80 Z2470 80),(R Z6774 u118 118),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3581,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1167,Z4608,Z1167,Z1167⟩,⟨Z1894,Z6072,Z1894,Z1894⟩,⟨(R u113 Z2603 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3769,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1381,(R (R Z4980 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u72 Z2075 72),Z6362,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2817,Z7311,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4072 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R (R (R Z5055 u12 12) u60 60) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2238,Z6590,Z2238,Z2238⟩,⟨(R Z3023 u60 60),(R (R Z7622 u64 64) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R (R Z7851 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u84 Z1025 84),Z4350,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z5671,Z1823,Z1823⟩,⟨(R u49 Z2505 49),Z6833,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z4912 u12 12) u76 76),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z1954,Z6128,Z1954,Z1954⟩,⟨(R (R Z2654 u20 20) u60 60),Z7086,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z4997 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2145,Z6428,Z2145,Z2145⟩,⟨(R u24 Z2847 24),(R Z7378 u118 118),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R (R Z4090 u12 12) u76 76) u103 103),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1566 29),(R (R Z5169 u60 60) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2276,(R Z6636 u118 118),Z2276,Z2276⟩,⟨Z3046,(R (R Z7731 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4422,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,(R (R Z5825 u60 60) u103 103),Z1839,Z1839⟩,⟨Z2522,Z6856,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z277 72),Z3677,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1321,(R (R Z4930 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1989,Z6170,Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨(R u84 Z1454 84),(R (R Z5015 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2185,Z6520,Z2185,Z2185⟩,⟨(R u49 Z2907 49),Z7515,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4107 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u24 Z1617 24),Z5434,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2318 109),(R Z6676 u118 118),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u128 128),(R Z7754 u118 118),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1143 u88 88) u118 118),Z4528,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1858,(R Z6012 u118 118),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z316,Z3726,Z316,Z316⟩,⟨Z1354,(R (R Z4962 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2042,Z6238,Z2042,Z2042⟩,⟨(R u62 Z2754 62),Z7224,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4051 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2212 u47 47),Z6556,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2986,(R (R Z7551 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z920 84),Z4156,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R Z2381 u126 126),Z6734,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7782 u118 118),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R (R Z7822 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u84 Z969 84),Z4318,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1791,(R Z5578 u60 60),Z1791,Z1791⟩,⟨(R Z2482 u128 128),(R Z6801 u118 118),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3591,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1193,Z4658,Z1193,Z1193⟩,⟨(R Z1920 u103 103),(R Z6082 u118 118),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7017 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3780,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1394,(R (R Z4984 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u45 Z2084 45),(R Z6382 u118 118),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,Z7318,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4076 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5070 u60 60),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2242,(R (R Z6600 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3030,Z7691,Z3030,Z3030⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨(R u84 Z1035 84),Z4366,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1827,(R Z5740 u60 60),Z1827,Z1827⟩,⟨(R u113 Z2509 113),Z6840,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3644,Z244,Z244⟩,⟨Z1278,(R (R Z4916 u12 12) u76 76),Z1278,Z1278⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨(R u84 Z2664 84),Z7091,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5002 u12 12) u76 76),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2152,Z6436,Z2152,Z2152⟩,⟨(R u24 Z2856 24),(R Z7389 u118 118),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4095 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),Z5225,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2285,(R (R Z6649 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3050,Z7738,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R Z4458 u60 60),Z1095,Z1095⟩,⟨Z1846,(R Z5870 u60 60),Z1846,Z1846⟩,⟨(R u49 Z2526 49),Z6860,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3684,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1330,(R (R (R Z4934 u12 12) u60 60) u76 76),Z1330,Z1330⟩,⟨(R Z1999 u47 47),Z6192,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2720 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3876,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2189,(R (R Z6532 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7525,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4111 u12 12) u60 60) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,Z5448,Z1659,Z1659⟩,⟨(R u109 Z2322 109),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3103 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4540,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1864,(R (R Z6028 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,Z3735,Z320,Z320⟩,⟨Z1358,(R (R Z4967 u12 12) u76 76),Z1358,Z1358⟩,⟨(R Z2053 u8 8),Z6256,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2792,Z7249,Z2792,Z2792⟩⟩,⟨⟨Z555,(R (R Z4055 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1496 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2220,Z6564,Z2220,Z2220⟩,⟨(R Z2993 u126 126),(R Z7558 u118 118),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4178 u60 60),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u109 Z2420 109),Z6745,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3259 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R (R Z7831 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z979,Z4332,Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z5595 u60 60),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2494 49),Z6809,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3614,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R Z1198 u88 88),(R Z4709 u60 60),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z6094,Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R Z7028 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3795,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1401,(R (R (R Z4988 u12 12) u60 60) u76 76),Z1401,Z1401⟩,⟨(R u109 Z2110 109),Z6408,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2837 u103 103),Z7324,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4080 u12 12) u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),(R Z5099 u60 60),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2253,(R Z6612 u118 118),Z2253,Z2253⟩,⟨Z3034,Z7699,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4381,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1831,Z5768,Z1831,Z1831⟩,⟨(R u113 Z2513 113),Z6845,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z264,Z3652,Z264,Z264⟩,⟨(R u93 Z1292 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1974 u118 118),Z6146,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2668,(R (R Z7106 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z476,Z3849,Z476,Z476⟩,⟨Z1440,(R (R Z5006 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2171,(R (R Z6448 u64 64) u128 128),Z2171,Z2171⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R Z7397 u64 64) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4099 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1590 93),Z5284,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2293 u76 76),(R Z6656 u118 118),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3082,(R Z7743 u118 118),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1107 24),Z4476,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1850,Z5974,Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3694,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1345,(R (R Z4954 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2030,Z6200,Z2030,Z2030⟩,⟨(R u62 Z2743 62),Z7185,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z511 u76 76),Z3880,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2197,Z6540,Z2197,Z2197⟩,⟨(R u62 Z2953 62),Z7533,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4119 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5469,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2326 109),Z6704,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7770,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1152 24),(R Z4560 u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1868,Z6046,Z1868,Z1868⟩,⟨(R u49 Z2586 49),Z6953,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3758,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1363,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1363,Z1363⟩,⟨Z2067,Z6272,Z2067,Z2067⟩,⟨Z2801,(R Z7267 u118 118),Z2801,Z2801⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4064 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,(R (R Z5043 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2229,Z6572,Z2229,Z2229⟩,⟨(R Z2997 u126 126),(R (R Z7596 u64 64) u128 128),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z928,Z4206,Z928,Z928⟩,⟨Z1759,(R Z5529 u60 60),Z1759,Z1759⟩,⟨Z2435,Z6755,Z2435,Z2435⟩,⟨Z3317,(R Z7798 u118 118),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7809 u118 118),(R u1 Z5 1)⟩,⟨(R Z957 u20 20),(R Z4222 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6766,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,Z4588,Z1160,Z1160⟩,⟨(R u45 Z1880 45),Z6066,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2591 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3764,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1370,(R (R (R Z4976 u12 12) u60 60) u76 76),Z1370,Z1370⟩,⟨(R u72 Z2072 72),(R (R Z6290 u64 64) u128 128),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2807,(R (R (R Z7286 u64 64) u118 118) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z564,(R (R Z4069 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1505 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2235,(R Z6584 u118 118),Z2235,Z2235⟩,⟨Z3016,(R Z7613 u118 118),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),Z4342,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1820,(R Z5664 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2500 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1210 24),(R (R Z4909 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1946 u46 46),Z6114,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2651 u20 20),Z7082,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z6420,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R (R Z7369 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z722,(R (R Z4086 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1557 29),Z5144,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2271,(R (R Z6626 u64 64) u128 128),Z2271,Z2271⟩,⟨Z3042,(R (R Z7717 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4406,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R Z5791 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2518 113),(R Z6851 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3670,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1311,(R (R Z4927 u12 12) u76 76),Z1311,Z1311⟩,⟨Z1983,Z6164,Z1983,Z1983⟩,⟨(R u84 Z2673 84),(R Z7147 u118 118),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z492,Z3857,Z492,Z492⟩,⟨(R u84 Z1448 84),(R (R Z5012 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2182,Z6508,Z2182,Z2182⟩,⟨Z2893,Z7499,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4104 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1595 93),Z5426,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2315 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,Z7748,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,Z4520,Z1127,Z1127⟩,⟨Z1855,Z5998,Z1855,Z1855⟩,⟨(R u113 Z2551 113),(R (R (R Z6877 u64 64) u118 118) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨Z1350,(R (R Z4959 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2036,Z6224,Z2036,Z2036⟩,⟨Z2750,Z7209,Z2750,Z2750⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2209,(R Z6550 u118 118),Z2209,Z2209⟩,⟨Z2975,(R (R Z7545 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z906 u20 20),Z4136,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R Z5484 u103 103),Z1712,Z1712⟩,⟨(R u109 Z2360 109),Z6717,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z7776,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3329,(R (R Z7816 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z962,Z4250,Z962,Z962⟩,⟨Z1786,(R (R Z5563 u60 60) u103 103),Z1786,Z1786⟩,⟨(R u80 Z2474 80),(R (R Z6778 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3582,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1187,Z4618,Z1187,Z1187⟩,⟨(R u109 Z1905 109),Z6074,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z7009,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3771,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1382,(R (R Z4981 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u72 Z2076 72),Z6366,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2818,Z7313,Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4073 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5059,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2239,Z6592,Z2239,Z2239⟩,⟨Z3026,(R (R (R Z7626 u64 64) u118 118) u128 128),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1029 84),Z4354,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,(R (R Z5684 u60 60) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2506 113),(R Z6834 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1254,Z1254⟩,⟨Z1957,Z6130,Z1957,Z1957⟩,⟨(R u84 Z2661 84),Z7088,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z4998 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2146,(R Z6430 u118 118),Z2146,Z2146⟩,⟨(R u24 Z2850 24),(R (R Z7382 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z750 u47 47),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1567 29),(R Z5171 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2279,Z6640,Z2279,Z2279⟩,⟨Z3047,Z7733,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4428,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R Z5827 u103 103),Z1840,Z1840⟩,⟨(R u49 Z2523 49),Z6857,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3680,Z282,Z282⟩,⟨Z1322,(R (R Z4931 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1993,Z6172,Z1993,Z1993⟩,⟨(R u49 Z2687 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨(R u84 Z1457 84),(R (R Z5016 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2186,Z6524,Z2186,Z2186⟩,⟨(R u49 Z2908 49),Z7516,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4108 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5439,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),(R Z6678 u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z4532,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1859,Z6014,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z317,Z3729,Z317,Z317⟩,⟨Z1355,(R (R (R Z4963 u12 12) u60 60) u76 76),Z1355,Z1355⟩,⟨Z2044,Z6244,Z2044,Z2044⟩,⟨Z2757,Z7225,Z2757,Z2757⟩⟩,⟨⟨Z550,(R (R Z4052 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2214 u47 47),Z6558,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2987,(R Z7552 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u84 Z921 84),(R Z4159 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1736,(R Z5500 u60 60),Z1736,Z1736⟩,⟨(R u109 Z2409 109),Z6735,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7786 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z7824 u118 118),(R u1 Z18 1)⟩,⟨(R u84 Z970 84),Z4319,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1800,Z5580,Z1800,Z1800⟩,⟨(R u49 Z2490 49),Z6802,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3595,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1195 u88 88),Z4660,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,Z6086,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3787,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1395,(R (R Z4985 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u45 Z2095 45),Z6386,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2831,(R (R Z7319 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4077 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5072,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2243,Z6606,Z2243,Z2243⟩,⟨Z3031,(R Z7692 u118 118),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4374,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1828,(R Z5744 u60 60),Z1828,Z1828⟩,⟨(R u113 Z2510 113),Z6841,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨(R u93 Z1281 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1971 u118 118),Z6138,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2665,Z7092,Z2665,Z2665⟩⟩,⟨⟨Z459,Z3843,Z459,Z459⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5003 u12 12) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2156,Z6440,Z2156,Z2156⟩,⟨(R u24 Z2859 24),(R (R (R Z7391 u64 64) u118 118) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z768,(R (R Z4096 u12 12) u76 76),Z768,Z768⟩,⟨(R u93 Z1581 93),Z5231,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2290 u76 76),(R (R Z6650 u64 64) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3051,(R (R Z7740 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1098 24),(R Z4460 u60 60),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1847,Z5938,Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3689,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1335,(R (R Z4936 u12 12) u76 76),Z1335,Z1335⟩,⟨(R Z2001 u47 47),Z6194,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2731 u118 118),Z7174,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z508 u76 76),Z3877,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1475 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2191,Z6534,Z2191,Z2191⟩,⟨Z2942,(R Z7526 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4112 u12 12) u60 60) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3104 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨Z1865,Z6030,Z1865,Z1865⟩,⟨(R u49 Z2577 49),Z6948,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3739,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1359,(R (R Z4968 u12 12) u76 76),Z1359,Z1359⟩,⟨(R Z2054 u8 8),Z6260,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2795,(R (R Z7256 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z556,(R (R Z4056 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1497 93),(R (R (R Z5039 u12 12) u60 60) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2223,(R (R Z6566 u64 64) u128 128),Z2223,Z2223⟩,⟨(R Z2994 u126 126),(R (R Z7563 u64 64) u128 128),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u84 Z925 84),Z4194,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨(R u109 Z2421 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3260 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R (R Z7832 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z980,Z4334,Z980,Z980⟩,⟨Z1815,Z5611,Z1815,Z1815⟩,⟨(R u49 Z2495 49),Z6810,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3615,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),(R (R Z4904 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z6096,Z1937,Z1937⟩,⟨Z2626,(R (R Z7035 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3797,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1403,(R (R Z4990 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u109 Z2115 109),Z6410,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2838 u103 103),(R (R Z7331 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4082 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨(R (R Z2265 u12 12) u60 60),Z6614,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3035,(R Z7700 u118 118),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4382,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1832,(R Z5776 u60 60),Z1832,Z1832⟩,⟨(R u113 Z2514 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z265,Z3656,Z265,Z265⟩,⟨(R u93 Z1293 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1975 u118 118),Z6148,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u84 Z2669 84),(R (R Z7127 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z477,Z3850,Z477,Z477⟩,⟨(R u84 Z1441 84),(R (R Z5007 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2176,Z6494,Z2176,Z2176⟩,⟨(R (R Z2889 u88 88) u118 118),Z7490,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4100 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1591 93),(R Z5288 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2294 u76 76),Z6658,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3086,Z7744,Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,⟨(R u24 Z1108 24),(R Z4504 u60 60),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1851,Z5976,Z1851,Z1851⟩,⟨(R u49 Z2531 49),(R Z6869 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z3704,Z291,Z291⟩,⟨Z1346,(R (R Z4955 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2031,Z6204,Z2031,Z2031⟩,⟨(R u62 Z2745 62),Z7186,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨Z2956,(R Z7534 u118 118),Z2956,Z2956⟩⟩,⟨⟨Z883,(R (R Z4120 u12 12) u76 76),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2328 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7771 u118 118),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1153 24),Z4564,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1869,Z6050,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3759,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1364,(R (R Z4972 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2068,(R Z6276 u118 118),Z2068,Z2068⟩,⟨Z2802,(R (R Z7271 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4065 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),(R (R (R Z5044 u12 12) u60 60) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2230,Z6576,Z2230,Z2230⟩,⟨(R Z2998 u126 126),Z7597,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z929,Z4212,Z929,Z929⟩,⟨Z1760,Z5531,Z1760,Z1760⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6756,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3318,(R (R Z7802 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R (R (R Z7811 u64 64) u118 118) u128 128),(R u1 Z7 1)⟩,⟨(R Z958 u20 20),Z4234,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1770,Z5550,Z1770,Z1770⟩,⟨Z2466,Z6770,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,(R Z4591 u103 103),Z1161,Z1161⟩,⟨(R u45 Z1885 45),Z6068,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2600,Z7003,Z2600,Z2600⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨Z1376,(R (R Z4978 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2073,(R (R Z6292 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2810,(R (R Z7291 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨Z618,(R (R Z4070 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1506 29),(R (R (R Z5051 u12 12) u60 60) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2236,Z6586,Z2236,Z2236⟩,⟨Z3017,(R (R Z7617 u64 64) u128 128),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,(R (R (R Z7847 u64 64) u118 118) u128 128),(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),Z4344,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1821,Z5666,Z1821,Z1821⟩,⟨(R u49 Z2502 49),Z6829,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1216 24),(R (R Z4910 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1948 u46 46),Z6118,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7084,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,(R (R Z4995 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2136,Z6424,Z2136,Z2136⟩,⟨(R u24 Z2844 24),(R Z7372 u118 118),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z724,(R (R Z4087 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1564 29),(R Z5165 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2273,(R (R Z6628 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3043,(R (R (R Z7726 u64 64) u118 118) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4408,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R Z5819 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z6853,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3671,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1316,(R (R Z4928 u12 12) u76 76),Z1316,Z1316⟩,⟨Z1984,(R (R Z6166 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u84 Z2674 84),(R (R Z7151 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨(R u84 Z1450 84),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2183,Z6512,Z2183,Z2183⟩,⟨(R u49 Z2895 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4105 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1604,Z5427,Z1604,Z1604⟩,⟨(R u109 Z2316 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3094,(R Z7749 u118 118),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,(R Z4524 u103 103),Z1138,Z1138⟩,⟨Z1856,Z6004,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6878,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3719,Z314,Z314⟩,⟨Z1351,(R (R Z4960 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2038,Z6228,Z2038,Z2038⟩,⟨(R u62 Z2751 62),(R Z7210 u118 118),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z535 u12 12),Z3886,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2210 u47 47),(R Z6552 u118 118),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2976,Z7546,Z2976,Z2976⟩⟩,⟨⟨(R Z907 u20 20),Z4148,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1731,(R Z5491 u60 60),Z1731,Z1731⟩,⟨(R u109 Z2362 109),(R Z6726 u118 118),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7777 u118 118),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,(R (R Z7817 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u84 Z967 84),Z4314,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1788,Z5568,Z1788,Z1788⟩,⟨(R u80 Z2476 80),Z6793,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3585,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1191,(R Z4624 u103 103),Z1191,Z1191⟩,⟨(R u109 Z1906 109),Z6076,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R Z7011 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3773,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1383,(R (R Z4982 u12 12) u76 76),Z1383,Z1383⟩,⟨(R Z2077 u103 103),Z6368,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2820,Z7314,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4074 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5065 u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2240,Z6596,Z2240,Z2240⟩,⟨Z3028,(R (R Z7629 u64 64) u128 128),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),Z4356,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,(R Z5695 u60 60),Z1825,Z1825⟩,⟨(R u113 Z2507 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z6132,Z1961,Z1961⟩,⟨Z2662,Z7089,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z446 65),Z3824,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R (R Z4999 u12 12) u60 60) u76 76),Z1413,Z1413⟩,⟨Z2150,(R Z6432 u118 118),Z2150,Z2150⟩,⟨Z2852,(R Z7383 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2280,Z6644,Z2280,Z2280⟩,⟨Z3048,Z7734,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),Z4430,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1841,(R Z5831 u103 103),Z1841,Z1841⟩,⟨(R u49 Z2524 49),(R Z6858 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3682,Z283,Z283⟩,⟨Z1323,(R (R Z4932 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1996,Z6182,Z1996,Z1996⟩,⟨(R u49 Z2693 49),(R (R (R Z7166 u64 64) u118 118) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨(R Z1462 u76 76),(R (R Z5017 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2187,Z6528,Z2187,Z2187⟩,⟨(R u113 Z2921 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4109 u12 12) u60 60) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),Z5442,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2320 109),(R Z6680 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3101 u128 128),(R Z7760 u118 118),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3517,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z4534,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1860,(R (R Z6025 u64 64) u128 128),Z1860,Z1860⟩,⟨(R Z2574 u118 118),Z6887,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z318,Z3732,Z318,Z318⟩,⟨Z1356,(R (R Z4965 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2047,Z6252,Z2047,Z2047⟩,⟨Z2787,Z7246,Z2787,Z2787⟩⟩,⟨⟨Z551,(R (R Z4053 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1494 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2217,Z6560,Z2217,Z2217⟩,⟨Z2988,Z7554,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z922 84),(R Z4160 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1737,(R Z5503 u60 60),Z1737,Z1737⟩,⟨(R u109 Z2411 109),Z6741,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3254,(R Z7788 u118 118),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R (R (R Z7826 u64 64) u118 118) u128 128),(R u65 Z19 65)⟩,⟨(R u84 Z971 84),Z4326,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1812 u103 103),(R Z5581 u60 60),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2492 49),Z6803,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3596,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R Z1196 u88 88),(R Z4662 u60 60),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1927,Z6088,Z1927,Z1927⟩,⟨(R u113 Z2615 113),(R Z7022 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3793,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1396,(R (R Z4986 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u45 Z2096 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2834 u103 103),Z7321,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z671,(R (R Z4078 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1531 93),Z5091,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2244,Z6608,Z2244,Z2244⟩,⟨Z3032,(R (R Z7696 u64 64) u128 128),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4378,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1829,(R Z5747 u60 60),Z1829,Z1829⟩,⟨(R u113 Z2511 113),Z6842,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z3649,Z255,Z255⟩,⟨(R u93 Z1286 93),(R (R (R Z4918 u12 12) u60 60) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨Z2666,Z7093,Z2666,Z2666⟩⟩,⟨⟨Z465,Z3845,Z465,Z465⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z5004 u12 12) u76 76) u103 103),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2159 u46 46),Z6444,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2872,(R (R Z7394 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z776,(R (R Z4097 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1582 93),Z5257,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2291 u76 76),(R (R Z6652 u64 64) u128 128),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3080,Z7741,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1099 24),Z4472,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3690,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1336,(R (R Z4952 u12 12) u76 76),Z1336,Z1336⟩,⟨(R Z2002 u47 47),Z6196,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u62 Z2736 62),Z7175,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z509 u76 76),Z3878,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2192,Z6536,Z2192,Z2192⟩,⟨Z2946,(R (R Z7530 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4117 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2324 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7768 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1149 24),Z4555,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1866,Z6034,Z1866,Z1866⟩,⟨(R u49 Z2578 49),Z6950,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3741,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1360,(R (R Z4969 u12 12) u76 76),Z1360,Z1360⟩,⟨(R Z2055 u8 8),Z6264,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2796,Z7257,Z2796,Z2796⟩⟩,⟨⟨Z557,(R (R Z4062 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1498 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2224,(R (R Z6568 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z2995 u126 126),(R (R Z7587 u64 64) u128 128),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z926,Z4196,Z926,Z926⟩,⟨Z1755,Z5527,Z1755,Z1755⟩,⟨(R u109 Z2424 109),Z6750,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3261 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R (R (R Z7836 u64 64) u118 118) u128 128),(R u65 Z23 65)⟩,⟨Z988,Z4336,Z988,Z988⟩,⟨(R Z1817 u103 103),Z5613,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2496 49),Z6811,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3616,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1200,(R (R Z4906 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1940,(R (R Z6098 u64 64) u128 128),Z1940,Z1940⟩,⟨Z2628,Z7039,Z2628,Z2628⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3799,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1404,(R (R Z4991 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u109 Z2116 109),Z6412,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2839 u103 103),(R (R Z7352 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4083 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),(R Z5140 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6616,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3037,(R (R Z7704 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z4384,Z1042,Z1042⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6848,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3661,Z267,Z267⟩,⟨(R u93 Z1299 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1976 u118 118),(R Z6150 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u84 Z2670 84),(R (R Z7136 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z478,Z3852,Z478,Z478⟩,⟨Z1443,(R (R Z5008 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2177,Z6496,Z2177,Z2177⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),Z7492,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4101 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1592 93),Z5309,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6660,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3087,Z7745,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R u24 Z1109 24),Z4510,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1852,Z5990,Z1852,Z1852⟩,⟨(R u49 Z2532 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3706,Z292,Z292⟩,⟨Z1347,(R (R Z4956 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2032,Z6210,Z2032,Z2032⟩,⟨Z2746,(R (R Z7187 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z524,Z3882,Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R (R Z5026 u12 12) u60 60) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2199,Z6544,Z2199,Z2199⟩,⟨(R u62 Z2964 62),Z7536,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z903,Z4123,Z903,Z903⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5477,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2356 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7772,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1154 24),Z4576,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1870,Z6058,Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3761,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1365,(R (R Z4973 u12 12) u76 76),Z1365,Z1365⟩,⟨(R u72 Z2069 72),Z6280,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2803,(R Z7273 u118 118),Z2803,Z2803⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4066 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2232,Z6578,Z2232,Z2232⟩,⟨Z2999,(R (R Z7604 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z934,Z4215,Z934,Z934⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z6759 u118 118),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3319,(R Z7803 u118 118),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35264 ok35264)
