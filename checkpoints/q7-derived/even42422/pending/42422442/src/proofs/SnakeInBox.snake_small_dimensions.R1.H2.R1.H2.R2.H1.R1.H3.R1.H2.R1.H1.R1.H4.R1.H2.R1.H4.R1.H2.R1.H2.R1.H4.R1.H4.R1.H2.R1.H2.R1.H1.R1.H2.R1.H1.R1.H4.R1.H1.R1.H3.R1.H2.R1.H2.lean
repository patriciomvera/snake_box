import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s20012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740897712504848) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 1008918473160097838) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311441666201) (lf 114358739402766) (lf 119311441666201) (lf 119311441666201)) (lf 3375389)) (node (node (lf 40133315338245) (lf 8264852997332330070040) (lf 40133315338245) (lf 40133315338245)) (node (lf 93696104730989123407757334) (lf 1130537656016338952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 141302345441489) (lf 127556637229126) (lf 141302345441489) (lf 141302345441489)) (lf 3375437)) (node (node (lf 12013723795) (lf 7896026204447548293148) (lf 12013723795) (lf 12013723795)) (node (lf 1564857) (lf 1130533259983028262) (lf 1564857) (lf 1564857)) (node (lf 15638257865) (lf 1153051260133146692) (lf 15638257865) (lf 15638257865)) (lf 3539327)) (node (node (lf 972878684850651272) (lf 112155286683688) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15772262603) (lf 114358336749576) (lf 15772262603) (lf 15772262603)) (lf 7986667575) (lf 963857187447791646))) (node (node (node (lf 1335443) (lf 112155286634512) (lf 1335443) (lf 1335443)) (node (lf 11142112669538808283150) (lf 112162266251316) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2056413) (lf 1153055654555844622) (lf 2056413) (lf 2056413)) (lf 3211559)) (node (node (lf 9597722763) (lf 109961363914776) (lf 9597722763) (lf 9597722763)) (node (lf 3825655833) (lf 1130533258372415502) (lf 3825655833) (lf 3825655833)) (node (lf 1892547) (lf 135256305746036) (lf 1892547) (lf 1892547)) (lf 3490135)) (node (node (lf 99516339626117) (lf 810734797835272222) (lf 99516339626117) (lf 99516339626117)) (node (lf 4899512325) (lf 1130517868833275972) (lf 4899512325) (lf 4899512325)) (node (lf 1135037413930598604) (lf 140753864687732) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 123158389325840)) (node (node (lf 990895282651873420) (lf 1135017065582231592) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 130306155323533) (lf 972886380290555912) (lf 130306155323533) (lf 130306155323533)) (lf 2072827) (lf 109964249595948))) (node (node (node (lf 10000343173) (lf 900818886352863248) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 9298167919530025418806) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369933) (lf 101166076067876) (lf 8389369933) (lf 8389369933)) (lf 3391797)) (node (node (lf 112160656171146) (lf 8264852999531353325596) (lf 112160656171146) (lf 112160656171146)) (node (lf 417835) (lf 16845684774) (lf 417835) (lf 417835)) (node (lf 7852564549) (lf 972886382169604132) (lf 7852564549) (lf 7852564549)) (lf 3309923)) (node (node (lf 118208171548823) (lf 963857187447619614) (lf 118208171548823) (lf 118208171548823)) (node (lf 1035945575395639430) (lf 1130537660848177232) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2105577) (lf 734173611149213724)) (node (node (lf 1351843) (lf 918833285130780716) (lf 1351843) (lf 1351843)) (node (lf 14027432137) (lf 101164465455116) (lf 14027432137) (lf 14027432137)) (lf 17249050849) (lf 918844280247222339))) (node (node (node (lf 2617434119) (lf 1135019264605519888) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 1130480481410842632) (lf 134702322458773) (lf 134702322458773)) (node (lf 778271) (lf 114361557975096) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 10604372102) (lf 819740897712652316) (lf 10604372102) (lf 10604372102)) (node (lf 1548469) (lf 16510050422) (lf 1548469) (lf 1548469)) (node (lf 7449927719) (lf 8707746009480191049784) (lf 7449927719) (lf 7449927719)) (lf 3449251)) (node (node (lf 31337759285257) (lf 109961766567966) (lf 31337759285257) (lf 31337759285257)) (node (lf 119311039013063) (lf 1130537662861443182) (lf 119311039013063) (lf 119311039013063)) (lf 7852564533) (lf 13087506460)) (node (node (lf 88859811084653856798556166) (lf 16912449580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12618104422856248672326) (lf 1153011673955860492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178761) (lf 16912449603)))) (node (node (node (node (lf 1106053) (lf 1008892084880637968) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 16912449582) (lf 3154485291) (lf 3154485291)) (node (lf 123159866687640) (lf 135249460641806) (lf 123159866687640) (lf 123159866687640)) (lf 3490077)) (node (node (lf 40134926082057) (lf 83565971079192) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107859607) (lf 16845471756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564942032) (lf 127557308317776) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490125)) (node (node (lf 3556941843) (lf 9298059818845317169180) (lf 3556941843) (lf 3556941843)) (node (lf 2105529) (lf 140754334040102) (lf 2105529) (lf 2105529)) (node (lf 16040943787) (lf 1153035867104346182) (lf 16040943787) (lf 16040943787)) (lf 13086556176)) (node (node (lf 1302683) (lf 900818886352863272) (lf 1302683) (lf 1302683)) (node (lf 59928551710789) (lf 17180983304) (lf 59928551710789) (lf 59928551710789)) (lf 135805928259766) (lf 10939121704))) (node (node (node (lf 872488965) (lf 98959536521232) (lf 872488965) (lf 872488965)) (node (lf 7717953587) (lf 123157382692916) (lf 7717953587) (lf 7717953587)) (node (lf 1826971) (lf 14496727060) (lf 1826971) (lf 1826971)) (lf 3375401)) (node (node (lf 1155085) (lf 8265060162915189489688) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 138003206012948) (lf 3825541145) (lf 3825541145)) (node (lf 1925283) (lf 7231871364596804927524) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 810731505810817156) (lf 1008893184392364062) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 918844288368394372) (lf 1130534361507938372) (lf 918844288368394372) (lf 918844288368394372)) (lf 1648378493627318318) (lf 702645109250031640)) (node (node (lf 10551960982613777399830) (lf 15033172008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8707800064226900869260) (lf 1044953869933412360) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711436585663037532) (lf 1597484))) (node (node (node (lf 11074117765) (lf 1135006070465789968) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593222676) (lf 123158724870216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16980386013) (lf 14496858148) (lf 16980386013) (lf 16980386013)) (lf 3408183)) (node (node (lf 17043571204107) (lf 918820090991149084) (lf 17043571204107) (lf 17043571204107)) (node (lf 2056381) (lf 13288824902) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 1098997067341004836) (lf 15638241445) (lf 15638241445)) (lf 3309929)) (node (node (lf 100615985488007) (lf 7379508364282998194206) (lf 100615985488007) (lf 100615985488007)) (node (lf 40136939708425) (lf 138004682965102) (lf 40136939708425) (lf 40136939708425)) (lf 7986913395) (lf 89620667007004)) (node (node (lf 1351717) (lf 918834384642424876) (lf 1351717) (lf 1351717)) (node (lf 712787) (lf 130851279847436) (lf 712787) (lf 712787)) (lf 3162371) (lf 1135017065582231619))) (node (node (node (lf 10134560903) (lf 1135030259721961488) (lf 10134560903) (lf 10134560903)) (node (lf 9002839869819446395028) (lf 747682759421771784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843297) (lf 134152767569976) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 44531361898505) (lf 963856087935991836) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091061) (lf 1130494776941264932) (lf 16980091061) (lf 16980091061)) (node (lf 15638257863) (lf 1098997068683182136) (lf 15638257863) (lf 15638257863)) (lf 3375485)) (node (node (lf 1261038683667202056) (lf 7896125284738862252062) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 119311039013061) (lf 140754334695542) (lf 119311039013061) (lf 119311039013061)) (lf 139104664461493) (lf 89620801191966)) (node (node (lf 126456052375714) (lf 918833285130780718) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311441748167) (lf 8560226075896518934540) (lf 119311441748167) (lf 119311441748167)) (lf 3162383) (lf 83565836697616)))) (node (node (node (node (lf 1597573) (lf 900806791724777488) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 7896026217641687826484) (lf 59926403964965) (lf 59926403964965)) (node (lf 778333) (lf 7305649321597894688782) (lf 778333) (lf 778333)) (lf 3440927)) (node (node (lf 79791760605869320014209028) (lf 918817891967942680) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 9076653869361651925158) (lf 140754333827084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 15571026024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375445)) (node (node (lf 29139004465157) (lf 9298077833243826683932) (lf 29139004465157) (lf 29139004465157)) (node (lf 614467) (lf 138003206307896) (lf 614467) (lf 614467)) (node (lf 59930162339885) (lf 140751985573968) (lf 59930162339885) (lf 59930162339885)) (lf 107214597963792)) (node (node (lf 10478020865789331144716) (lf 1135006070465789992) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 59928551661581) (lf 1153011673687425032) (lf 59928551661581) (lf 59928551661581)) (lf 1112522164304265398) (lf 112161125400616))) (node (node (node (lf 1409392645) (lf 123151745122320) (lf 1409392645) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 7527172402059630149686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 7231862348601457147924) (lf 1810525) (lf 1810525)) (lf 3440941)) (node (node (lf 42333143965709) (lf 138548666662936) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 16845553686) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 1153012775078117412) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 47830836387863) (lf 918821190502809630) (lf 47830836387863) (lf 47830836387863)) (node (lf 1630279) (lf 1130517868967493702) (lf 1630279) (lf 1630279)) (lf 1958121) (lf 918823944382414872)) (node (node (lf 999886538786652302) (lf 98959536537644) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1712209) (lf 6124958620587021942796) (lf 1712209) (lf 1712209)) (lf 141304224719085) (lf 100059182383139))) (node (node (node (lf 13221798021) (lf 1008906378532012048) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 123158993305676) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353181) (lf 135250937036836) (lf 16980353181) (lf 16980353181)) (lf 3522871)) (node (node (lf 25840603766799) (lf 85764994334748) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056347) (lf 1769627) (lf 2056347) (lf 2056347)) (node (lf 16443547845) (lf 8560118003799113007142) (lf 16443547845) (lf 16443547845)) (lf 3162479)) (node (node (lf 7896026205551489900690) (lf 8264952079822667284510) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 57729796874309) (lf 1130533264412213352) (lf 57729796874309) (lf 57729796874309)) (lf 16577880275) (lf 819744752848519196)) (node (node (lf 88255274414891845003001860) (lf 13422362668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7852302357) (lf 6125057699778824273932) (lf 7852302357) (lf 7852302357)) (lf 3260675) (lf 13691805772))) (node (node (node (lf 11208351879) (lf 7526974227183351070744) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 1130511267736879112) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520556818512) (lf 114362363281476) (lf 193520556818512) (lf 193520556818512)) (lf 3211591)) (node (node (lf 1225023080250851336) (lf 7379508363183486566428) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4228309023) (lf 828753601303609382) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 972886384317087812) (lf 16040911015) (lf 16040911015)) (lf 3473789)) (node (node (lf 119307280507017) (lf 123155906297886) (lf 119307280507017) (lf 119307280507017)) (node (lf 119311039013001) (lf 6124958618387998687240) (lf 119311039013001) (lf 119311039013001)) (lf 134706416615604) (lf 819744752982736926)) (node (node (lf 31338833174565) (lf 12214255662) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804250415303) (lf 1153055654421626892) (lf 135804250415303) (lf 135804250415303)) (lf 3440913) (lf 918817891967762448)))) (node (node (node (node (lf 1597575) (lf 1134993975837704208) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 109963242962996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 680011) (lf 6789149494732342476814) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 900803497552822404) (lf 1134990677302951960) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339772813353) (lf 1130504671069667342) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876163) (lf 135255500439656) (lf 1876163) (lf 1876163)) (lf 3539285)) (node (node (lf 99516339626131) (lf 8265105201110486532124) (lf 99516339626131) (lf 99516339626131)) (node (lf 1663171) (lf 1130537659237564472) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 1153052360450097232) (lf 16980484331) (lf 16980484331)) (lf 112163272884240)) (node (node (lf 85837127663780156267462668) (lf 918844280247222312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912724082885) (lf 8560117987306438590472) (lf 114912724082885) (lf 114912724082885)) (lf 7852597305) (lf 138549404860456))) (node (node (node (lf 4630683653) (lf 376848) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412501) (lf 8265060179407863906358) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321693) (lf 90170020102166) (lf 6510321693) (lf 6510321693)) (lf 3408175)) (node (node (lf 112710479093893) (lf 7379409283991684235292) (lf 112710479093893) (lf 112710479093893)) (node (lf 499755) (lf 138003206029334) (lf 499755) (lf 499755)) (node (lf 7047258149) (lf 1153022670682914852) (lf 7047258149) (lf 7047258149)) (lf 3162467)) (node (node (lf 84023517546404981246148614) (lf 1134993975837818910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1035945575462789314) (lf 140754334302278) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941737) (lf 13087473688)) (node (node (lf 303139) (lf 117653515911212) (lf 303139) (lf 303139)) (node (lf 53331750363153) (lf 6051198665889813790732) (lf 53331750363153) (lf 53331750363153)) (lf 9335178535360133824700) (lf 1008913530995081268))) (node (node (node (lf 4764803079) (lf 1008916274136809488) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025317) (lf 9298167931624653324364) (lf 134702591025317) (lf 134702591025317)) (node (lf 794719) (lf 127554489745446) (lf 794719) (lf 794719)) (lf 3440955)) (node (node (lf 86871016292486) (lf 10469343260) (lf 86871016292486) (lf 86871016292486)) (node (lf 8389107765) (lf 16846274670) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 8560226090190170095654) (lf 7047274567) (lf 7047274567)) (lf 3252619)) (node (node (lf 1253401) (lf 7896026205547059920926) (lf 1253401) (lf 1253401)) (node (lf 12101424440460528091144) (lf 140754334580840) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 8389566579) (lf 918820090991370268)) (node (node (lf 1026919682161262724) (lf 1008918473160097836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1531287650483863572) (lf 972867688861040652) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 3457285) (lf 14362001475))) (node (node (node (lf 13356032135) (lf 711652307095502872) (lf 13356032135) (lf 13356032135)) (node (lf 93694038668630720082395158) (lf 1044920334828765192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 141302345490641) (lf 135253084520516) (lf 141302345490641) (lf 141302345490641)) (lf 3342663)) (node (node (lf 3422740499) (lf 8264952078723155656732) (lf 3422740499) (lf 3422740499)) (node (lf 516127) (lf 1130517866820010022) (lf 516127) (lf 516127)) (node (lf 1908841) (lf 1153035866970128452) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 119309428007061) (lf 98959536521256) (lf 119309428007061) (lf 119309428007061)) (node (lf 7969930299079227113608) (lf 90169080578056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 974963) (lf 918821190502998046)) (node (node (lf 57728185999399) (lf 13422362670) (lf 57728185999399) (lf 57728185999399)) (node (lf 9076798002144061472918) (lf 90169483231246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211543) (lf 85764591550480))))) (node (node (node (node (node (lf 90117) (lf 900805692213133328) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 1135019264605519918) (lf 57728185999369) (lf 57728185999369)) (node (lf 123709622395033) (lf 14496677902) (lf 123709622395033) (lf 123709622395033)) (lf 3391773)) (node (node (lf 22541666230281) (lf 900803493189976088) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957927) (lf 1130538755527983112) (lf 101717107957927) (lf 101717107957927)) (node (lf 9445746397716005191888) (lf 135253218738246) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391821)) (node (node (lf 1220629) (lf 8264961085922410414108) (lf 1220629) (lf 1220629)) (node (lf 2105535) (lf 1130534359494672422) (lf 2105535) (lf 2105535)) (node (lf 128108541542600) (lf 972891882009526342) (lf 128108541542600) (lf 128108541542600)) (lf 83567380201488)) (node (node (lf 237595) (lf 376872) (lf 237595) (lf 237595)) (node (lf 13758980235) (lf 14496628744) (lf 13758980235) (lf 13758980235)) (lf 7986896983) (lf 1134993975838007326))) (node (node (node (lf 1597587) (lf 327696) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 7896125296833490157620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827027) (lf 1153056754067488782) (lf 1827027) (lf 1827027)) (lf 3260711)) (node (node (lf 11476770955) (lf 9298059816646293913624) (lf 11476770955) (lf 11476770955)) (node (lf 31339638497305) (lf 16845537300) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892515) (lf 17181868148) (lf 1892515) (lf 1892515)) (lf 3359067)) (node (node (lf 6641530511650192507012) (lf 900806791724859422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97926681079912863791333380) (lf 138003206406212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 138546787147792)) (node (node (lf 8117414155484147122316) (lf 13690830888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 130305886822541) (lf 972891877848776712) (lf 130305886822541) (lf 130305886822541)) (lf 2056435) (lf 112161125400620))) (node (node (node (lf 11074084997) (lf 918833285130780688) (lf 11074084997) (lf 11074084997)) (node (lf 93089501971846011145191444) (lf 112163608428616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241755165) (lf 107763145932836) (lf 6241755165) (lf 6241755165)) (lf 3424565)) (node (node (lf 918820095354028164) (lf 9297870667660967264284) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11584834534455200006170) (lf 16845832248) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6778560549) (lf 8560181053094384680996) (lf 6778560549) (lf 6778560549)) (lf 3342691)) (node (node (lf 118209782161559) (lf 1008893184392413214) (lf 118209782161559) (lf 118209782161559)) (node (lf 1646665) (lf 1130538760359821392) (lf 1646665) (lf 1646665)) (lf 1908945) (lf 711654507528044572)) (node (node (lf 1368227) (lf 12080021548) (lf 1368227) (lf 1368227)) (node (lf 15101206733) (lf 114358605185036) (lf 15101206733) (lf 15101206733)) (lf 2105597) (lf 918844288233209928))) (node (node (node (lf 4764917767) (lf 14362001424) (lf 4764917767) (lf 4764917767)) (node (lf 6936804533563976614036) (lf 1130481580922486792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101321431) (lf 14497022008) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 86871016292486) (lf 900805692213280796) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548445) (lf 16846340214) (lf 1548445) (lf 1548445)) (node (lf 7986798663) (lf 8560226100085774745656) (lf 7986798663) (lf 7986798663)) (lf 3539321)) (node (node (lf 10330428896601853558792) (lf 8265042151815214858270) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 114912455614601) (lf 1130538762775740532) (lf 114912455614601) (lf 114912455614601)) (lf 958517) (lf 963856087936163868)) (node (node (lf 88859811120682653817520134) (lf 1008923970718318636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12617996332616565440534) (lf 7674593209172499939340) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3211529) (lf 16913031292)))) (node (node (node (node (lf 1138821) (lf 1134992876326060048) (lf 1138821) (lf 1138821)) (node (lf 3154468875) (lf 1008923970718318638) (lf 3154468875) (lf 3154468875)) (node (lf 119311374549144) (lf 17181032462) (lf 119311374549144) (lf 119311374549144)) (lf 3522845)) (node (node (lf 79791760605864921497911300) (lf 900803493190008856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669479) (lf 1130531059214909452) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564909264) (lf 134154378182736) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178833)) (node (node (lf 29139004497941) (lf 112160655638556) (lf 29139004497941) (lf 29139004497941)) (node (lf 140750240579768) (lf 1130511270958104632) (lf 140750240579768) (lf 140750240579768)) (node (lf 1941613) (lf 1044953874094161990) (lf 1941613) (lf 1941613)) (lf 4496654352)) (node (node (lf 1269907) (lf 918833285130780712) (lf 1269907) (lf 1269907)) (node (lf 59928820162629) (lf 6125057697579801018376) (lf 59928820162629) (lf 59928820162629)) (lf 135805928128694) (lf 98966985670696))) (node (node (node (lf 1409359877) (lf 100059182366736) (lf 1409359877) (lf 1409359877)) (node (lf 92487031301390908245950482) (lf 138550545711156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056403) (lf 134150351650836) (lf 2056403) (lf 2056403)) (lf 3457321)) (node (node (lf 24740957888523) (lf 9298077831044803428376) (lf 24740957888523) (lf 24740957888523)) (node (lf 11511025036863824265240) (lf 1130533258775068692) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1990851) (lf 7305658340891777351716) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 810733705035423876) (lf 1134993975837786142) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8412634141899923931268) (lf 1130537660042870852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040935654) (lf 711652308504789016)) (node (node (lf 10551960982613777399822) (lf 16912449576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707854109071898132620) (lf 140751984984072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1711436585662906428) (lf 138546787147820))) (node (node (node (lf 13221601413) (lf 900819985864507408) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740181) (lf 138551887888456) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101304989) (lf 127554355527716) (lf 15101304989) (lf 15101304989)) (lf 3424567)) (node (node (lf 25839664226315) (lf 10469310492) (lf 25839664226315) (lf 25839664226315)) (node (lf 1564851) (lf 16845946950) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 1108004266595762212) (lf 16443613413) (lf 16443613413)) (lf 3342697)) (node (node (lf 118208171532423) (lf 7527082316872943042590) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729796874311) (lf 138005085618292) (lf 57729796874311) (lf 57729796874311)) (lf 13651122103080490516530) (lf 85766403620892)) (node (node (lf 29140078370853) (lf 963870381587218476) (lf 29140078370853) (lf 29140078370853)) (node (lf 942163) (lf 134149814779916) (lf 942163) (lf 942163)) (lf 3187075) (lf 1135017070347386952))) (node (node (node (lf 11208302727) (lf 702645107706527768) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424645268) (lf 1130494775062216712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457348688) (lf 135252279214136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293509)) (node (node (lf 44531361882121) (lf 1008892084880785436) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091037) (lf 1130504672546062372) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 1108004267937939512) (lf 15638257831) (lf 15638257831)) (lf 3391869)) (node (node (lf 84122774184073) (lf 8265060166213724373022) (lf 84122774184073) (lf 84122774184073)) (node (lf 128107668906181) (lf 76974940848136) (lf 128107668906181) (lf 128107668906181)) (lf 138554908754148) (lf 89620801224734)) (node (node (lf 126455045701766) (lf 12080021550) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311441748119) (lf 8707800028486463782924) (lf 119311441748119) (lf 119311441748119)) (lf 3244303) (lf 83565970915344)))) (node (node (node (node (lf 1138823) (lf 918821190502694928) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 8264961099116549947444) (lf 59927477723173) (lf 59927477723173)) (node (lf 761939) (lf 8560027918612425900046) (lf 761939) (lf 761939)) (lf 3473695)) (node (node (lf 83572078723204) (lf 10200924184) (lf 83572078723204) (lf 83572078723204)) (node (lf 9076653869361651925142) (lf 10403037198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 16376332404) (lf 1892581) (lf 1892581)) (lf 3391829)) (node (node (lf 3557007381) (lf 117658213859356) (lf 3557007381) (lf 3557007381)) (node (lf 680003) (lf 1044936279022436408) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 8707908152260916215888) (lf 68726792233005) (lf 68726792233005)) (lf 109964249595920)) (node (node (lf 10478164980977407000588) (lf 900819985864507432) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114947140) (lf 6789149491433807593480) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986913385) (lf 112163272884264))) (node (node (node (lf 2483134469) (lf 138546786959376) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 794717) (lf 972867689397911572) (lf 794717) (lf 794717)) (lf 3457325)) (node (node (lf 42334217707533) (lf 9298167903037351002136) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622745) (lf 1130511268676403222) (lf 12416622745) (lf 12416622745)) (node (lf 7315726437) (lf 972878685588095012) (lf 7315726437) (lf 7315726437)) (lf 3490145)) (node (node (lf 47832447000599) (lf 10603560990) (lf 47832447000599) (lf 47832447000599)) (node (lf 12027736550504451858498) (lf 138003206422598) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2105583) (lf 918817891968114712)) (node (node (lf 999903581552459926) (lf 100059182383148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 53331750395977) (lf 6789041407241773760524) (lf 53331750395977) (lf 53331750395977)) (lf 9445872513900345131196) (lf 112161125400622))) (node (node (node (lf 1006706695) (lf 1135007169977434128) (lf 1006706695) (lf 1006706695)) (node (lf 103916265447589) (lf 138552156323916) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232406172) (lf 17181212708) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3277113)) (node (node (lf 25840603750411) (lf 810733698323677212) (lf 25840603750411) (lf 25840603750411)) (node (lf 9224227824150015983770) (lf 2056408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547813) (lf 9076626837863919976486) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 7896026202252887867526) (lf 9297969747952281223198) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 44535120437257) (lf 1130534363923857512) (lf 44535120437257) (lf 44535120437257)) (lf 2007157) (lf 900805692213452828)) (node (node (lf 98967120789636) (lf 1008916274136809516) (lf 98967120789636) (lf 98967120789636)) (node (lf 1531287651155066948) (lf 6789140486433576091660) (lf 1531287651155066948) (lf 1531287651155066948)) (lf 3326211) (lf 963882476215304259))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 1130512367248523272) (lf 65424767508519) (lf 65424767508519)) (node (lf 193520556802128) (lf 14497120324) (lf 193520556802128) (lf 193520556802128)) (lf 3227975)) (node (node (lf 1225023080250834952) (lf 7527082315773431414812) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516151) (lf 1130504672680280102) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 972891881875308612) (lf 16577781959) (lf 16577781959)) (lf 3506557)) (node (node (lf 119309428007063) (lf 138549069316126) (lf 119309428007063) (lf 119309428007063)) (node (lf 128107132035209) (lf 8559928836122088685576) (lf 128107132035209) (lf 128107132035209)) (lf 1135041812513980596) (lf 819741998096760862)) (node (node (lf 22542605918217) (lf 963870381587218478) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441649815) (lf 6051198666989325418510) (lf 119311441649815) (lf 119311441649815)) (lf 3457297) (lf 10200743952)))) (node (node (node (node (lf 1204363) (lf 2953117712) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059404) (lf 7896107282434980642868) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12765570287955020955674) (lf 7674593210272011567118) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195173)) (node (node (lf 109961364447366) (lf 7379508360984463310872) (lf 109961364447366) (lf 109961364447366)) (node (lf 3825655861) (lf 1130511268139532302) (lf 3825655861) (lf 3825655861)) (node (lf 1876131) (lf 17181769832) (lf 1876131) (lf 1876131)) (lf 3359063)) (node (node (lf 86321931657349) (lf 9298167905236374257692) (lf 86321931657349) (lf 86321931657349)) (node (lf 1728707) (lf 1130538758749208632) (lf 1728707) (lf 1728707)) (node (lf 15906726093) (lf 9076897076931306881104) (lf 15906726093) (lf 15906726093)) (lf 286736)) (node (node (lf 846763051944411276) (lf 13422362664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 121510062301381) (lf 7674728314962298044424) (lf 121510062301381) (lf 121510062301381)) (lf 206716105818216) (lf 138551552344104))) (node (node (node (lf 4630814725) (lf 123151745138704) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (node (lf 761933) (lf 114359276273686) (lf 761933) (lf 761933)) (lf 3457327)) (node (node (lf 85771370446980) (lf 7526983236581629083676) (lf 85771370446980) (lf 85771370446980)) (node (lf 499739) (lf 16845668388) (lf 499739) (lf 499739)) (node (lf 7852630117) (lf 7305793448880598712356) (lf 7852630117) (lf 7852630117)) (lf 3195235)) (node (node (lf 87421443301523) (lf 819741997224280094) (lf 87421443301523) (lf 87421443301523)) (node (lf 963880284776317062) (lf 1130531063778312272) (lf 963880284776317062) (lf 963880284776317062)) (lf 2105581) (lf 963853888912908312)) (node (node (lf 319523) (lf 123151745138732) (lf 319523) (lf 319523)) (node (lf 1513262256791060552) (lf 972858892767887372) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 210014640521278) (lf 1135006073083625524))) (node (node (node (lf 1543626759) (lf 1135017065582231568) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025301) (lf 123159664394326) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338079) (lf 135251071254566) (lf 6510338079) (lf 6510338079)) (lf 3473723)) (node (node (lf 86871016292486) (lf 963856087935975452) (lf 86871016292486) (lf 86871016292486)) (node (lf 4094009373) (lf 16375832692) (lf 4094009373) (lf 4094009373)) (node (lf 7047274535) (lf 1153035864956862502) (lf 7047274535) (lf 7047274535)) (lf 3375481)) (node (node (lf 13745439023113) (lf 8264961087021922041886) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912455614661) (lf 1130534364192292972) (lf 114912455614661) (lf 114912455614661)) (lf 7852679221) (lf 918841536836894748)) (node (node (lf 1026919682161262724) (lf 1135019264605519916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1531287651154952212) (lf 8560027917512914272268) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 3482023) (lf 14362894422))) (node (node (node (lf 1122313) (lf 7379409281792660979736) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 1130531058946473992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890961617) (lf 17181474884) (lf 123709890961617) (lf 123709890961617)) (lf 3408201)) (node (node (lf 10134659219) (lf 9297969746852769595420) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 138003206160422) (lf 1564855) (lf 1564855)) (node (lf 7047274537) (lf 1044953873959944260) (lf 7047274537) (lf 7047274537)) (lf 3408255)) (node (node (lf 119309428007049) (lf 112155286667304) (lf 119309428007049) (lf 119309428007049)) (node (lf 8560226109437932765320) (lf 91268592222216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 974951) (lf 10940039198)) (node (node (lf 57727112241161) (lf 1135017065582231598) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798001593970114710) (lf 91268994875406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079) (lf 85764859985936))))) (node (node (node (node (node (lf 286725) (lf 918820090991050768) (lf 286725) (lf 286725)) (node (lf 10920724715757726105608) (lf 14362001454) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 123159866687688) (lf 127552879132686) (lf 123159866687688) (lf 123159866687688)) (lf 3440925)) (node (node (lf 40133852274697) (lf 10200875032) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107957911) (lf 140754333794312) (lf 101717107957911) (lf 101717107957911)) (node (lf 1013431976714764496) (lf 17181491270) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440973)) (node (node (lf 29139004465171) (lf 7527172387765978988572) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548473) (lf 1130537658029604902) (lf 1548473) (lf 1548473)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939)) (lf 85766403489808)) (node (node (lf 253979) (lf 123151745138728) (lf 253979) (lf 253979)) (node (lf 1679437) (lf 127552476479496) (lf 1679437) (lf 1679437)) (lf 7986667575) (lf 10939105320))) (node (node (node (lf 7158066364012550996100) (lf 138546786926608) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 9298077846437966217268) (lf 1466419) (lf 1466419)) (node (lf 1827019) (lf 90169885884436) (lf 1827019) (lf 1827019)) (lf 3309863)) (node (node (lf 11476787339) (lf 112160387203096) (lf 11476787339) (lf 11476787339)) (node (lf 3825639465) (lf 1130493676355878932) (lf 3825639465) (lf 3825639465)) (node (lf 1990891) (lf 17181884534) (lf 1990891) (lf 1990891)) (lf 3391835)) (node (node (lf 702645114753925252) (lf 918821190502776862) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 125907840344261) (lf 1130531062973005892) (lf 125907840344261) (lf 125907840344261)) (lf 7449960495) (lf 138551552344080)) (node (node (lf 1302559) (lf 1008918473160097832) (lf 1302559) (lf 1302559)) (node (lf 8707854109071898132676) (lf 8560226073697495678984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056427) (lf 112163272884268))) (node (node (node (lf 13221568645) (lf 12080021520) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337380) (lf 8265060189303468556360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389369885) (lf 108862657576996) (lf 8389369885) (lf 8389369885)) (lf 3506485)) (node (node (lf 112160656171140) (lf 85764860084252) (lf 112160656171140) (lf 112160656171140)) (node (lf 1564861) (lf 13154607172) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1044953871812460580) (lf 16443580645) (lf 16443580645)) (lf 3178857)) (node (node (lf 100615985488019) (lf 1134993975837835294) (lf 100615985488019) (lf 100615985488019)) (node (lf 44535120453701) (lf 138004280311912) (lf 44535120453701) (lf 44535120453701)) (lf 2105553) (lf 89620666974236)) (node (node (lf 1400995) (lf 1008905279020367916) (lf 1400995) (lf 1400995)) (node (lf 15101206729) (lf 14496661516) (lf 15101206729) (lf 15101206729)) (lf 17249050849) (lf 13422362691))) (node (node (node (lf 4765048839) (lf 15033171984) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 10402988040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101321375) (lf 127555697705016) (lf 15101321375) (lf 15101321375)) (lf 3178821)) (node (node (lf 9346855575561) (lf 918820090991198236) (lf 9346855575561) (lf 9346855575561)) (node (lf 2072765) (lf 2097307) (lf 2072765) (lf 2072765)) (node (lf 6912794663) (lf 8707800052675719594040) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 1261021641035644936) (lf 9298059819944828796958) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 119310502125705) (lf 140753863868443) (lf 119310502125705) (lf 119310502125705)) (lf 8389566517) (lf 1134992876326379548)) (node (node (lf 88859811120685952352403462) (lf 1135030259721961516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12618104422856248672278) (lf 9002839847275296391180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293449) (lf 1135024762163740739)))) (node (node (node (node (lf 1204357) (lf 86864371630096) (lf 1204357) (lf 1204357)) (node (lf 7181033515) (lf 1135030259721961518) (lf 7181033515) (lf 7181033515)) (node (lf 1008925627905540248) (lf 6125057700878335901710) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359007)) (node (node (lf 79791760605869319544422404) (lf 10200907800) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135801968418967) (lf 1130533258238197772) (lf 135801968418967) (lf 135801968418967)) (node (lf 1153045214430691536) (lf 135253889826896) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211601)) (node (node (lf 1946361877) (lf 7896125283639350624284) (lf 1946361877) (lf 1946361877)) (node (lf 565315) (lf 1130512370469748792) (lf 565315) (lf 565315)) (node (lf 59930564993069) (lf 140751985492038) (lf 59930564993069) (lf 59930564993069)) (lf 13086588944)) (node (node (lf 1269899) (lf 963869282075574312) (lf 1269899) (lf 1269899)) (node (lf 44535388872717) (lf 6789140484234552836104) (lf 44535388872717) (lf 44535388872717)) (lf 1112522164304265398) (lf 100066497314856))) (node (node (node (lf 2483101701) (lf 109955994976272) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 8265105214304626065460) (lf 12282405043) (lf 12282405043)) (node (lf 2056395) (lf 135249863294996) (lf 2056395) (lf 2056395)) (lf 3375405)) (node (node (lf 24740152582149) (lf 117657945423896) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416639157) (lf 1130537656821645332) (lf 12416639157) (lf 12416639157)) (node (lf 1990819) (lf 972868789983297572) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 1237015) (lf 86864505962526) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 1130538759554515012) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17248936173) (lf 89620398571544)) (node (node (lf 86441664369572064459407374) (lf 1008923970718318632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8707854107422429315212) (lf 1153049057083326472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1711436585126035516) (lf 138551552344108))) (node (node (node (lf 11074183301) (lf 918834384642424848) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 9298167929425630068808) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353229) (lf 130852890460196) (lf 16980353229) (lf 16980353229)) (lf 3473719)) (node (node (lf 17043571204103) (lf 963856087935942684) (lf 17043571204103) (lf 17043571204103)) (node (lf 2056383) (lf 13959913552) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 1153049058962374692) (lf 15906676933) (lf 15906676933)) (lf 3195245)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120453641) (lf 138005219836022) (lf 44535120453641) (lf 44535120453641)) (lf 16577896691) (lf 107212853051420)) (node (node (lf 29140078338053) (lf 1008906378532012076) (lf 29140078338053) (lf 29140078338053)) (node (lf 679955) (lf 135249326424076) (lf 679955) (lf 679955)) (lf 3195139) (lf 13690830883))) (node (node (node (lf 13355786375) (lf 702645107840745496) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 828747552714588168) (lf 1499191) (lf 1499191)) (node (lf 193520556818524) (lf 17181376568) (lf 193520556818524) (lf 193520556818524)) (lf 3342661)) (node (node (lf 1224988445433233416) (lf 1134992876326207516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564735) (lf 1098968476816801819) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 1153049060304551992) (lf 16577847527) (lf 16577847527)) (lf 3416479)) (node (node (lf 101715094462613) (lf 9298077834343338311710) (lf 101715094462613) (lf 101715094462613)) (node (lf 119310502109321) (lf 1152998479547695112) (lf 119310502109321) (lf 119310502109321)) (lf 1135041812513980596) (lf 89620801241118)) (node (node (lf 1035927981061849222) (lf 1008905279020367918) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122610110881991) (lf 140751985016844) (lf 122610110881991) (lf 122610110881991)) (lf 3375377) (lf 810731499300257808)))) (node (node (node (node (lf 1204359) (lf 10603446288) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 9297978767246163886132) (lf 59926403915789) (lf 59926403915789)) (node (lf 778323) (lf 9002749776382260445198) (lf 778323) (lf 778323)) (lf 3490079)) (node (node (lf 900803497552822404) (lf 963853888912736280) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653868811560468630) (lf 16845488142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 16510550134) (lf 1925349) (lf 1925349)) (lf 3424597)) (node (node (lf 3556941829) (lf 123155772080156) (lf 3556941829) (lf 3556941829)) (node (lf 1614019) (lf 1130531062167699512) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590604) (lf 9003074071839315427408) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 112161125400592)) (node (node (lf 10478164998020038606868) (lf 12214255656) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 100344237589254090412032012) (lf 8560036922513145774088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913337) (lf 1335336))) (node (node (node (lf 4630618117) (lf 100059182383120) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 7896107283534492270646) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321741) (lf 8560027921910960783380) (lf 6510321741) (lf 6510321741)) (lf 3506477)) (node (node (lf 42334217805837) (lf 711654505984540700) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717040857240) (lf 1130512368188047382) (lf 101717040857240) (lf 101717040857240)) (node (lf 7852597349) (lf 8560118002699601379364) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 47830836371463) (lf 963857187447603230) (lf 47830836371463) (lf 47830836371463)) (node (lf 12027736542807803314182) (lf 1130531063107223622) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1958097) (lf 918841536568459288)) (node (node (lf 999903581552459918) (lf 112155286683692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535388905489) (lf 1152999579327774732) (lf 44535388905489) (lf 44535388905489)) (lf 9445872513900345000124) (lf 1335342))) (node (node (node (lf 1543577607) (lf 918844280247222288) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447573) (lf 8265105227498765598796) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826911) (lf 101166210285606) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 9961376916589078724614) (lf 819740897712635932) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4094074925) (lf 16846225512) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 1153022670817132582) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 7896026205551489900678) (lf 7527091324072197799966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729259970569) (lf 1130537662458789992) (lf 57729259970569) (lf 57729259970569)) (lf 8389566579) (lf 900827138327379996)) (node (node (lf 125356406513826) (lf 13690830892) (lf 125356406513826) (lf 125356406513826)) (node (lf 1531274456344330260) (lf 7231862344203410636812) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 3416479) (lf 1135019264605519939))) (node (node (node (lf 11208417415) (lf 7895909108658213191704) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 1130517864806744072) (lf 65424767508503) (lf 65424767508503)) (node (lf 123710025179345) (lf 127556503011396) (lf 123710025179345) (lf 123710025179345)) (lf 3260743)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (node (lf 4228243487) (lf 1130511269750145062) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 8560226106682844512324) (lf 16577781927) (lf 16577781927)) (lf 3539325)) (node (node (lf 101715094446217) (lf 8265105202209998159902) (lf 101715094446217) (lf 101715094446217)) (node (lf 128107668906121) (lf 1152999579059339272) (lf 128107668906121) (lf 128107668906121)) (lf 138554908639412) (lf 900806791725080606)) (node (node (lf 57727112241189) (lf 1008906378532012078) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804250415255) (lf 82472901722126) (lf 135804250415255) (lf 135804250415255)) (lf 3490065) (lf 1134990677302771728)))) (node (node (node (node (lf 1335435) (lf 100059182333968) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856010252) (lf 8265042163909842763828) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1827037) (lf 8560036925811680657422) (lf 1827037) (lf 1827037)) (lf 3227941)) (node (node (lf 109961364447364) (lf 8264952076524132401176) (lf 109961364447364) (lf 109961364447364)) (node (lf 31339772715033) (lf 1130517865209397262) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 135255768875116) (lf 1925351) (lf 1925351)) (lf 3408215)) (node (node (lf 99516339658901) (lf 86864371712030) (lf 99516339658901) (lf 99516339658901)) (node (lf 1613893) (lf 140754334187576) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 1099005866923688040) (lf 16980484325) (lf 16980484325)) (lf 1335312)) (node (node (lf 990878240020267148) (lf 963880277192015912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306155323589) (lf 972885280778911752) (lf 130306155323589) (lf 130306155323589)) (lf 206716105818168) (lf 10939121708))) (node (node (node (lf 78582687194285503361908741) (lf 138546786975760) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 64325255864357) (lf 138550679928886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1024093) (lf 135249997512726) (lf 1024093) (lf 1024093)) (lf 3506479)) (node (node (lf 918820095354028164) (lf 86871887822876) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516147) (lf 11140382747) (lf 516147) (lf 516147)) (node (lf 7315693637) (lf 972885282657959972) (lf 7315693637) (lf 7315693637)) (lf 3228003)) (node (node (lf 87421443301511) (lf 918821190502826014) (lf 87421443301511) (lf 87421443301511)) (node (lf 1035937878814244998) (lf 1130533262801600592) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941713) (lf 1134990677303123992)) (node (node (lf 352291) (lf 138546786975788) (lf 352291) (lf 352291)) (node (lf 1513254010118275088) (lf 90169349013516) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 210014103650366) (lf 1135014320561684532))) (node (node (node (lf 2617368583) (lf 13690830864) (lf 2617368583) (lf 2617368583)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (node (lf 778327) (lf 17181229094) (lf 778327) (lf 778327)) (lf 3506491)) (node (node (lf 9597698182) (lf 1008892084880769052) (lf 9597698182) (lf 9597698182)) (node (lf 8389107757) (lf 16846323828) (lf 8389107757) (lf 8389107757)) (node (lf 7986864231) (lf 1153049059096592422) (lf 7986864231) (lf 7986864231)) (lf 3408249)) (node (node (lf 31337759301653) (lf 9297978755151535980574) (lf 31337759301653) (lf 31337759301653)) (node (lf 119310502125765) (lf 1099008059235991579) (lf 119310502125765) (lf 119310502125765)) (lf 1024117) (lf 10940022812)) (node (node (lf 1368103) (lf 14362001452) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 8707601870102859120652) (lf 1761367) (lf 1761367)) (lf 3514795) (lf 15033172035))) (node (node (node (lf 22541129293831) (lf 86871619387416) (lf 22541129293831) (lf 22541129293831)) (node (lf 93696104730989123407855638) (lf 1130533257969762312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 141302345474265) (lf 114362497499206) (lf 141302345474265) (lf 141302345474265)) (lf 3424585)) (node (node (lf 12013707411) (lf 7527091322972686172188) (lf 12013707411) (lf 12013707411)) (node (lf 1564831) (lf 1044926383417786406) (lf 1564831) (lf 1564831)) (node (lf 7047028777) (lf 140751985475652) (lf 7047028777) (lf 7047028777)) (lf 3441023)) (node (node (lf 828746454143238280) (lf 360488) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8560262138234951729288) (lf 101164197019656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 974935) (lf 10603749406)) (node (node (lf 31338833158153) (lf 13690830894) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709622509769) (lf 101164599672846) (lf 123709622509769) (lf 123709622509769)) (lf 3408153) (lf 85764994203664))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10469212176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786378440740) (lf 15033172014) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1008925627905540248) (lf 134149948997646) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3473693)) (node (node (lf 40134926016521) (lf 1008889885857480728) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015777091751) (lf 10403020812) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564942040) (lf 14497218640) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457357)) (node (node (lf 1946329107) (lf 109961632350236) (lf 1946329107) (lf 1946329107)) (node (lf 2105533) (lf 1130538757541249062) (lf 2105533) (lf 2105533)) (node (lf 15906726059) (lf 8707800060372300988486) (lf 15906726059) (lf 15906726059)) (lf 86865915133968)) (node (node (lf 1286299) (lf 138546786975784) (lf 1286299) (lf 1286299)) (node (lf 44535388921925) (lf 135249057988616) (lf 44535388921925) (lf 44535388921925)) (lf 135805928259798) (lf 13086588968))) (node (node (node (lf 1089541) (lf 3087368208) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (node (lf 2056415) (lf 114359142055956) (lf 2056415) (lf 2056415)) (lf 3326247)) (node (node (lf 13624270987) (lf 7896125281440327368728) (lf 13624270987) (lf 13624270987)) (node (lf 3825639449) (lf 1130504671472320532) (lf 3825639449) (lf 3825639449)) (node (lf 1925315) (lf 6789149506826970382372) (lf 1925315) (lf 1925315)) (lf 3440987)) (node (node (lf 810733705035423890) (lf 10603528222) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1026932878649893058) (lf 1130533261996294212) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7449927727) (lf 734172511369134104)) (node (node (lf 10551816850382935736334) (lf 1135019264605519912) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8117504253868195217548) (lf 1153035862943596552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2072701) (lf 1335340))) (node (node (node (lf 10000375941) (lf 1008905279020367888) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 9298077857433082495048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101305037) (lf 114360215797796) (lf 15101305037) (lf 15101305037)) (lf 3522869)) (node (node (lf 1171471) (lf 810733698323644444) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 16845930564) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 1071975469576732708) (lf 15638241477) (lf 15638241477)) (lf 3211625)) (node (node (lf 118208171532435) (lf 6715425577628246376478) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259987013) (lf 138004548747372) (lf 57729259987013) (lf 57729259987013)) (lf 1153052362330144976) (lf 107212853018652)) (node (node (lf 1466531) (lf 1135006070465789996) (lf 1466531) (lf 1466531)) (node (lf 123159329734856) (lf 127552744914956) (lf 123159329734856) (lf 123159329734856)) (lf 2105569) (lf 13423370312))) (node (node (node (lf 9597689991) (lf 16912449552) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759956) (lf 16845438984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038111) (lf 130854232637496) (lf 14967038111) (lf 14967038111)) (lf 3195205)) (node (node (lf 44531361898509) (lf 10469359644) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058205) (lf 2097403) (lf 12685058205) (lf 12685058205)) (node (lf 16577798375) (lf 1153035866164822072) (lf 16577798375) (lf 16577798375)) (lf 3219847)) (node (node (lf 1261038683667218452) (lf 112160789856286) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 128106595147913) (lf 140754334679156) (lf 128106595147913) (lf 128106595147913)) (lf 139104664576181) (lf 1135014318951071772)) (node (node (lf 100066766635142) (lf 900818886352863278) (lf 100066766635142) (lf 100066766635142)) (node (lf 12618104422856248573974) (lf 1153029266142167052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326217) (lf 702645106632753168)))) (node (node (node (node (lf 1335429) (lf 810734797835190288) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 7527091336166825705524) (lf 128654337392778) (lf 128654337392778)) (node (lf 123159866572952) (lf 6789140487533087719438) (lf 123159866572952) (lf 123159866572952)) (lf 3408159)) (node (node (lf 79791760605869320014209030) (lf 1008889885857513496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7010591510958326464662) (lf 1130537656284774412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 17181573200) (lf 843877) (lf 843877)) (lf 3244369)) (node (node (lf 3556974613) (lf 8265060165114212745244) (lf 3556974613) (lf 3556974613)) (node (lf 581699) (lf 1130517868027969592) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 1044953874765250640) (lf 68726792429613) (lf 68726792429613)) (lf 13086605328)) (node (node (lf 1286173) (lf 1008905279020367912) (lf 1286173) (lf 1286173)) (node (lf 59928820162573) (lf 8560027915313891016712) (lf 59928820162573) (lf 59928820162573)) (lf 135805122822326) (lf 109964249595944))) (node (node (node (lf 4630585349) (lf 360464) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 9298167918430513791028) (lf 16308936883) (lf 16308936883)) (node (lf 9224371956932425629850) (lf 17181081620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391789)) (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107974297) (lf 140754333892628) (lf 101717107974297) (lf 101717107974297)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993)) (node (node (lf 30238650343447) (lf 900806791724892190) (lf 30238650343447) (lf 30238650343447)) (node (lf 1026932878448541828) (lf 140754334285892) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1958125) (lf 900803493190197272)) (node (node (lf 855771350710796430) (lf 1135030259721961512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8707854109071898083468) (lf 78074720927756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 14020088509751603462204) (lf 98966985670702))) (node (node (node (lf 13221666949) (lf 12214255632) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 117661435084876) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832738461) (lf 134151425392676) (lf 14832738461) (lf 14832738461)) (lf 3506487)) (node (node (lf 25839664226311) (lf 1008892084880736284) (lf 25839664226311) (lf 25839664226311)) (node (lf 2056371) (lf 16846028880) (lf 2056371) (lf 2056371)) (node (lf 15906676901) (lf 7674674288259443916838) (lf 15906676901) (lf 15906676901)) (lf 3244397)) (node (node (lf 7895918115861830975622) (lf 7896017198347805163550) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729259986953) (lf 17181925592) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515) (lf 89620667023388)) (node (node (lf 88255274378863047984037892) (lf 918844280247222316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7718232147) (lf 17181016076) (lf 7718232147) (lf 7718232147)) (lf 3219847) (lf 13690830915))) (node (node (node (lf 10134610055) (lf 7379400274593406222360) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796967) (lf 1130504670667014152) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585320401457348688) (lf 108864805060676) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162439)) (node (node (lf 1225023080250851340) (lf 6715425576528734748700) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228309039) (lf 1130537657895387172) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 7674737355146901635140) (lf 16040911047) (lf 16040911047)) (lf 3441021)) (node (node (lf 101715094462601) (lf 117658348077086) (lf 101715094462601) (lf 101715094462601)) (node (lf 128106595131529) (lf 78074452492296) (lf 128106595131529) (lf 128106595131529)) (lf 138554908754100) (lf 810737553727979550)) (node (node (lf 1035927981061849222) (lf 918834384642424878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122610110881943) (lf 1153051256375050252) (lf 122610110881943) (lf 122610110881943)) (lf 3408145) (lf 900803493189845008)))) (node (node (node (node (lf 1335431) (lf 1008893184392282128) (lf 1335431) (lf 1335431)) (node (lf 11068316684945203691532) (lf 7527172400960118521908) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 778315) (lf 9076536752677232869390) (lf 778315) (lf 778315)) (lf 3522847)) (node (node (lf 109960357789828) (lf 1008889885857529880) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515577) (lf 1130494775464869902) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 2097368) (lf 1990885) (lf 1990885)) (lf 3473749)) (node (node (lf 86321931657363) (lf 138548935098396) (lf 86321931657363) (lf 86321931657363)) (node (lf 1630403) (lf 1130533261190987832) (lf 1630403) (lf 1630403)) (node (lf 13429720636300764741676) (lf 1153051260938453072) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 112155286855696)) (node (node (lf 10478164998020038606860) (lf 1008906378532012072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 100344827939109294114947084) (lf 1153012773199069192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986815033) (lf 123156241842216))) (node (node (node (lf 2483200005) (lf 112155286683664) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579221) (lf 112162400469046) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389402717) (lf 9002839851673342902292) (lf 8389402717) (lf 8389402717)) (lf 3359023)) (node (node (lf 112710479093899) (lf 6641539521041959993372) (lf 112710479093899) (lf 112710479093899)) (node (lf 516157) (lf 1130517865746268182) (lf 516157) (lf 516157)) (node (lf 7047258181) (lf 9002839860469435924516) (lf 7047258181) (lf 7047258181)) (lf 3539297)) (node (node (lf 47832447049751) (lf 1008893184392396830) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217821732469624815622) (lf 1130537660177088582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248919785) (lf 10201096216)) (node (node (lf 8191210140077751713934) (lf 376876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 53331750395921) (lf 81373255860236) (lf 53331750395921) (lf 53331750395921)) (lf 9445872513899808129212) (lf 1597486))) (node (node (node (lf 2617319431) (lf 13422362640) (lf 2617319431) (lf 2617319431)) (node (lf 101716973625493) (lf 9298122895628379537484) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338135) (lf 114360350015526) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 9961448981879765196806) (lf 900805692213264412) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4094074909) (lf 16846258284) (lf 4094074909) (lf 4094074909)) (node (lf 7449944167) (lf 7674728331454972461094) (lf 7449944167) (lf 7449944167)) (lf 3539315)) (node (node (lf 7896026205551422750854) (lf 100066161770526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729796874249) (lf 1130538761970434152) (lf 57729796874249) (lf 57729796874249)) (lf 7852679221) (lf 918823944650850332)) (node (node (lf 125355399856260) (lf 963882476215304236) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531287651155066900) (lf 7305649320498383061004) (lf 1531287651155066900) (lf 1531287651155066900)) (lf 3449251) (lf 1135019269370642508))) (node (node (node (lf 13355901063) (lf 8264843990133075312664) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 138003205914632) (lf 65424633159703) (lf 65424633159703)) (node (lf 141302345490649) (lf 134153572876356) (lf 141302345490649) (lf 141302345490649)) (lf 3293511)) (node (node (lf 1543675923) (lf 7896017197248293535772) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 1130512369261789222) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 8707800059272789360708) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 119307280490633) (lf 9298167906335885885470) (lf 119307280490633) (lf 119307280490633)) (node (lf 8560262142083443769540) (lf 1153002877594271752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023543) (lf 918823944785068062)) (node (node (lf 31338833174537) (lf 1135007169977434158) (lf 31338833174537) (lf 31338833174537)) (node (lf 9076770979996205891734) (lf 6051207674188580175886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522833) (lf 711654505045000208)))) (node (node (node (node (lf 1597579) (lf 109955994943504) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 9298059832039456702516) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810635) (lf 1153035863346249742) (lf 1810635) (lf 1810635)) (lf 3162407)) (node (node (lf 1006739467) (lf 8264961083723387158552) (lf 1006739467) (lf 1006739467)) (node (lf 3825655849) (lf 1130531059349127182) (lf 3825655849) (lf 3825655849)) (node (lf 1990887) (lf 135255903092846) (lf 1990887) (lf 1990887)) (lf 3424599)) (node (node (lf 99516071190661) (lf 86864505929758) (lf 99516071190661) (lf 99516071190661)) (node (lf 5167980613) (lf 1130512371275055172) (lf 5167980613) (lf 5167980613)) (node (lf 16980484301) (lf 1108019663248212084) (lf 16980484301) (lf 16980484301)) (lf 1597456)) (node (node (lf 990895282651873428) (lf 1008916274136809512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 114912724033677) (lf 7674737322161552801800) (lf 114912724033677) (lf 114912724033677)) (lf 206715971502136) (lf 100066497314860))) (node (node (node (lf 9463472261) (lf 819754091852234768) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 8265105215404137693238) (lf 64325255864341) (lf 64325255864341)) (node (lf 761885) (lf 91270471270436) (lf 761885) (lf 761885)) (lf 3277107)) (node (node (lf 112159649513604) (lf 7895918118056491204636) (lf 112159649513604) (lf 112159649513604)) (node (lf 516123) (lf 11141341222) (lf 516123) (lf 516123)) (node (lf 7315693605) (lf 8560172045895129923620) (lf 7315693605) (lf 7315693605)) (lf 3260771)) (node (node (lf 100615985504407) (lf 10603577374) (lf 100615985504407) (lf 100615985504407)) (node (lf 8486466154191170060422) (lf 1130534362313244752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248886993) (lf 1135014318682636312)) (node (node (lf 417827) (lf 900818886352863276) (lf 417827) (lf 417827)) (node (lf 123709085556937) (lf 91268860657676) (lf 123709085556937) (lf 123709085556937)) (lf 1720439936224313406) (lf 963877534855512118))) (node (node (node (lf 4764852231) (lf 1008918473160097808) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460773) (lf 138553498501216) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376054815) (lf 107764488110136) (lf 6376054815) (lf 6376054815)) (lf 3522875)) (node (node (lf 10604372106) (lf 1134992876326191132) (lf 10604372106) (lf 10604372106)) (node (lf 8389107741) (lf 16509747227) (lf 8389107741) (lf 8389107741)) (node (lf 7449927751) (lf 1153056755678101542) (lf 7449927751) (lf 7449927751)) (lf 3424633)) (node (node (lf 31337759301641) (lf 7527172388865490616350) (lf 31337759301641) (lf 31337759301641)) (node (lf 110514274869385) (lf 1130537662727225452) (lf 110514274869385) (lf 110514274869385)) (lf 8389566517) (lf 10469531676)) (node (node (lf 30239724216359) (lf 15033172012) (lf 30239724216359) (lf 30239724216359)) (node (lf 65426780905495) (lf 8781388846397831544844) (lf 65426780905495) (lf 65426780905495)) (lf 3547567) (lf 15033983072))) (node (node (node (lf 13745036271621) (lf 7895918115857467949080) (lf 13745036271621) (lf 13745036271621)) (node (lf 93696104703966975552176150) (lf 1130534357481406472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 141302345474257) (lf 14497136710) (lf 141302345474257) (lf 141302345474257)) (lf 3457353)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 12819292319) (lf 1130531060959739942) (lf 12819292319) (lf 12819292319)) (node (lf 13282128667113555558440) (lf 8707908145663846449220) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506559)) (node (node (lf 972878684850667656) (lf 123151745122344) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8560262142083443753096) (lf 107761266884616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 974903) (lf 13087522846)) (node (node (lf 57728185999397) (lf 963882476215304238) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709622509721) (lf 108861181181966) (lf 123709622509721) (lf 123709622509721)) (lf 3424537) (lf 810733698323546128))))))
set_option maxRecDepth 524288 in
private def p20012 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf62ec803c800f174400345c98b92001a2e9c5d3000d372e0328dca84d70c5c13541db8382076a0e7c4bf039d368e0328da28b6f16842db4d8183fe36022e7c3150b9d35962238d64841f071410741e9838607a20cdc187033506760c3819c8347061c0d141d9838207620eac1c103a9075e0e081d683cf070c0f34329862a0ca2197c315065d16d62d085b48b6716842d9433f862e0cfa118c1c70461074e0e081d2836306240d841b7831206da0d7c189035d16e62d085b89a630b7c698432b862a0caa193c315064d374e0e28dd29adb0c546b641eb804a12840f5413b827600926f4c3651acd36f62778d668cbb0d9418b83f11b791036232840c8c13182416186b50cb907b603581ec8c4f19843134dd583f23752141c28305a513b627685869b37366c27f4de78126002c06e4dbf84ea36fa145c1c3051613d40f44de5838607aa699c44f1a6507b60e181ec9bb31ab4349c6ed0d25078e0dd81e29bab06ec26d8dd89ba7141c6e94dc78376375410f8dc687df13641f74d618386358234fc41b0d3e1b843534d61851235820f6c4f503d9378e2a68ddd89ea161a365c5e70d9613fa373c1751bb90cf618b806d06791b3637386cc9bc306940a745e98dca17a26e4c4c71b91195637c86550585123e2478d1e9bbf05dc6eec04101290d9e18b84e906ce0cf26edc1c31ac10cb618a832c81230dbc0484dd984e2078a125c25504960b4a6ebc5050a2d1aa614282d28cef1aa433b4dd589be347a6e9c0a5041d37462a782d28d771b9c35d84908123131c281408f811e000404841ed851607b26b8c16d1ae1372618a8dc89b9f17d43074dcd8a9a161a6e4c04f1b91372e0dd84e503c537261b5832c9b8f19dc35481e09b8b05ec04d4dc184b604a2354c6a90c4919be21283a4894b1994372866f1a3d108e1d180be87df179c33086791a3d0fae1f783eb085d0fe6252856a87ef0fdc21183f88c2f01e430b4dbf861a018c1a383df1b7e370409c4dc389a2362a30fc3150c3d37062fd86749b7f138c1ef83368bcb1aa42f24d8582e236126dec4f300da0cfa6ddc03f0b15131626285029b0306e46c0422f8ad608bc24b45eb8db217aa19cc317067117ee36985fa84d701cc19e426984d60b1c1344db988c612126b0c0791ac130a601f8093002602fa0aacc6302c230a20a8c155002a05426dbcdb71b72312c0fe8c649b7308041018c409b6f2e145be81ff16f115d60e0804903a515be07d8122892f15d424b856e9a67006c05b8d329b6b11241e28db38b8212226d8c441016635f4289821b1b5f1bc4319c6d50c65076e26a81da9b5b028405d4beb81662faa6d5c0fb029d0cd618784ff0d8a1b9433783349b5302cc48746cb8cc21b2a0e7c1b9006608540e74da7814203722c7c0a101b1162e05080be891b162c24f858e8917123420e848a8cbf0b0c331865e8c971b8432541a1830e06826ccc0591b31369600b84ae9b47139468fc30f066933ae68f859919d5368611682d29b3f03842f04d9d8ac61574424461b8c361b9c2f14d9b81c21b126ccc30f066a022c6cbc66f0dca178237bc6f70df21a426cac0150036036a6c9c357069629ca6c8cb1904762ab26c7c3d31b1b1bbc34ac6e10d29362e18a836d008a0cb22a8c4af0b46154421746eb800e186437285c88bab1bac2ea86ad08d91b7e377859d0baf175c36f4323861a0c8a199c30f06653626372866e84e709cc4c94d878372073a6c2c0690129360e18684b706a20c8a6c0c23b097200dc0e840c581f60492060c0c10016031235cc2ff0d7135fe0c282f1025e06a26bec2dd0a2616b20d9c189036535ee6ac86108b6f11342db412b8b4216d42db854d099612ba093c127001a04aa04ec1c10086134c12c81d881370274004809a8b9f013c19445cd800e173c2e645bd8b7a35e669386aa8bff1b842ff4d778972073a6bac1c309d607aa6b9c04f025135c607d81528ca71b4c3294d6f849e097c16946d18dca1b426b6c4d500a20caa335c6a90cd535ae373861a9ad303f4169458d87e2163219dc3170675359e18b833c8c2f0c5c6b445df8c2e11bc2ef86b68c1b359c3064d6989ee0cf20f7c1c303dd359e37c86aa86830c5c1a04d57830e355a1dfc447077e0e9a6aac1871aa91b3e36c86ce9acb112422589108c8f177c3234d638b4216da333c6e70ccd358627b81ec8d371be434d4d5f8bea1ab2317c6ed0c5d357669686ac9ab71a6c37c86e88d431ad43504d598bae1a7a327c6a10d6a193a6a7c1871a9d355e2278d5585c606826a9c6430dc218126a7c4511a9d354633386e70d8d353e17581a09a9b157c16c85aa9a9732442cc8c629a93348c3794d478b76351669386e88c070b5c3014d43817206826a0c1c5038e0b4a69fc1f518a1180e222855f0b55176e2ed85f301dd17d637686028bbb17742fa46418dda190269ec319063610ba69dc3c907ad34e61e483e49a6f060c22281949a6b0b9c08e819e9a6706840ce82e7025109f6113827c9a6311142d546b9831204fc0d9461f89a20cb2070c6e50c3d037e06f801301c1172e2e586b9092118ee36a863a8c6f1be431b4d2f81f600920dac189036934b637686ea9a571be43064d298dfe185635a86149a4f1be437b4d2589221b1437286b89a47177430444738c061bb42f7419f830e067a1c0c381074911c6239841108e1) (ReplayFast.packedGroup 6 0x112c6f54cc98b0a16ea663c2f30afe16ea662c2270ca9330e089819889d713ac0f44cc18bae1bba350c6a10dfd32f626981d48bfb17d42fe4cbb809a074a659c12d0aee0a4a656c51317dd32ae26481d49953112c6aa4c4d83aa074c24980091bc90cee22581a080ef01dc19d4c4985f60ac41854c458be6184a621c4c91873010c0eb4c3580de34ba1d7c4b9005a178c2f08d6b01c21a940e883af05aa0824111c4db00ae0ebc0f1822705de174431c8222986701cc6de4c31801602946b781d8982f08cc0e84c138caa18b410d4c118092075a5efc30305a52f4626a8bd08a9f119c0da42318a9e08c25eec00903ad2f6e02684d304c20762194c04b06512f6626a8051065d2f5e10782d297ab00bc0464bd180a20cb25dcc02909ae03ac365c6cb01150fb61cc839b07d30fb41f4842e866b135c19a461f809e187a37cc25703b11b9626183228d87130c36146d389be00a40758d988d1b08b4149468b84e2264a33cc4e100ae03a410f808b1b3e078233bcde50926075a339c25303a5189e1918d5109fd17ae0338da680c3018413881e28bd313240eb45d989aa075a2e4c06902de024a284c04303a5141e6b5829b03a113b6035809289cb35ac0e8436780da0d9a271c11d05ce113c0cf44a5807612e427f86c70cce0c8c1c28dba875f136c0fd81e087530ea420f83ae891f35dc33a400380062fe20f6c50701e9079601a838d013d035631985d8813f0ef4346868b0cce3624247409189ea3792001c0030122311c04f81e501aa017c1a181ed18a2138c68f86710cce01ac6258c4906da05ec62186750d6a2ef20f2c00301aa310462585970b3231446f18c4e82a3142407ac0a3041d035e1c3865680072fe400180d58a82314a001c003013e30fc62580910686368c33c862700be30e46ea85e91881034e1c58d82813f024462483651889000e0488343188e01a407a86b51b62054402f809f000632bc2528bd08007024418e805f188e0c3c03486b51b620d0c0dd84e51b4619c433986790cce17ac3138bdb01a6172406a80d70006087c6c18bdf07162f742968be0813f027c656836d1951027e02f8331061e01a435a8343037613946d186710ce619e42f5862717b607941b68bd501a6027a0f2c67718221b920a8c15119560d94656415182a203d403481bb00ba07941b28cc30b922f5a0f2c05d037633142e48bd882a305441b286f882a333041af8cbc81eb0d0c0b8816f198a32b43728cb30b32136c02e85971992332c2768cc70d82087c66081e106be03843698cbc813f027c06a40d38cce01740dd81a5029e05446d580f504da079406985cd18262f5401c8bb8982719d40188c30982301a40b786b517b2027c06a81a5029e36ac07a8c1118652f6e03486b517b6027c06a81a5029e36ac07a8c35182300c42e94bf7850a054a5f9c0611ba917a61848c528b930c3404f8675006a19942f485c901aa03d46f046f986da32ea370c4d91b463624369c6c51a8519de6608cad17b2017404f80e71b4619dc339826d0bd605440d280d48ceb00d437c44ed8a9a13b2273c133066d0246048840b18911036212848887bf139c281409198923134370840d0da6024401f8dc717ee30340ac8c1102ee05ec6078ded1826303c1388bf301ee30440318da30cea17ec09c83df182e139c2628269182a08fc50c4c4d98921b843698091007e10346f7817b1b8e311402f8c39188230fc1388da309ca19e43138c4d03c937be01f8dc702f6311461c8c41189630fc6f6c27103f219da6f5c2e3033d32fe17e81ae8da7311c3698cbe9b97281409b89f09b8f01ac04b4dc189ce3732369c091007e1b4c263832c8123311c0488dc1197f1b8462283451885129601a86f909b21292376c06b09e102460488c4902ee05ec6e1826914323104612823f189d1b966598cc503f232b2370c06d067502463698c4902f6370c04884e7188231442ca8c4e8da7311c369806d0dc11b4e3768c468d870e34191448f891e0c8a206c40d197e00fc6e08c46881b01a437286c3197e01140068c470da605c40a7815305fe10340da46e5988e32fc022803f0dca370642b8db197f2039c5de46e580d21b926bbcd511a851b9619d86e519860d4465d4d4b89b2347a6a1c4b709fd19de6d186771b95313610f8531189932fe0348c4902e2025237cc38d1b051bb619d86e08dcb0d2c1a28cbe8dc3312c1a58c448db311940da46d78896067236ac447091113c62788de48da733041a28cbc8d8713a419f46c189be371a35fc2dd1b611af66a58c928d6b00fc04946b380ce024a353c1791b811a960dc8d76832b060c0ca41a7830a069a0d5c1850355198e2278d4283a306e40e841978306065a0ccc183033106460c181908327060c0c941ad830a06b20d4c185035107960dd81e4866f0c3c19b41e183760782328c6630ca1182e331860a8bef198c2fb46898d6a1aca330c6b50d11174e33085d28bcf19842f3403d8daa00f2343c6d50d0d19fe36a867e8c571b5431545f38daa17ca33ec6e10cf9190e37086428c7f1bb431f45d18dda1742341c6ed0d05195e37c865684571b4c115468f8db21a3a2e4c6e50b91152e36b854a89231b0c24846a38d82124232dc6bf0921196635e849088371a9c20d46578d46106a31fc6a508350b0e32c82c28bb3196c16145d18cae0b0a115c63f0455)) (q (ReplayFast.packedGroup 6 0x69c5204ef99df2290277fc6330c253bf649b8ec113753bee07681f7044116de6e78ec089d73b0c2758bfa8a3f147c2db4ef9935e077c5064ef7930a03444944ef582e606ca777ceef13993bce74a8d299a5206a2659ce95196606a2134c1c904d13bc62d68d491cf9382620e8e089dcf08247734eef9c0224da760c4611d8104ee09e813a9ddb230406888ea8bb7176c30945dd8bba18d2775c9370d762302774c9bb0d7623aa76dcedb13993b9e112865483570bd40d54dff8aba37fa75ac0d105ea3ad2772cbfd1c7a3152771cd491a613b8631986069dbf037c75e8bfc9dbb04846f74edb8d76240a76cc58f0012162a090c1b501423aea08cc119024200921d5c53b07553b5e0a381b287070e0c75d4ed58aba328a769c26504ce01340eb4ed1888211144874ecf82320092766cc89188e07d462b4ecb97f62fe40fa8c049d93067c76481a08bd301242f44ec9808e02fa763c1a1033e011c2c54ec583be2fea761cbf9180a08040fa8b6f1d6e2fea760c0d103553afe367861c9d7b281c06889709d7706cc0da806f01b90cbe025832e9d73006c0a94eb780d6079a74cc5131d313ad622f81aa834f034409781a69d5f0bfc16946bb888a39722acc5590d753a66059821a9d270b9c0cf4c31831a30c20f2c34503c9366e1a58d9a9d17136c7454e6788660f5a19ac34b0669123e1a8848e9a67002c6994e5f89a2397a6fbc0591d2537562268e669b8f11846ea4bf785ce37da361c2d71b8d00ce01986c2820304045fb44238096108a115c1bf045539ee16d8e7a9d2b11847574cc985e6332273ec2df1d311b9601d86e49c3b134c73e4ceb85ba387236cc2fd0db133a667585930b2e33a2331c1870cc508c612882308bb3134474a405180a21762717c2e51c5d396e2288e5a83b701440ed4eb385fa39aa713ce27042d39ee2218e7a9cf310e416b846d1abe39e2758c1a1029602fa757c2f90b7537d616f84450bea34b40ca8df51a613ab621e810d05be0652664c45d1991120e22383c30905397e193844f1cbd3aae21f8e5c857b110c15e4ea988b211b2753c1ab188a03c2752c45f026206a2751c4651d43171c2444e9f88da35e66bc85ba9d3b383c2dd4e9b827e0bfc1474e99888a065a74bc44f03410af605881968503010c718427f85020af413f423181fa08c274ac04f065d0e76266839c9b37019419a4d879b360782360c0650d81130e01d84c31b0d369600c8da49d033a043f6810d0ffd3a06089810f0fcd2c4e25b832295fb0d6c7404af1809238c253cc04d1c6129b60388e9494d32bc453c8a6903f229b2578cafd162607ec5784afd840607dc57e4e95831a062406c4dcb82d6024a3cec21f1b9624fa3a7c74f015e1e7230dc61b1b013a4e1a48d1e811f080c0af808e9d2307cc0454e8f89c20d440fa848e9d1b11840d54e8b896607ec27f4e89888a0b7c2d64bb986ae12e41008bb89d0f11847008d291afd1b4e1a686d29d0b09dc4d94c3386be30ca42ac855100602d44164e83816a209a1cec369073a0c9a19bc059066d3a06266839d0655273e10f89fc91af20b446b80b1139d36f61b08dbc8c1b116c3064e7f89ee01e46f24e7d84b2075273dc0b5032d39e621c8dc68297353c0238e4e828f051c0a580249cef11640c184390c7d39d618a8319074939ce28e8519095d159e2b38569095d349622c8cc71af211b2288c08301e51436288850d1a4939c617f8467029a06ca737c49f092615c2736c4391cb906c617f813f035d05062338141036139ae2338141036539a617f8149035d399e28f83ac9ccb10e472e8d5f08d9398e21c8e5d1cc3357c23746b78bee1ada72fc4d10c3e0cb405c81a28c1b06ac10ec60d08d9086610e82b90431397616d80af032d2e9667a8ba506923412692cd2509fd396e17585b49c37114470d4e4f88a2393a72cc11d04d139463218e369c6711447284def85ce38ca6bec4351bde35f2705c45f1c15395e2be8d389cab34b46cf4e53889634d2728c11d1c9f0bac0cf4e4d85d6353c1d085b69c97118c1ff84849c5f11247174e179c2e085a724c4f503d1391e21b8d4c9c8b082435f4e4385ca17146244e4185ca358a71fc2e105660c2a71ec07103cd38ee05a821a9c27384c3774e398c86091271bc2d503960a941244e3585ba0b6c4844e33823a066a718c4cf03ad37d60818df49c5f17146b14e2d80ea079a715c4cf03a918f630a863c9c53077c1104397872e105c2354e2785820912712c2e30615388e31a8d2303313886219846a9c3f134c26785b89c3b144c22085ae9c370bac6b14e19888235f270bc6430c61091e15e82469c2b118c24446478c8e1b8a709c69507ad37ee22e8dfa9c231bd46cf4e0f8d420f92663c459198d1bde1e4857d07ae1bdc2dd4e0d88be349c705c2f91bf5351e22f82f90afa351c6cf4e09884a0eaa703c6570d2a0e1e1c383d29c0b13341964e038dd2349c700c461198d37fe21e859d198216aa6fec60b0d3137ee2be85ba9bf31bbc2d54df7823a099a6fac55304cd09ee0ef827a9be7089c2bf81df04f6192c37e8cc6946b15f42bf8a349be3118c1ff84869bdf1bcc6f6c68908d5378e21e8d4c9bc3119435c4dd585f216ec69481aa9b8f042c0ca4dab8df634b46a64da3887a15742d54d9f8aba34c26bbcd450b5535be2ce85d70df934be34a83d29997) (q (ReplayFast.packedGroup 6 0x72413284c5844a0bdc32a42698552020c0b442618412085a0dcc16b0321047e081826881df2f045fe858f019700246d6407f922a13ac130811f05c2154c500807f019602bc16d82090b86147c2628eab0c6e181c30285f30c661a5407780ed0436085c2858e410862059404189a5071604341ed4165910e0bdc067c1f30441032e447843f021a170c28f89d901623cd44bf8607010617cc076407f85c208cc06380cf0196277c10480af05b60bf42e18eab0c0e181431985ff0d2a086c10b850b097e358c20e8431036e04b445781b9021a05941eb808300fe0c4c1e685ee940313ac13082fd023e154c44b89bb015e10fc0868eab0c0e18142f985ff0d2a3cec2338a01036e031c076808313092806096814d02ce0a844fa46eb85fa06d231ec22d148118260868e108bdf1bac0e844eb89d624522dbc2dd19d636bc74c44eb93be154c0c08a5e823f0b8408f84eb05fa15a62e1830a89d7098408f44c58c023aaa130c261098a15a417082f7041216842e1851f018213ac2db88c11dda243c4678ec10166184c2f9863b01da08840fb81f317662f4c5ee8c308b6f0bdc10482db015e3aac30086071a5618dc2f98633042e3b044948ebd044207cc07644eb81820bec2758903121e02cc5e0829f119d13ae17d80c105ee08240c182db015e2f042758eab0c0218dc1108c1d12b609bc32a44eb81a2256c14f8ef6898b09844758eab0c0234ac4a182f91e890f962c083c9026e0f92130c8dd05c2170c28f80c105c2170c28f89d9137624dc17a8ec10c1e17d4309863b0be602c44dd893705ea03444bf8efb178106367798ec103ba13aa0c0cee30d7505ae7708216827b3bf430a86ff1ddd047e0c082e10aa6047c0b582fd1d660c2c2a28541027a0634130813f0c110986063848d1c7a09844bf88cf132e26b405785851799098618585411b6e131403d8ef903be273448181af815e3c6a0c6ca0d11d63b8c774413d836206bc09e81e7140e26a47668ecb1476077c0738bbe82d70604170818d045a0bec13185ef018e0984304816b061615046db85b68c1308b479484f589ea0a4a130c94305f209822f7c18d05f606041708b710bde18242dbc2f7135e25fc46789290b6e1aea304c30b17f22ff42a081ff180917be2a98eed01a225dc7718eea89d718f411044c586163b9461f85411e2509d64f280af123508be5c98b8b03fe2e520c6c0df023e3af42758edb031a079c7248bfd04ea3c2a0c6cbaf17f6077c60d411f83020b840c682fd061615142a0853b023e08b40d8813f1d3601c4791411f815208bc6d6811f007e098c6db8225135e25fc4c288cf132e39f416f820905de060c304422f831203040da841d084a109c1d284d1009602ec051822f05a506360c082e1098a17bc1168263023e36b405d818d01460b4c75e8a948bdf060475e80a909d63b6c17785ef01da29a4005800901b22802534c0a909d63b6c17785ef01da36b405d80131403079c78181df183207f460645ef8bda34ac78085ef0bea17b46958ec11dd513ae4fa82f304c113160c082e105960bb417d8263023e36b475e82611db63c0c0ef84ea84c328344a18ee91b9e3a320c0c2e10392134c0eb805104c2093c0068009008601240c084c51d660c2c0be85330a8a150429d813f0752079c5008a69018e29b478889ae94db3c5c6328ee503f62df2534c9a91e2e2ff462a821f18cd280650689bb1e9e144c50044c5898a134c0eb800b00120364130800d0086060412781c905c22dc47a58a691bca12741078a6c94d33ca414881430a9a161c6e0849d041e3c845348a9715320b4a54bca6916e62a5c1694c1b92fe02bc4674b7383f207dc5b94b7192860be47a344c589a6075c005800901b2010c02481c903ce3c0c2628f4b1db6077c60c8c1b0a862dc27a7ca0d11d626ec77480af0c0e18cc10c4edb94823b6c4ad86011e9b0bdc60ecd2b1d812dc60ef8c1d04062dc27a5ceed01a225dc775893705be181c05782090c66085a60dcbb1183603ac5b844c593ea0bcc7a3418185f60bf40f3818102fa055c200856b093e13147818f499e2e2df462a81fb18c93d1e50689431dd218046958f459d7a3a327a1c169112d3d0612d8e4e9e7f10fc08681949e7b07d462a4efb857a02c415c8efa9e77225c4758a0b021a34ea79cc2a1132d3cde17e830a9de7118417c822d05223ca42bb812d1de53cd605881929e670b7c15e4f318afa371a69bc2df1a6d3cbe4fa89431d0e225a796c1df18b93b160688ec49e5715f451f4b9f868e2e7a794c22d051d3bc616f84451de13c9e0d9806f03693c9604986b50082066a791cda7035d3c862bb8ef71b8e24a278fc56b04c93c4646789ad1bea1bec78a4c3198620362781c9971dee24a42bf8dc6972f3c0c5cb4f0f9e1e1724034800b001a3c440a94f1d80ce036400586b289eb13d40388de494db29b454a82d284eb09d46044e1185be34dc3058e109e3739f423980ec9a53117c17c8cc9026e34a278ccf1903fa07dc61f4f1996f607c45bc4f179e2e07e40fb8b849e2f31641018b7a9e2b0bdc6fd4f1383fe3162126c24d05a53c462338eba9e1f06bc6f3c0671bcd3c360ff8c3e94db29b45494f0b80e201d45fa4f0985f60c2a783c29f18a93c1630980d10c760882781cb9103ea2eb2780cec112ed09e611082c104f1069e4598a0d12ee) (ReplayFast.packedGroup 6 0x12ac24c857097a70144715857507512e562ba8cbb03352e4e269856c971715742b18a2e96e729b45b984ae84b7002c12d4b858016002406d4b7b8086024a5b9cda5003e0362460c2d7087e330a0cec183030a230208dc44f023606725b8c29905ee37ca088c4671dad03560c1811101aa066254cc2f71d81154665e8e2b0b65067605c819c884b13cc2a84383884a0e0a54bc10f1a7529e6307863b84120b542e845ef85f217bc6fd44eb9c9e052c09442258c1e184c2e8863b044a13ac110470185ae1c0415e4a6d803a005c06c4a698b02167251cc01b002a0372500c2ef198908d611a824293eb089c12249859cd612324adc6e31a92378a48acd271bf50b0e71c82c28ba70c5418c85bf1ba9155e06f8bae8a9b155c2b08490846f13a425740d5847608dc06a821682230b5408842c18a9a39bc2c442358c860b0a088c6010c0e195431982c1046a085a082c1050222174a27ac1b1027e13d474d48dd89920762454cd2b05cd22066a28dfa8e03182c37a86028dc70b5c21f81130329048e02081228d4315740c046638bea065232fc00d002a024a328cf3d18c9192e0608bce834f0ba40d3830a8c7b15fc79545fd8026002405f45bf803e004405d458f88c20be40d442e785f23a3214ec2e7053909e613c804304c50a7608e829d1bdd1316054810303450ae632886e284f3098c13c81d6827b05240a2802480ff01fc156813c85172e145bd81f516f1096e00480dc8197032c6d3413d80fe0c2403f82b3027a0ba414b81a705720a2c26285fd0c9602bc2c7850b0b66096c5db810d115d131614583010a3e13142df88dd01622762262c29705722dac7878eb7177e3c745d780d114023bda145c51f0181069e7a08e5a827b0b840d3807f056604f417e828b0c7a107479381e7098a17f407580af01660c2462e8c8f0c96150c2278c9b03f62692262c1a7027a0bf403f82b3098918f614581a10c7a17f4057864b90ee020c467463d85fa13161848f0f17110a2e1848bce827b01fc159828b027a3cbc05780b3098a18f46ab8edb1d0e230201fc6b5007e004c05d41a781520a2c0d3807f05fa0c2409084670c23102464b45fd911e020c4bf428b80fe0acc7978f03098a24544ad857f03be0c24652828b18b916fe0578da8857323ac4dd8897130a020c0868eab0bfa3d0a09ec13d137509be2fa8e5c834f0acc03f411f8d420f8203fc07f0b86047a0b3c6110bfe059a0c6c2e7030e113c27186631a663b3c749407f94be063450389df023e150403f82090d7e0b740d38e7104de296a0d3c2f705ce0ae424681a7147e09be6d18d451e29069e17382b905fa09bc20e8d35034e22ba137cf27036a079c06385bf0b0a332462d8c6b15be1c04137865e8b7f079c1738a55135a138c7928a6c85730bf475984671e4e06d40f38f25018e29b44cb8887034f15fc0d3429d84f23044131418d823e0a7418185bf140e0bdc15c818d13c90ae617b811f06060ae40c6c209031a25c22dfcf2f098a25c47438a3a85730bdc1168937031a16bc21e855d05721ba42d545af88c20be46958d27196504f617b813c853b047c03f82e7023a138c6f78ed91d7a3b7c2a08c050b32165c6038c090a9a15ac2498279045a162213cc26309a6099a10cc2ff052107263418693072a10641e941b985ba086c6d785ae82cb08b4757411f80fe0b9c79b8a07023e114469a851f13be0c2c70d82fb02ca22044b5895b01660a845e08539125230a45788db682cb0bec17b8e1b0a16396c06881650a72393c6a78bdb1db23b0c79c8bfc82cb034410488a91d8202cc30786130c5e17cc31d821902ca03b20d3c2a11bfd047e03f81b914d222bc08f807f05ce3cdc185892912860b2c17d8ed312b6124c0ef829d03d231520b1c2dd1b45047e03f82e70616058c068807f05ce3cdc17b811f041206e453488af05960bec1328ec1034e072430786130c220b74317863b0c9609e410b8a390a4702a46ab416380fe06e453488af08c201fc17389850106058c18542798166144c10c416385960bec13389f5020604bc6bf829d0c2217fc0b1411f80fe06e4534888f13760b9c79b893705ea034477e86130c2218ec325811f05ea25fc13c89cd045a099453c8266823f01fc1738f37037229a444789bb126e0bd477e86150dfe184432586130c761184068807f05ce047c4bf80a9010609e475389cd076208b41328ed300a213241d4854713b2148c1c7838d0b7e33842cb8cfe94d32fdc1658e3e837301fc1738f3712e2281c03f81b905ce3cdc78480d105ee3b0478186130c2218ec3258279147528e64d28a3904f304bc0ef829d04f106e60dc88ae819f03b410b863b019d28060ef895a831b03440c6491581a20bdc60e8f030bda020c07641a792ee069c77c8f04823f0bdc49b897f01a23bf4041811e913f08242db463d94723a1c4b544c5913e220413ac57f01a2371a0dcc2e7023a37bc71f82cb04c6134c608411f988a03b203fc915030609d4174807f140e277c16d80af0412047c26281b88bdf1bfc30a8ea48b1f0b6c05782091d563b8410d44eb83ba0a4213ac915140e0b840c1807f09d6279413a82db041206e4112811f0c7a279410482ef0ca9047e16d86010c5a064408f821683730b6c13282670392040c0dc44eb940e0b840c1807f05be277c05782090d7618043038633042e)))) (q (q (ReplayFast.packedGroup 6 0xc3c13885a50b4616840e08ad7097a0e2c2828a430f9a294c3e8837706f612bc26986f9066619c43338323007215645568a8f0bfa05dc5bd43338a0a12f426f830f0002347c199866500c6117436885cb0a52160c1e782f71d391be6282838b097a137c18780350cca19a46c486d10b961a3c19985290b060eee1dd82f7086e3342280ca8d071a1f42264c4c904e216942d181c10a020e2c1c686f915e22372280ca430fa21402542c5a50b42133c2904a7580be352a4cac0d31aa213646a145018a0212ba01ac0351d79237629b8a908df3304454646538b322c421efce8d0ca60f7c2a286f88c47362431146f98b322c722cdc59b198234c2329c53115b9188e26c8df680570164015816101190f7e2a2825907be095c65d45e98086095c0ba85978cbe04a2298c4d31d850f7e5b38b2f07a22aba1d6c04d0df109c61a1827107be0eb46b685310b2e14fc5b145978b2e0d341a48b208b2f29d41a28a708a6309c41a183ad1ada165c1ef8a73163e0d4c598853f16710eb602883df085610b4210853d0bd20eb2215c42d08420e9c57883a487bf0f7c56a43fb8b262a0a1efc59704e22b2c1a78a668557364c53a834f166109c62cb834300862da415588dd03b60f7c59a8b33013601ac0348ab515ee0b34167817b04e22c321efc5970556076c02188dd16d201a403583df068e2b521efc343059a0b3c5928af515662ccc6e2827116150aae1668b6900ce109c03481b700d6165c1a182cf08560aac31180510ca613241ef8531052a0fec4ca8345153a2be455b879d167d26561668427036e2bd454d8ab30f3a2ca2329cea71509188e15585971872132426a8ea716690aae1a1809b0b2e0aac31185431669188e5b480690b2e2ad40358af7059a0b3c1388b0d02f63a42138c29703f209c4147899485572da40ac823300d201ac74683471da20a5c32982ab05920b3c55c86231565194e16482cf15f62bd4311c1771d810aae13881f917e6188c32982aa9da30b241678e9102f605dc5858ec19b86099a748c59706862f445994e8d8a862b525b4c0430686025a59dcb35150b2c941a28b3a8b2f0d0c2cb8ca71d19165e54282370b2e01445924597950a0d5c75c8e9116d2165c2c98ec104b22d042a28b6696d3109c18b81c10842169421682d109aa10945a1854516d13ae62d18b2316563b445964b2b8b2e164c585825916553a365428e8d14e12a1675c835506860d446538a750a8a2a1275cc2371d7229ec1a18ca6846f070426482368b1b168c279858c82bf01540af8bd49db72b742cc8ac29d973b2c5884d6786fe359a6e0c02f01a51b362d285a3062e37022acc6cd0ab214526eec3f50b463772583cafb04b22c1476b8593160d3b5e2d18ed09da709645404ed189e60fc42c34e9f8b2632725c9c5a51d3d09662d185a104b22e4a11bc5a50b460c5c11b4ecf8092162a766c5a5085a0b442138421165a2c7c18b84249d9716645a54ec38b4616842b54ec18b42164c6188b18805300a4075808a9d7b0e441914eb986a62cec2a28b589d1b0d0c5e84bd586aa2f524f9c57d13e52d8e597834915091efe2be87be96373a3458d859916c53a362cb8e8c961f165c5874eaf8b2e2c2a03bc3f300ed3a9e753834b06a22c7a753cb31068e2c82599cb33068e2c8a74fc4ef0a553a462d285a303820c5426a84ae9d1b164c58c438985ca0e22633c06b18cd36a6171819a80030d141c584bd1a3e000419145178a0a085428b4d8789b6361a686c28b040207ec61f4cfd88ca0bf40d94bab9a1a2eac1a48cfc98ab00b47484b7d988231540f98b7c9af311646bc45b385c236a418545a985ca16ca088c2fd02210e262e285b48577157422083c908ae388435586ad0d2634b41e985ab0b520aec1c4865689d30b942e1851e867313a419c4e7d88ae11b2709cde30aca384a1f3c57d07cd39ae17b8cd087cb117c1f241ad85e206b2724c2e31e6d390621b8ed0844707ec11143af83f60eba713c2d51c4d1bde22e86f6813f0d1404f45bd88b216f42364ba9973a0d445d44e119a5a37fe16e85aa9be70b6c0cb41eb838607aa6f6c55d0ecd30360688c0c9a93352470c41ab81a206aa6eac013001202ea6e0c4f7095d0e8e1ab881e865f0e8c1974d33973a34cc5d44daf9bda1bfa6bccd7908dd36a616582c504c9369600d800d017d35fe1db83b91209342e1aa8cf282cb06240b247198e320ecc3894cff99fe33ec1a48d0a9a670d1c5d04cff869e0d546784c07980e2032675c4511a9e028475843f989960fe4290449f9da6127c2b54ce19aba16aa2b3c4351a490ba617485670b71334622c8e9e998b113c1d24cc3901a1fdc73d8812996b02c445a4cb39912322c2cc8c60995f10dc21c8435122119463288c40865f13341974c6597fa31840738bc0970331946578bc301ca2e02657c0e701d22daa653c06d18cf010c04b4c6598022ebc0758b6e843b116c10e81a8973302cc05788ba971f204c05a87f6845f2e3c6328b9903ea08041174c65971e080c0fc822e97332e340fd8ca6971f2e3c5cc81f103fa08ba5ccccd103e62e625c7ccb5195e07dc5c74c4580de01c47944a478772291a618c49f092615aa60dc1c1038e306a60ec4fd0b3d306e256849b1e3d303617a860c980f386440c427b85de09ea5fbc0131d712f7616e8dfe835b117c09b81ac8ae3) (ReplayFast.packedGroup 6 0x153a1a2c465085d0b4600880190686025c16843319bb20f52168c315062e0cc41688cff0a7e2eaa198c2d1066214fc1a243bd8ac61ef21a2c317062a34ca19ec74d01621e92198c317062a2eaa168c317062a0b445ce8ba1068a2e8a168c317062a0b441a6835319e10b4618b831519e60d2468142839e7e0b6c3d641f783ee169c24c84ab0ad63b520fbc0950b4e0a0c191833d06320c5418d81f70ec2112c217846306621f6c2be8c7883ef07dc1de82d10f8e0c5c18a854106ed0ef618c83150f8e1d841de850b071633143e843bd862e0c6418a831b0ec2112c217847708c60ddc19887db0a6e15f464e433d8b4e1264255856b0aba2b72191c3c503ee1f1a141c187093212ac6f6856b15b507de18b81f6812b0c5c141809503ef0c8c19e81f715a22b241a282d0867b0c5c5658347068a10b456a41f7867a0c8c18c831b077a07dc23b847d085d07de18b842b085a07da1dec319063611e423f842e867b0fec1688c9686470c545638c7b158a0cf4639409585060d0c18b8315084a10b41918c6f18ea0d3c5bf8c73077a11c43568d2d1a6202540bd859918bd025600c801101290c8e21283230d5a11c41de442d8a82150c647442b868a31fa212c283084a15041fd4425862e0c542128c6f069631d2212c34506a232021fdc317062a31ec1a28c8487e30d545cf43df9a9239ea1e7c6ad08e10a1e0de81bf0ba10a0e14187df050e0f3c168c2d1159a2b3c19e8c8e879f12ac2d384990ad60e262ae8c9285070a1c238828306461ab2141c28705061f7c1c4847085070f3c141831508f211fc5638ac51a790f3e18a8c70866312842558586850f0a1c198433d88fa11dc69e43318b4e1264255856b062a157463b428786621f1c19186ad050e0f3c304833d08021ce219ec445077a0cf42364287879e0ec420182870c121cd21e7c3b1062e0c541bb84ab0b4e12642b5855d0a8234821dec95b07790a1e2238286877b1c8403f87b886670ccc1c4ce550d590cf622b87da866711142364331871a0e2c77843238bea34b469b83d11a610b462408ae5090211d423d8ae71a790a1e18c83151cea0e9c28580a91de10a0e18a8c7a84ef0a1c141427180d61b9a029c05301d20d5c045426d81c2362427381e284b312e427f42379bc2261201ac4bd006907de6488c87069631fa0f2c449071102662a28ae680a3014413881c106660ec4215809900f6132411b81e503ee13dc03c86cd0962134c278861706820dfc1f8840104b23ae41c58dc10cd21a3c4d183bd0106229212ccb2516aa2d4c5ab830d005e0e2c191850509ba152433587cd0d4507de0f284c9046e026403d8333076210ac138826d164a2bfc01784bd071606ec02b83230cca19b42f38277011607dc58a825916aa0cf45a9833109c20b4219ec53316b10cc654f8aff139e2d4a168cb25097a0c341d8807317262d4c28285cb0a922d5c2798ed71acd09de264823701320ccc1d8842b01d203ac54f8ecf151509b61368eb9099109b619981e5099202641388dc10cce1b1c745826d04062c1c579426d84e202640f283331b82199c3638e8b1a86135c5848533160507962648237062e0ccc2d285a3038209b40f28b2716a20e34546804904ee2d6c27784af09a62d7c0e983d10b322aac12b8b1684ef0794264823716a2070413b8b010d9a134c5af8b4700f213dc1a083f11d3d09de0f2833304da2c9c1c68a8d099208dc5a88099005e0ec4215827103f619e47678aa084db0ccc1d8842b04da2a14593426d899208dc19983b108560fec04c802f00f6132411b8333076209dc1bf8d830cca03840f282d1099202641988b0109b6015c0f1826d0afe163464e43318992070436684d307bd0b46264809906660ec42158203150a2c5c12c83de84ef132411b809906660ec4215827113322a145a881fb0c2e2c0204cc099066208dc6218a7281330cc45658333076210ac19e848f01322a1453e41e586660ec40f24099866207041e780990a620c5c2d2842d05a2109c21081c1168e2d2c2678593084a2d3204cc04306660ec42158271059a0b3c1b2865d0132137c6c28ddb071a2ac45188ac104ee2b8a26fcad715e22a22247c33d06660ec421583fb950a2d4219ec33d07f62b54563806d00860b34167848f1bb602642788b48813301b41b2865d013236140bd8292891f2b64199838b158207042d185a5062e13bc25784d306660ec421582710b42123c0fc8999134e0d942ae8b4a891f01b4021848f06ca02640bd8ac2891f14cc5a743fb867a0c5c2d285a3038229ec53f84ef095e134c540859315063b5c53b433d8666141419e8a7b14e212cc26b838b07f6298424786750cca19a4367851509be39fc53544df94e20c340dd81f90b9629bc2aa8ed287f70ccc538838b076210ac6088ecf0926134c5318a8114ee0fec1a08079139e29aa1fdc3f107f50cf661c8493067a0d945918c3909a6137c1b28b4b07a22aa42f4865289bf010c0eb806d092637a45a2406980d2372a264c33115950f7e5af85931dae32721b1c363194d0f3e59384cf16563b32198c33106670f7c5674331866214cc57341e588562a1202fc05f01ce0792198cad907be10ac54283df08562b1c19884c904e20ccc2498c1109be2a341c683ce89bf2b1c1ef842b066209c41c583cf948630e41bd433389be2b1c1ef842b0662)) (q (ReplayFast.packedGroup 6 0x246573831705222b4c30b80910a8a0aaa048c2cd059e01ac048817101350e8602882c9059e01ac6ef826314322b0c55d823b15450e261e48379887a384a048c0910526079a1bbc05115750dd6028837706ea2baa1bbc05103fe07e4574437583fe07d457943498a822b5211fc05116322bbc0f88b04847b014411e8aeb15de08fc552423d9b2208f41208aa6868b25b416e8930867b0a3c345432380ae315202ec21f00ba361a148c29115a90c662d185a109a215aa18bc30915cd0c567538b3a8523150457342838afe264a139c2cd059e15dc148827284df158c2ae8a1e832704340c941f7845a16ba0f5c6950d09066e2ae843d0ded057677a8f3682030bec08040e398b6327c10f8c08818711641a2401f9b5e331a008c01f0ec2004439c80c30d5a17d407181570e19038e07187df0872030c35685f51cba1ea2061c0c30762038c23887de82af0b6c79f4101855a1a3200fc4df02ae0044071848f0186057400f810082bb1264255856b07121f2a00fc2fd05c6030c00f83c11d92107475d415781c60b8c00880c3003e103c1e08ec9083a055c06181018a8a066a07bcb9703e6080466e402382020b4a00cc26f0d590046008849903ae030c00c815d09ba008c1de80958a8a328a011c2b31cb100663b080e30fbe030c1d8801908b203da00cc0950b7e008c00c8011003e0b942e185d303d6312414181f7067a2f3a141c70f1e5a1c420fbc0af179d02562df87870e121d1c0578095179e170c3cd419b8942129c255849916e6179c605415d85c6030c008801f1a9e114471980bf074215c42dc40f78872025473084f28187038c3ef8315018603dc2df84590752142c18c83a7086213a40cd87a882af0bf475d40f781ee055c06184e906320c5422782e3198a34d40cf83bd093212ac2b98317062a328c649853702ee0dea0abc7a90186038c3ef8319062a055c1d383a90862113c226850b08b211b435685f51a5a05743b382830e7d066e0cd846d1cca1ab43b38d2d02b9055e07187df018613a418c83150022007c05d8cc50a16055c277845503ee1f8a168c5f50d5a3aa20aec5ad1d120b743a640f782ba1f1c0618011062a007c05d83a90e3e038c3ef801900220ee404b80f682bb030c0ae87c683371c340fb872482bb0c6418a8cc505c6113c16880e30fbe00640cf8ddf01ee0ee438f40f7862e0c540ae85370691030e07187df018614c406184a10932140c06184a70932008c00c8011003e03dc29084df1c6202fc04b81eb188e05743c784770aa903de07b80c3062e0c546838cf71a260d1c3e187a10022007c05f8beb0e2503de07b85cb0a16066c2e18546833703dc061801900220c8c04b815c81ef030c25084990a05030e21284a1062e006400884ab062a030c17285c303360ddc1bd8093189205ec0bb81710b1203da0cdc53903350cf619e870c83371094008849903ae311c06185c30686172c18b8019003e16a42b88d7501ba066c1ba8d091a32336c60f85010d81066e00c80c30b860b94212831700220c541bc809305663cdc00f801901ba179c60f40c3884a129c24c80190a420f3c06183751886311c0cd85411aea345c66d8ce703e2153a0cdc0190022024c2508499062e12ac2e482b1056616242b683f7077a0fc468d40c38b96129c24c85210022007c0cd80c3084a008c00c84ab0a8e0c240f585830ad6344c68a859919c90f3e0cd80e30fbe0c5c18a837b0a820f3a0cdc0e30fbe109424c83170032004418a84df03360dec0eb8c47085a14062a08d7508f72e9c0f98cda8337004400f80bf05c6109418b8019062a024c0cd817706ee1504688442d88b211ea212c0e30fbe14fc38f43238f861e8428987ca82af109c0ab84210a8a10b20abc5a108420c5418c8157074a142c07187df0fc61ea418dc45903ef10dc16e81ef8baa16b20abc5a1094e12640088315003e148405f8157164e140459e41578b421f8c3e885130f51038e07185c503ed038e212832308c607dc0f280e302ae0ab42b84157894212ac2c383f11949038e191846303ee0b9418d84a109560c2c17d859107e2008c00c8157094207bc00f80e30b9630f464f8c090f3a316a191c3230911179e3bf87b701a21c7a2e5c4a7094214aa2d2cd451c31160e008849903ae311c18a854f0aaa08543d2839119ae07d467a455597c607d45f4454f8f261e6c28987868a7f0edc3e845318e320edc1dc87c2869333e46848349174d0ef62ae83bc88f71e1c3c98d7d0f350fc62bf87be879f0f3c23d415d862e0c540ae8ba5068e0d3c5cd415d862e0c5467783f11a0903de18b831518fa30ec6308c8918e2323461380f702ba36fa247c343091d13ce3928e6d0f5913be0c3844f1a79139e156830a89c334ac0d544df89d21144175801f1d61137624c84ab0ad5134e21f84c98ac634ea25ec45105d612c628f8eb0895f1b8c6fe83d6891f103c168447f85d6068a133c2e104cd11f614f81df19a5099e11682ad04cd11ee3ad8767094e12640088315003e030c290874d1c32144c3798d0117de1a241c6847088f308b415682fb051d0f3e04a87d7094e12640088315003e030c29087ad016a39ec5f38bef0bea0e2c1e744778eaa1f0c05a87a0885b2b9c5728d3c88571ab46968de2868b0edc237431b8892168418c831b03120d12212c44903ef07dc3f143fb85fa) (q (ReplayFast.packedGroup 6 0x31c56f802d06ae3a2c36386c51ad6038435281d1042608441118d9b190601cc6d34065818e2b7c0328b8700ae0d5c0758bb903dd019612781f51906019425c8335193e14cc652435f9b86097e2cc8ca0849f01140fa8c3306be327c1c78e0519390016002855d1942387465e825f049e31ac13c8203170d00165ed8cbb1942095c2cc8c6a80030e2c28284d706a212dc18683bb0002034c3728671000a00e46288559185a10b65ed8ca08777141433286690da21b3c34785290776145220cc5451949101e0088c2c87e30ac424643e9885e0fa423a8406871f0e3c25f81cf1d7e145a1f3c45d07cd064e21f81928697044c269415f8406057a15ec4b31bad01a60208068838f0d2c53a41c580a22bba06ac2db01a9054e16e8e98817b11c470686aa802f005c38e40939a7e316a00bc0170b42003c0e281c7003a0b940a984e914da106405e8093150e2ebc16983f106020ef43cb8789057a1da2214c1c303822ef45df8baf178e2f2410f81f50f11106627482e508a23b2215ec3b7085908ee3a880af0f3d036629c85411c3502fe16b82bc802f0074224801705d617042584093883208ea00bc5c1089a11242d0800f002e007417284e91c5e07940a9853d01b2122424584291a820c043ae8b810832024c0bb80be88e70c045fe4153831216840a9444d801e007405d442d953203442ed4425838607140e38abf18ba2b045ef4419815e02c43d143f18f661ddc0688714879f14ac2a343a79aba39f21b9c3fd09150d2609683e2851f116c21b846c832302bc0c8428b88a211fa10cc3510c4d054e17e82e51a8100860e180170042071c0a7821902a5098e686828b18b207cc625423b8e9202cc3ab40e78ef603443da40bf94da126c00784ad038e070400e82630ada393c05d8bbd17822ebc5db823b0ede03443d74095812a322a04bc097038a071c1e780bf15122a1c17d82d305ca0b841d340bf86e6003c00e80bb017e2b0c0c380e6817f0dcc007801d017602fc22781870386003c0e381c105f60b8c1858deb051e35040348abb15820244533834303c60d221e7c373012e070c00781c7038200741de80bb017e061c22782fb05c637ac1478d4100d23c6456143bd838607045de8bbf03e22f021d3c78b0f32126c256856d0abe2f2a1b9c0970936070c00781c5002e12b40e381c1003a0dcc05d818705f60b8c15882ad05a6024c2d08abb1582299c2b681f315ba1e2c2af879886e72a245438372812f025c3d380b307520b8c1d343af82622fd21d3c0a907523a5c3c840db8aba158c3dd4097812e036a073c2fb05c6350206dc7a70946070c25681c7075e39c417f80e701b60e9a073c1c3001e005c0e381c101cd0ebe3d383af05620e9e059800f002e024c17d8305074e020c5338a651a810e9e05483a71aae1cc21b9c2fb052b0c146a040e796fa3a6c04940db827e161c14a40978386003c00b81c703820a5c78c80931d36003c00b81c103863c6404b80a9003a0ef400780170382070c78c8097003a07c40ff8c5906e6315c07380db17f50ef661f81f918960dcc62380db1b610ebe05481c3001e005c0e0801d0ca22df404b837301b631921d4c785015e1d121d3c727015e1cb21d0c57f10a10e1e03f885880470bf42328f2719fa1b640c485a105ca38bc2e2830b1ba6008a13ec13705361604178827c86eb10f431f433d872a10641ea43198262087218bc5630ded0c566f18d5d1c410ba61c38656859b0b8c225833b059a067a167c45704c90b3667e80110db10b2622c8433035317546f1416782ce06a2155c43f022612ba144c2891d6d0046050804700210a4601b84ff0d8e043c2724273991a30240748b86832f03b4239819683b70ea40ed8c4684cb10cc236423d89820c3426181d10ab61432008c011186904460088110846f004417441198022046209ec011027904ee008813a831b00440c641478022051a0fec0111ce504ae008812a804b004401241e389b6015c0fe802d046e078c11e82a1011908f625c85070bc508de02b84b903fa00b431086251ad617940e882a7011907be02b83af0645056e0748d9881232b9c18b829115a602440ad854503de01dc0f782cd059e0a3c2c68237063208f45a18351165908f611e8351161d08f618c8eae846f07bc16682cf051e163458d41ef859e0aac27c83151b8601141668d85051e2c6c2d185890926362a0dac43708b2334423682b719c1056e0ad8317052202441ba8427059a0b3c5608ac3036a07bc49186ff05f2118430a81a9025a0cf20f7c317052202441ba815b084e0b345608ac3036a09cc74a892282b70c5c148809106ea01442d0815b134207bc4cf84371582299c55d8ac300ae12e41398e6b1b0d07be18b829101220dd40638ad3084e0b345608ac304e6371c5718923046e06cc1fa840a82e310dc22c81ee82b7019c18b829101220dd45698ddf00a20b3c164826315762b0c551823b13110246048831715a60e8418b817101222b9c1488ad304ca08f40ad8ddd1635056e02882cf0592098c0be8ab11136299c0ad8aa284cb014416782c904c6185c27c85a30b4215142b68319077905c60488ae7062e0a44569861709f201442d182c90b420b3c1d3817104ca187c2a2856b077b132c6db805115962aec5338ac7159e2b5c0168994874f01ac6ef4171862e0a442d084971db5) (ReplayFast.packedGroup 6 0x1b1c36486670bca2c4c33a808b070a2f340328272806b07bc015807918f200046a18c98806707bc64c8027170e00ac63c802f0066320c02c8001006a02340ac84d9006e0df425b84ff0d8a362419b83dd00ba102201ac1ef193200cc641802b004e31e45c386230bc100ce01b8361192900b602a834107e630f2013c001005631e40f78c99096e001464e8419191a0e2c01684ff04321b140138039007603846168c510a1201a412b8c3d18d632545f9817709da316a016c1ef1932136c26b802d18b5001629d8ca48003000464e800500662e1a002c00518b607bc64c8ae115c6080c1008c6b011e3142019c001193a001462d803703de32640158c7900d600d462881ff18d632541b2837102f6320c64686b5179a00cc3328d891a960a240318c3c806b0004025400583de32640fd81f5170e0a046284001806e00ac63c81ef1932000462d81fb03ea07e45c38c5118d63254021809d02f60d941b886b31942320c6468c0900be2f342ba83d104ae30b2000c037005631e40f78c99000a31441008b87192a1bb41b28371193e320c0008c8c800b00ac63c81ef193212dc06984f1193e141433b8049179a00d41c886690d9e001428a40d383de32645708ae3002600240358b87040631ac33981d7092612540f4820f04ed023e2678e3103aa002c00482531bca1274107827703cd01960158c7903de326425b806f1d9e162c5ea8c51008e0a446164037883200da027c1ef009e326201bc0371949013e26d8222806f00dc5c3802b18f207bc64c802f00ca199c5898c8d071a2f340698c9d011e0e1425b80fb193e135c27f86c90bca014c604804f1d9e3142027cd6b005631e40f78c99096e07442b18ca10b62013a047c1ef011e326207dc02b18f200dc5c3802f00ca199c0f78c99191a034c2968c9c811f08045788c5080cb00dc5c381ef193200ac63c867100ca07ec27d8c5b0c2e37dc641406f80ae015462d8d611879019665286c7005631e40f78c99096e13fc26b8533193d01762408ca4809f199c372838507f100de4cd81ef193200dc62881ff009d00de01b8c6718b500de0f78c99006e07e4027cc6b1b8a3252025c281193900de01b8c510096329c641404b805631e40f786e1193100de0f78c9909b600ac63c81f5006e1b1c6a1403783de32640fa802b18f200ec6b586a5096e07443338b1309b606ec03d830d0096327401b80d30a1a0e44289823d079608a42a585f701e6216a025c1ef193207d426d802b18f212dc297853d193e3234747805d179a12946044037870a07bc64c802b18f232740698391191a2f342a28e1b018100b63768c9e805700ac0258037005a2e1c1b68c94805b00ac016804b9932372464a402d806e03ec0258c8d005a2f64628404b8096316c0378c83006e0d0c03d802b064a0194646802d18a2013c1d6807100ea31ac6048273187a071c6cb808e805b012c62d806f19061364100802d02b63024038804e80cb03ec01b404b806e012c19280ff005601941d68c5080cb01942f286c903f6136c01b834304b1012e0fd8037192a0d741b48bd9190632340258c5080cb00dc1a1807b024a314419180fb191a0194139412581fe078401540ff806e0d0c0158c6b03c631442cc842c81f70da464a404f8056013c07d82010cee314207dc0fb09e2327a07dc06f1906325402c803706d2323419a86d309662f341978c9c80df00dc1ae8c94806f00ac30f8ca10b3207746358213170e01bc62d8037069e084201bc06f18b6070c01b802b0c3e328402780fb192a173c1968e050926125420784470aba158c4d08237131101be015806f01f705e464a406f992a01bc1098b870056013c5708ae30b9e0cb424980fb069e0d5c6418c8d07da0cfa07dc02b009e381464e85cf04262e1c02b84db006e2b845718883042a04941cf8399073603fc5e683e9039e320c30c826d01f630f210acb8700ae136c01680370056187c65084b5191a0194127406f84262e1c01b802b002a01bc6418073024a323413983a2824b013c6b985cf024a09541cf839b034101be00a805709b600b401b802b0c3e328425a834f1106012c6468215181201bc61e826d0c32305c6b942158d8214d464f404b89b600b40254213805605d404d4037805600dc63581e118a208040fa8b8704e2316a0f0c4d5075900ae0f78c9901c631ac0f0802b006f07fc0ee402b81c631ac0f78c9904be078401b8c8301c631ac64a81ef193230b46e18b8717a20d3c015861b18a1078601b8c8301c631ac64a81ef193230b41a1836d170e080c02c83ef005500de64a835d006e07765e88c5080ef01dc61e4037992a038c63581ef193200dc1af8b86806f01e40718c6b03de32640ee8c5b006e078a0eecc9506ba185a03cc1ef1932136403c8c8281c70c24652404b80ca056c6044037868607bc64c81f503ba325402b834f06ae320c6468037001600240258dbd179a084c30c80e103c203740714213992a073c1ce8c9c806f2bf464e8037042a2f341cf8328806f2bf464e81ef193207d4616803703ba1a9430c861d01c21b3c0f08535193e038c15e8213070a124c195424f84e61b2a03cc4db09ae316c64f807909e10116022832c8447185c62d421386b609aa108c6171905056e1a6815a83df1504652406580ca2f340f785eb170d07be0328bcd0142108c64e81f50972))))) (q (q (q (ReplayFast.packedGroup 6 0x40c04986910d36147c03c87d281c303842e280db00ee1f9409580bf022101de03b82bf01cd03861d881690912119422a848b01b60014071840b02f603840c1807681c303843a1417b861a0c4c1878deb05c6040c62483d50d221a6c0a383e1030a16143b9416981b61124225816902e71d8c09587e482d3112c0b48076828f0c4c188845d0cad034e0698782824b0a9c2ce41118ec601843c0407786260c3c188845d00ed038e3ec80db81c6036c0bd83ff061a0c4c381843f021a0f5434c860b02ae1c2a071c0e30762118c3af844b1d41038e06d80e30e0a0c341898311089632a46f580a9020610ec07fc39503d60f52071c0db01c61c5c22581ba81c71c1406dc17b07fe0c3408881c101c6036c39981250cf61a4c06187d5028e35940f287591bd6154c081809281b70704186831301fe10ec0b9869707aa040c66581c301b6051a0e1c0c30ec905ce07181c102f60ffc18683110cfe1a1c0928395015202c4654872881c70704088817b07fe001418683110f821cbc21d80ff0f92038c06187530d2e05cc65440ff88760c3418983111c5e0794285855301fd070600287c502220ed43e741bb88c6171c0c6c3c309110446088812b0222051c34c860b02f60ffc274873d02ae1eaa0a3c43f02f60ffc186831307aa0f4c086855303ca1cf2061c30d0626030a088c75f088e118c0c68147088e37ac0818ca9015205ec1ff8005061a06ec049855303ca1f24088873c837705ec1ff80050d2e19fc0dd85c50f92049439e41bb888e118c2448e4d0fc1051e2238deb020605ec1ff830d062610f41ea86970cfe06ec0a381250e6d06ee231818d87623a820bdc5c7192d05ce34380a9072905a60c1875e82c3111c1e1848482bf19fc092413b889204ea0adc5651b1d051e00287c4827b158c649413b8b82121a092c30d061e02141ac411f891a0002088c085061a0c3c07983590cfa17c207fc39303d60f4a07dc5630555039e189830f0afa37ec22e811e800b0444073800501fe1c8a071c445061a0c4c07140db888a0c34189855d07a500161e280db01f603fc3c1806119fa1d940968183087e0494189830f0622111c00287e508ba1a7c1f3412581f603fc06d878300c21d9409287d481ff04ac07f40e38aba038c756412b888a0c341898d9f0aba363a092c0b10233171c325411181b61df207fc0db0efa01843af40fb81b61df4073c5c505ca112417e8cfd08ca0c2c243817307fa008a06dc0e701b60f142e0848a8177117c0c2831306220dd405d40f7878a001205dc69d0175039e3f080bf830a118405f40e39a5e1812070c18508be0c4c187831100ef18fc03b40db87fa100c06d80d30e7502fe21e80be81a7117c189830f0afa034c1f040db87fa1f6422f80bb01a7356437e8e0a8187157421e83d2817f0c3418983110aba34bc20d40bb86260c3c09883e280ef1a7403b409d81060a8c0b4409785c23682049c3d908260f6a048c4710d6e1442047ca4714b101a60348d5f017d02361778e288117110406140798826104403bc57d07c101ce6f183790de61054344826480df10dc6d58cc680db169c119855f092e31a2035c45908dd01a621a80c280cb0bac6754063870e2872008c011021e044c437401191e2043444d400f801e0042030c00f0599017e007811080bb003c08c4059801e04f202bc00f02750156007818c80a7003c0a3404f801e07f2025c00f025500960078024808737442da403b8396389a01cc41d036500d61e2848a806703445d74029993607d462e402783e2337200ecced19aa07d465c401781ee2e5c65881fb1999003e00b849b038612b401383090a820c1c18185330a8a003c0c38d4101220d0c60d857301b62c645aa8b41038a2c1411f8b6103c612e46cd8a81166e0d94765400f801e007405d802706060c1c184871d084a00a40c48d4106ee2b0c54481f1075100a638e8097001e007405d80270a8a14cc2a083090952128c24d84ad16e61e542148c65053e08ea013c71d0952128c24d81c3001e12b400e803516e61e5404b8027017600cc014823b1d8a1d3a014ca8700520c041de4033812e070c3b5876d0e8200cc3b840278e3a00d4256849b0952128c5b9879505c6039c0e181c117f62fe401381f108e500d638e84a3095a025c01a878d0b1200de2bf8000806b1c7404b82fd0312070c007801d006a02ec014823b0e9e077c5608d41060a3c1a01ac2fd0312070c00782e31c9235042138377158206cc0f985c914cd00ce05781df177d00be2be8000805b10f4015cd771c1500a654482950779009e5498a951a8100860e58c4e800b0ff46dc4001805631e40f78c9900020d0c1a3835106aa320c6468b87000a185c1b18092800b07bc64c802b18f200041aa8b8706a232341a38c83000a0d8c628400581c631ac0008343005631e40f78c99068e320c0278355170e01b464a861718b6377c6168d810c3203840308076800300ac63c81ef1932009c5c38033191a00042f186671b82001464e400183de00ac013803700660dfc1bd8c8d18f22e1c01780011932014c60480730042015c62d84f7005900860f780370056009c019837b06fe2e1c01a8c6b18f232640af8c3d07e600bc0008c8d00a63024046802902b205845e68021080d00d60f780370056009c019837b191a31e45c3802f0002326403c806f006a) (ReplayFast.packedGroup 6 0x95621b84351155094e068887c849f36545c28128849b09946af8eac847f201418f8802847b212c1d9884c84771b8c069c5f501a508de21986e30bea1ab42368563082a0aaa112c3b712bd08662b187fe84231fcc4338073108908062ae83d680a301441264073821e01ca0fbc3b7114907be14f827a80df01bc40041eb8ac60756663857f053635ba0e0c41506f1022e2e1800a802b070400585c30115002600a800902510106020859681fb006c07e8bd6838b16bc35541c1801611446aa8deb05fa061c17285a109d2170c25e80650bfa0c2c0518cbf05a60a146b8411b8ac6167a045c11b10c5001e09c85fb000d007e22c801e80cf12ec03340219e66357c045400b94ba0084431800b0b8e051c08d400b801600842e3818f036f218c0bcc0c1041e2f3a071c49717e102362af84971841002e010808d122600840058e53092e157443180df03aa171c610408d80c2244a035c2c5024100ee152803a80cf07dc6eb405785c60862012c0251aad0086005802100ae019c505886300ae25d406882f5030a01fc516806b056226b451f822713c6082431d8639011901ae431807f145a0b6402b89751416278c07182fb036d019e005806b05620acc43183f10002019c109411b81be07ba035c00b10c601ac4a089b9022f116c111406b80d610dc22c891305c6113c08d8deb09c6125c0338c490a82074c35e817708da36dc3568d2d038102de17b84370385019e21b80671a9a01bc3748f4d12b1019e4a782751421015e52d886300ae019c15883f1016d019e431805705fa045c79b8c6d058e13d4246800100ce16540c04117831e218c29d8545022e1ae40d880cb1c11045e24680b78002116473280678afe272a02bc43700ae0ac4159829700ce236c46688f7038a240416e81cb0abe1bbc1138e3880cf113c6f581790612325a02bc913089e138c6ab8e49023637ac05b8541022e015c0128cbf00ce01c47a482c9131901ae4b789dd00d62a620eac1eb12dd01ae6e78e6c804307540108e4114b6218c10889ff181a25a2010c1d510c60b8c035807f145a2e2c24b89ad172a00844f1406b90c6080422d806b13ae088e16e812a80d7116c21b83b700d61aac3568d2b1a5a06ac70c89b8842715fc4f941d590c6084c0ea807f14aa24643808a2c83ab218c060820f044607545e142238a8a2f3a109c00b10c60b8c10980e3043306c435c841d1d8d084e10989d7042b0b7422c812a842710dc1db806b0d5a34b470c89dc8423022c35586ad1a5617d479988e9153222fa107c20f016602c446d420f93ae02bc486420388b6177c54c4201928225a4722893483fb0dac2a3412581a20492005c00b14b907de36781f6800b00142a64105800a0412003c005000d07de002865883e7001424841e3800a196a04bc0050b99002e45681e30016073c489814710c625bc0f582e70c1e17d435d89dc8017073c4898a4f10c63ccc3008d2b00160f7c0f9896e8017218c058818908ca0bf436c8cfd01822a2475d800b014a2fdc04b856f176e042c51341f3953226e20a9c20902a5078e0e7886303c6037c2e381ef92de302c0f5c0d1140907962ed82e683c701840e741e1888a1b0a0eec22704f5038e0718a3e839f073c52d41d7892e324a0eac3b7149d074622c8e64839f29744ee8459086e11b43568d2d1bfe154c2048c970612150435e41c78812325c2a28c86838b353447b41c381a21832088c2ad022107066a6898c836f0be40c28a9901a208246e38577044905ee2bf817383be337a0b4c22d09e901d671e81e700ea32fa0afce4f001e353a0aecda31a8a331a011c46505fa0b942e2802302ba04ea0a3c44707863a8a095cda31aba0992092c0df18150446170822d1bea0382073c1cb040e164c71b84c51c4d038e246803681c3183c37d8e950b1e15dc096810081870bec15681f6800b001422c80c306260c4473b80d38d5a099205cc2fd08ce034c1fd405388ce014c0db4025816e02e401240c3800a038422c843708da1ab434980c281c31f84002845901c2393c3af40e182060c3418984330662099206dc46707f60bf46a78e4f01a7003c0d940bf8de2386205dc437074e353203cc57d0249001600287dc80730bf401c8dea80ef077c13f4005800a01dc07140058ebe02ec22380d301c6117405f8079000a0c3418980611bd6040c06d87750e0e05ec1ea872b02be1a5a06dc0bb088e37ac08180d301c60c341898185028e1a441ea40bb81a6038c22e80bf00f2036c07080e70eb2112c030817b0ef202ec39940e781a6038c22e830d062604440c280e70d021a1434d86950256112c6f5810307a904ae189830f0e860d2467e40e780f20c3418880e68223034c0718079061a0c440a3868101cf0e4c1ca8513015232a43a540e1861a0c443ea8765195201840548783072a06140a3868081b7038c03c81e50aa638bc285845d061a0c4c187831107a61a4434b869b028e1a1c1f18185072604b467e877881a710f421d80bf00f2001418687e10f9e1d7c17281e51c9a397c67c40bf81b6171405f8173017e171403b80e10ec901de21f8076817f018407380d301b602fc3c040e781a6038621e807681a7171406d80d30fc901e606d80e1087e10f403c85c50eca1f9403080d280f3038421e87e101c210fc3af81e50aa60b9407084310876036c186830f1bd6)) (q (ReplayFast.packedGroup 6 0x6d2045c06705c60c4400a8a2b086e0762033c06701320bf471f8eb3061e022a04cc2fd1c7e170c04c82fd1c7e3acc04582b302d2094437d85f51a5a069c3fd88010386202a0d3c8d902c60ae204cc2fd1a6a107476e406780ce095404c8459034e1f9c274800d10e221d421a83b71b5e3c520d3c2fd0b86069a12ac09903ef13a40d4409985c202640fb800d017221ca0fbc00b10e60c4c0fb82f70fea1fc413f87e883ef095422c8f150dfe1a240fb846a8627002c17b844f1d26040c0cd88b0862302e4006409985c206a404c80b9001609362be824c86070bf41568c451cd109362198e6a813311a412681cf122e10dc6928e6b013223fa126c2f7060639f421b89168173113c6f580b90341019e03381a9001a10e445287f3115a0edc17b857d1af1063e1db8e6280cf13a41c282f708b210e42de8e6b0a4a149c03387f3049a219a033c459087211b43568d2d0bea063c73282b905be16ac2a48066861f10e40ec406788b210e423686ad1a5a16f40c182df02e216ac1438066861b11641264213891a084c000430784a2244a182ce7d0607245435542b993c239b448b427d84fa0ae45344235844e0bbc11a42ff854a303a0edcc471c56076a179cba917450abe157893685a324dc157895083df089c0f7411b8c8e046a0f7c5d10c9207ba166c98f044e265a162c48d0c7a000215fc56302261b8c6a98e36855f072c4944107820e001a024c2eb08a2387c024429d87ca35ec0d642458afa35bc78a42298396265a0f9c2ff09e904de2eb84fd02350416157829c800b04140f980050452091203bc581053e04dc1f2864f00ed0af64608dfd06950a76116829c81f70f2407d41bf837a06fc32a40a78db2118c2d08449014d094e1298892855711742be8d391ab6368a151c55f05b200aa14bc4491b6508061e4820084ff16946fd413b863e2f9a094c8af114a171c094827e814f029c09d41299952112c1718ec90146369466585c70252223414b88b1112639143f9429785c6061c2d08e1b1cb62f6c11882d30bfa0c0435a85391b6e2212094cca91996011c2e382fb1c4a0ab4094415395323bfc0a94289816a05ac73d427f8c9609fc05980b110d509fe3f380b50fd109ce0548ca8843f11641798585043e104c66841a9886606a210fccc9026609ca0d4c27f0352071c0068015036a39f43558d27043e3c5449e41b58b860a220d4c27f0352071c00680151cfa1aac693800d049600342348409192e0ab46318541192215f478a8599036a280a0d4c00d038e06a473e86ab1a4e0a5c78a89e8852f071c00681a91cfa1aac69380bb1e2a280a0d4c45914ae06a4511427f886609fa14ac84d015e2722142c9db1cba218213fc1c7052a003413f8285052e24442be855d03690a5e73e86ad0d56349c69685f50afa37ec78a82b7032a040c5018d310aa6099c08f42859cfa1aac6938f150d5a1a4c2fa8297050a23ca14bc6c313d10a5600681c7121a116423686ad0bea218c107819284ff003413f429183be30fa145c6e91c0e1bba144c2eb08a2061c2d082fd1c92069c0328ec91a9e0ad465f80a30d5105e6006801502f10a162b18a96838f00340e3827f88d2170c30842738b0a383a0e3c00d04e60edc23481c684f7040c096803884e710d422c846d0d5a34b44338e19105d09b66938f1482f3218c045817884a3332478a88e084971234017421f85f20c620ecc57d1cd5006600c847083870b740ae4167899a13442d4414d824e2eda097c80101662352092c4351d51048621a86890cc20e5a073c12f0542059a02fc3b3076e216a006c00d13fa003402f885d086e10e44858a5301b6170c0928966813315dc0a6810080bf026400689671ce2017a04cc00d01230bd40e1885c80bf349451b400d80be00341db80e710ce013418d405f801a0edc417400d81ce003402f8459086a11bc35586ad1a5a02640598d7d113202444c340999a4e331c4de89b31c8e0bec4d882ad045a16bc738892c80bf09b441e4051979e02cc65a400d80be039c04c84670dd6096c17e800d05c6061c0908ebb1d8e36a4052842102520b4c0288251049616cc2a08545196502660ec84590131076621a8203126639144b94099905e35f4433405f843e030407383fb1ce2096c02f8bc504ba076202fc3fb08d2114c02f8099159d087e23886ad0bea087c21a845b040611bc35685f504e509d61388bce843f24cc73d88bc81cf09d41db82e5086a09ec40a88390fe6116441782f50c1a08740ec846d0b7a334410f812d0d5a1ac42bb81010bea18bc320862b108a09cc153845101ce208a13dc3b7086a036c168827284eb170c13a8e1b0a7a170c6474275886a116423786b10be61ab42fa827304ba09d472e80f310e6020c4654275911a064c46c4273900e39ec417427184e202c405988d084e33a0c3fe425d816202cc46c405184ba0142136c827106e11646be41d9909e159c42e404d90ba144c417404983b20134024828a84d733a468e425f85be096622d812a83ff0bec27341f9901e1b8c3fb41f5883a19ba029cd2513e1006e0688a08801b006c0068a3900a5009e328802703f23c32013cc4b03e2316200ec01d004e07e40ff8cb08313311c0c481ff03e233620c4cce303ea333a013c0271999029e12d805f85fa119c0c481b300be029c1f5415582aa2e0a12bc18b1ad1) (q (ReplayFast.packedGroup 6 0x116c02d8097062a23b204bc02104460762040c03d0282008440382db102a116c0da812b109100f62198141004200f404084e9012e399400c845b0449025e27481951171020621988031022210416d80b6807b10cc0a085c309d203040b380ad0772006409d83b90866116c23586ad0d261aac6938d2b0d62061400c814102b2008405e82d5036e0f7417c82e70b1e0a1c06480cd0212007c09c85f9012e073408a8321010200f20dbc0c108d210145f68e0b041d04ee5cc813b117502f605e8030815b13a42e18141004211a403d82d5015a06d411f880507660f1c67c416789d2170c0b38326836b10cc05bc113016d069e010814109d201ec2e182e50432075440082b10ff215440e582a5197102b63fb8b8f1026044c07f403d815a00f203dc07b0ffd06260c48948832b238c6bf820280f7203c03d8842817b1ffc45b80bd11e504be09788fc816f116c05b846c82b707ac4aa40d78792035a09ac55d07922d7417440d79c321ba406b815a813f0f2422b856305f2382c2be86f70df61bf437f81150d26356434483d31cae0f847108135013d063e1528244831322e44ad896482fb158c21a8e4705160c52003c0c9019a001a0bcc31f039104262b183cd0212399a08dc563054a13f408d8e3682e7158c14d827c82b7056c70c40ff886a0ecc18f81730d5a11ac20b841501fd05ce3418693067905c62b28de31b1a0f6a0b7c021129905a60a08932811f050445e405f88d2017c0478860828305cc0b88141031e005c0b4816f076e05f44fe416f88b210cc23583150d5609b450441698792005c43382d9055609ec1bc414182d205cc0b88065028200540d88e4f0206005c0bc83b713fa05bc51b416982e605c40328141002a06c47278103002e10cc0c4816882e33acc2748173002e113c2198015079237ac081837902e228220c7ceb3002906260c486fa82f31164219817908d5062634984c882fb0bdc52988811bc505e66ec84c882eb10ac46f417382e6116411d8021108a116401081a682e7005c21984591d6605d423686ad1a5a378c0b9891682eb1164219846d0d56349c183417385ca170c624417185ee0c5a037c06f101505be2b1829b048905a6664884e824b157436f8dfe8203157401540f990323994461402184660082079c0d11e61034e29e85451c35030e663881c80af02c414a4053801a015c02940b78cc61ab2055c3dd0495024617081fe80430084126803080a30bd475286150dfe3c52010c02100a2002c71985c309d206da028c021001613a40e380c2804302440188017004210d405e882f006210d400b8021017a0144055886680a300841c2800d1c660bd421a80bd00a201ec10e8e6b1a4a04b42bb8101105501ee22d80d31cf5014617a821d1cd63494096857702022002010c05100f602dc22c80f3101a008449c40f387be063c40c407b80a20e1400682b3086a04746f780a9024a1ab43588d2d0be6301c1db80f300f605f40a1816f02d101461c2800d1c66170c06081250d5a17d40288cc2816f1fdc45a8e45118502460b8803101f205cc0ba8091195e242c42e845b0356183c2fa80b70509024669a8431012105d6719845b1216217473289d482e7138c274843302e60bd4306825f00a905ce219845b181a202c11187fa82e303e4018800d09d210cc0838867006220bc055c71b05ba02aa083c433181903e600b80f9020d05be49981c312ad05a6692895c81f303e4409893108b205a473288ba82d338cc4b683450255045e2748972820f005c00680f989d225cc10a8932818706a445340bd876e080a055c20905ea116c0c2846d043a349466885bd02e21aac2bd85790a4a143c32a81e301f208aa045c2091c51016e1dc820280ab03444334053835221fa018c9eb002e00c449f8117136d00c60298017127e282401882b304260bec1168054806338cc0ac843308b611b435685f50d5634ac1ee82f91a4a3344173858f0aee016c096810111c21ec401889b280cf383435582ce80af10cc182403185b637cc05581950062041a029c9eb002e014a02ac45b038a0992029c93f00a606a40bc87eb11220edc05e4053927e015414786ab0186015421b805280ab13a45044017802e01544f582fd1d660acc0b4821280ab005c4f58055001a06a444887eb112a0edc02b886d08b2398c444405781320aec44c405588d213a402b81cf08ae019c41e8899043e27dc02a88ed1cca26f202ac30300a9019e23484e900ae073c0b784371cfa1ab469685f508ae239c69b8d310206154c13380671cca022a0b7c0550606084a02bc4e905c202e402b883d11da07444de408b9a4a26ca033cd251069015e449830d11cd005e033884501163acc033801700ae13a42e182e5018206d479b8c4911ee23bc1f88075118e15f40b9405781163acc005801700ce0c3c47a401781160bf417180171c9e170c25e8d4f1e6e004c0b68f22802f022c03382b900ae005c1db8a251382070c507401780ae0b8c0c48b95062601d40b78309002d05be0b781750071005e00b82550a86311a0c4c2e31c9215142a08b95062601d40c4431392f22644722898a8573022c759801500ce113c6f5810304a228aa12ac0170a8611ea128c2f7033506d65e780b1015e2702045c0670116211422c81b483b323ec73289c6836b23d40d3ce651385022e045809989d2) (ReplayFast.packedGroup 6 0x5b4185405f80022192016ce451265006e00d805f000208cc00d85a7171600b44a18817126e08242db896b089e014c6f5402d800208cc00d85a717160b64016402f800200ba034c00101a2281a033c0010c79017e665805382060e2200dc00105c6010c0298a0d107a25142e3801b18920a744fb40538086014c4b982e30b8e312417b818500aa28f411381ad14f22782029c0010466012e5c58245054a26ba021c2e30b863124055402f84522732010c0d10539007e03c86db0dba349c32082470b75005e0418b8c801b0a340174001801a017c000400d801a005c000801f00e62822000c01f0002224a00fc01f0042017c006801708b239e4039891680630a9c1224021801a005c00f8021000221cc03488a509d222c42af81811119008600087f2803f003400f824d0029007e759804a801b007c0068021128a00c4000807310f10086006801f0002017c43c401f801a0004010801f10fa01cc4a6401f801a000408b82f700a5007609887f2801b003400e8001006228240398892803b041c006800100420842006c4e9003a00340008021003e010c00e8031112201a4436401f8fda007c3f34043803a010c606400d801a019c00a409f9032025c4a2405580360152006c00100190276504809781a225ca04ac20902d5024e2ba8cbb0345015602a883c811f18142ff809c80af015c097408b85320772040c2270412072c14c82c280df0824037407b887a05c2037c2db0511019621e820080bf05640fb405b85de022a025c2e30621010e2198128807b0b8c05c4029806227b200ec159035100660c580fc800f168c0214001800e0084219801d08b6000424b80190052303413286ad1a5a378c4de4029886600a400c85631066378c37486ef1a4e175c419801905c607541518e951056002c2bb82b118921504135881b08020a9460e882c8053116c010802904ca08dc0ba4001803a116c21980070042168417285c309d200f40c38e4f1a9e386c72d8c49046217f40f681e705a60bb416080190096303462e80011d0a0872025c82710362dc4415403d803a10cc003803d0033008400c8828807b116c219846d0d5a17d437187fb181a2342014c45b138e0ccc469401f85ae06d200ec169000f05040108007003a125c01e801f0052100409e402980520b7412c894c805310cc02d401f800e00f4200801d0042125c0a08029003e1594649401f8042050400e8007007a100400f802905c6125c6ce81d5009500a624b880f109236740b182dd1a421ba4693815d1d2a20fc2bb82b10a8209aa00fc007003a00f400f80290802008424b813c80530504010802905ba096435088b6805300844a9845b03b1007e003803d080200740108497028200a400f85651bc61ba43798d271a46017c371806f1d2a0ac40a1857702fe09ac1b383f680bf378c3798d2303f1007e407845b003d00a60148848807b00740a08021001600f402f82dd08ae04aa02fc43300b6019c2b18945031e24aa02dc01912a500f601e801d0016115c01084970866050402d805f062a01940c280d7013d01961c481031bd6113c6f186ef0d2a1ba422b83150aca0f2421988130a2605f409a853b16c9017e16e880f1b3a00aa02dc2e3092e20644248d9d02e6012e412885303960a941588b95196d00f600e800b028200f402580bb08ae025a025c00b08ae399421980f9181a23b201ec45708660504010801f00520e2408982a30fed00a611b880a803f088c424401d8282008417285c309d2007c0248e4f1a9e31240328103015217f40f3801d0052314c60580d10062072c4c140299cb6008470d82c10aa6142c014815b076e04843228e37124d00a6490803102f6251a00ec4330b860b94624801d1a4a20fa00ec5a1030e353c2e184bd01460b9472d8e4f189208c4169855305aa00a410483011a9e170c70d850b0152036410d801d0c5a349c061402983aa20d200fc029007a007c16a84e90182170c21981b5181a09d4472403d8052007c16a81b5034d00a627480c10b8605040148b99179d00a6003801f09d203042e181410fee2e3c5f682bd0802218a00fc4e908660504010816f00f600666068030800f10cc0a08021007a001c00c801f08b6303413286ad1a5a058c4fd401f92920b244b24019800e0064171802108a201246a785c309d2386c72d8c4918a617f428e85191cde079c025850300520a0c0004007807a10cc01083b9000e125c00f805b0062158c04a401f8042001c01e83b9003205044a68563003e040c6f58da9089e02a422c843308d60c54356817912d9007e08d892b03820c52003c03d0032017c1dc843308b611ac35686930d5634ac02d81851c9e040c0ac803105aa158c69d810901260c8417c801f05ce163c0df800680bf006472781031a9e02a407f8141004213a44a5811b124900f600c84330282008401e88111082116c16a856308da04ac356885b0c82393c0818e37103d00f600c8141004200f440a88451b3a0b5422d81850866023c040805f0766391c015815d05f21ba4431823d1a4e050c15882fb1d2a15dc41b8ee705250206219846b01021abc1528136811f0b8c227819f0206046c4114081862a209201ec0190042393c6a78103015203fc27488430236208200cc141004200f404080191c6a062422d8e650256242200cc081007a10cc1dc8019011e)))) (q (q (ReplayFast.packedGroup 6 0x286c0578eb505ea0824068860f0c2618bc2f980ce804700ec05b82fd1d66008c0a38e3f143e285c1378841113e279a01dc0b70166241c05580b10316018c05780d301721aec30386050c66190c035803b01ad034e2d382e51892009a05bc5c7006902ce059844f016e039c06980071c86002c1e18e4a81a7228405b800d0166113c07e80d312ca17147268e150816122a069c0fd01fe02dc059846301a6292a07ec0b3089e02dc07e81bb01ff17bc00a40fd816e003449788111996040c0b186ef0bfe03e6134892281cf02cc05b800d146602f4231816107fe034c073892f10f625942bf82a117b9039e51982f1016602dc05e846301a605841ff8ccb02061184073888b0312228a069c5c51c9a0a5a05bc06301ae0a9405880530062072c05540b393f202cc2e380b70896034c2458e15002a001c20540b7801a25845218a4b10ae054c4e840b3818600340ad80b70162018c06880d70156072c05982d50412085c454862c81eb3a1c0708a3281bb1b0c4df40db8dc6285a008c1031996004206cc0d90276044c09f40d9821e043407e407380e6235a066c0c100e62f3a064c57f1465029e0538022817b28d408f40ad820a0a9409e408f85ca15a203ec1cb024101262e3801a8067059c0ef80c8804f013c02f807d0027010c0298013011e03042e182e5018615445de8027015a2efa013c0751c7a00cc0334013809203642e184bd001e004c0f38026815b077c017815c814b085c500862c80fb13a4027406980d200aa002c2d7044e0a7c4fa8243040e08142b084fb00fa0012025c0530095023e12e808f0239028e095800d11b1026604c80a1854e0a9408d4099822e0aa409f408f811e05a405a80f8811f02cc05780fe80e701cc42a80af120901ce12e885480d702b42af80b880c3107c206405d8926127a02cc10b011e34da023c4630b8e111c0c6403d81e60034084403985b6388c10d403185c62e54620800f092e05f4627402998920ac416381f2803f09c405788e4801f13a42e1800f1c9e13a417184510b8616d42ec801f1ac6146402485a1030e052c6a78da501ea30a415a86a704ee036429e837f00d5007e17184510b86358c28c85b50b42061c1588d4f1c9e08c407a830105a5003e17184510b6a332c19d80471b4a13ac3538007090e118c00a400d80c200347598e71007a036c094800f02d2033409b844102ea05fc1508124801f0184061800d01b600f4030816b009e3914090400d85fa0054003800d003e2fdc75d8455025a01840078072803f018400a8007017a0034039801502660bf40d98455001f161466486fd1ab234e2006c061002a001c0068099197e0bf40d9841d1aaa028406e807108f200e422a8103003e05e40a08173001e04ba00fc031005205c40b782d50afa0a9c2af801e806302f4027804b001f157c018400d85c60bf400a8187001e1bac213841d1aaa37ac023805901460034169400f802a001c0a28149004a04a4030815f001e36a46dd840902aa0ab40c8400f8292057c00a800700c20b8c00781a108420644052805c832310240be81d68317014c02f418985ba05967018da2814b02940b2404586de0112000c0010599060600082ae8253000409440638002018a0bfc001074105f60008b8a82f700040ce41798002223a0bac00110a105ce00089ba82e3000444b416f800228320b6c001123505ae0008a5082d3000442f41678002240a0aec0011425056e0008962828700044a841418002271209fc001113904f60008a2e8277000443b4139800222ca09bc001106104d600089cc825f00044f2412b800224da090c00113bd047600089d88237000444341178002263a08ac00112fd04260008928820f00044cb4105800226ba07fc001121d03f600088f881f3000440440f38002233a06bc001133d033600088688193000447540c38002281a05ec001115d02ee00089768173000452640b780022912058c00110b102b60008a1c815700044e9407f85b6064203dc07b118a02cc464407b815e02c44bd4079800227342c289e280d701ac0008263133d01ae179806b1a1e0d4c67d406b86ae342a033c00105a1010e00089a8806b0004524402b800225c200dc4030069001e003801b1ca627ac010c01b0042332c08182508043001c00d802b00ce0184729804312a6008450a40679ca6390c515402b8036394c003884480370004003801b0052014c41d401b8002001c00d802b00ce0bdc17e806b09c637bc69a8e3f0566107437585411c7a36ec767822f134a09fc4bf406b800200ac2d38a131716091414f898e80cf0004003801b00560f74033848d0096047471982b300722904716847d135d012e0008a288057000435c841d1a6a28a200dc00700360004003804b0b4e04144a88b8b138a10f416e802a809700040258001108e03cc4a8404b8096014e000807e809738cc434401b8036000403f88171a52214200dc001142634a44a840078036012c00380530896119436b806b033d01ce0008a3a80970004003801b07ba0b14171813f0362312435c853b0a8a00e420e81031d8e07d418e807a800f006c03080010096006c50685c3000d012e02580610035013e0008a5e8097012c00d40078466061c22882eb1a9e12f472d8e1b014639bc02782fd000d012e0008233009613a472782eb08a23b1c17e85c3197e) (ReplayFast.packedGroup 6 0x34417a81850412005c02582d90466003c274855f00020ac400f844f05c6024c24b80df18290006119810700020a6c16140178012012c11980c3002e045400c8181030a0bd401282b1005e000431d86fb1c0100960098009002e045402580190302030c06882f50412007c171806d006a0a6c6248106803f04540798445015e035407740198186005c08a82090012004c02582d9001e069400a803d005e060c22280af140218043748199048237fa00ac2fd001a005200bc07d00950026007801f089e37ac00f804b001e004c0818009023605e40e580c305b2355c05482610c62157c72840098096003c2748009046605f424b840f1925002600f800d009608cc127800900820b8c007844f0126030c013801706120c046ab802500560f040688a950032095c28d8151180607f41c040278142012a00bc01701a22ff200bc10900ce005a00fc04b0466003c274801f061200ea00fc043003e012c0e5804b001e13a41198058803f004c02582d90466030c007801f17a6311c0138b790cbe048c06c8c24804302bc010402781d6009c07980210229009e0418179027600861308ee10d75007e0258233001e0f0404d801f16f232ec06c8b76803f004402b811a8027003c2748013031604f200ac6b9036200a41c1825b083a36b42a283aa8027003c274812f05aa04140e580c3002608cc00a82610c6a348c3168d2b004e007c0b68df3082206ac05d81b10196022200fc105025e072c11980ad0061005605480af1aae05b2009c12f020a030c09c80830026003405d80d1031604f40e582d50a4603b42ee8260802704e40b680af00960b6c03f400f80a6004c010800f04ba030400a85a70316170c069802701b2049c73884091775005600a80530186003c0608021009e0c240c5825d02fa125c00f8be5054a0502027c0530042003c060818b04ba05f4071401f913e013a00ac05301860084007825d0182045410480150d7e041200ac18b0b86034c06c814c8027019403785c70042003c12e80c1002a2db4009806f0a12007c2e38c39092a124c621828101360f141e7401380260084007825d018201bc2e38be080df004c010800f04ba0304061806f031602265de8c4d195614245df8bc703f62daa037c0f300de0452032c021001e097406f805d008603042e38bb48027004c029c021001e097408c40158b8e020c008801b0251004e0298067001e030c068802104ba03042ab400f802a062c1718b95001a0194094801305f60ac4624800f02fa125c6348035189d004e00a80130185019600a818b0186056403280d10112022c04180428117003407680f101520ec46d48041049e2e02044c0c31e9a17b2032c065002b00342e38ca9000e30a409480150116017200ac5c7000e04a465485fd1b4a003476c844b0112020c02b892701ee00540a783ae8117020c5c4401380a60084013801302fa227c09040078896001a044c08b19510086010812913fa05ac4d189d50106023c060890b05b602bc04489670db2379c5b5408f9346003465480df12ce0344047407f8216072c04a807e804305ac4d189fd0b8e008404b8de1014e0bf471f890b13aa28dc5298a2103060b6c17785650101025e06f896713fa171c01080c101a2242c4ea80af175d00862258021012d001e00380979be20052047c1590106022e6148b6e8113034407681970bda1044270408785b638ea042c2df05ba2362008c087002101ee1a6801080e70d5c008406b89fa0042032c00d00550116263804480c7015404f405d924e03444c14057810a0042016c19b00ca157421e82b70d2a37e200fc0531ca6030415985c705c2006c1858c491e6e0044165802d003e015c02e80c700d614f44db8e2f195a282202ec05d00c6247c14f893a80c70ed40f2405d81be2eca02bc98113de0a7c5e0401f803e09744da402d80a6171c17082b306160b2c79b802d1c5e14f406f806a805b014c17082b30b8e0c2c1658f371892394c02e806300ae034404b802d12cd01ae0298e530182122c5c0817704f1018e2e382e105663cdc06f405781822ed402b807b03be018a02ec05d03d1018e0608bb118320a7c03d405991b204540a0812f00b205e201dc127092e05f404c80d9186d00de0448010801f003c047403580a600d40a185c30282010c0f8813d087a030c10482f501a2088431c817d1c2100d61528042804704d408a808b0281004601b803509d200ec01180110166241c06d84431cf6037201ac03b002202cc483803503c2292a01aca1900470044011803500c602cc48387ef1d56222a031c0110166241c0c984e9016601ca01ac0350166241c5258063022228ca031c0b3120e292c16f8164806b008c43d80110166241c0ab892e802300d40318011014e008c43d86050bfe02cc483810d01f22042008c0111432180469385f51d2a03840644063807602cc4838609006e00ec00885f5143e03d44b24037806a171c031803519fa008c2058e7107ea00dc5194063806a11940b080b300e6192a008c60b0dea00d40598907002217143018a4a802308cc01180b3024e00d40088c2e80772284011c9d1004600ec05b80ab00c6008c05982bf120d018e059890701f62672011c03b016e008c055806300d62622055c0b308c60ffc24180cc80c702dc031806b812202f2031c0b3120e0b6c42089e71292)) (q (ReplayFast.packedGroup 5 0x16c048884e800b000402f85c709d2111c0a383c30912017c2318863000a001c40a8867010a10f4080400580be118c40a882f10ce218c16e87f302620aaa001c00100be000c23288150002017c001846310c6012400e800509d20004433800b0002017c00184630012218a005c001105d002616e82aa800b000402f800308ca2054000805f009204a4001805f08c617bc43140038006000402f85c700920f141b98db51072218c02f8489089604a4028881505fa1b6467e8ebb04b603145fb80911b3a3a0424b8c2a8007000402f85c7078a1b52000c00f0002051c2748005013a000c6658103008e00b40054003800a003c00081470006094c02e80830786171c24580611712026c01f836d077d00160078001028e037c2e38c0a8007003c0008147088e171c274801b1be2001c00580df000600144b9855d0afa30846118c311b99001645e809d00ba01ac2ae857d0b35000e000800f0b8e13a42238df10016001c00180d100aa351c4734003801e00042e381470786111c6f8806101be13a400580070036000c0028c010012301429c8339074a2ffc022807b16dd00260358073135606bc4be400591ea02441254003801e00040a380090b8e0f0c1198bd3008e000c00880df000a13a4046401181a201740e589b68007037c0014009800a003c00083c304662f4c0a384e9008e002c06f80030abe002448e818f125900260e589268007311c0018b7901d22fe2002c00f09d200040a3806301be0f0c1198bd317f227840e589aa8003003c061804b0466002400b8001002606f4104820b041a00440d28eb3002a028c03c81350046077c324864d0c8218ac00240118186004c1048001002e012c119800f002204ac06880df17f1004e007804b046600040048013002a0044158801701be01a417f40138002005c009804b0466003c2748019004a007c008cbd30a12074c2a283c104b600440348b74803f003c27480c30026012c00b801f000208cc0108eb703ce01c46ea8db103b615141e0801117210086013855f0041009e148813480430b64013802102cd009e1778080804b030c00f82d9089e37ac6ab81030152009415282350492385c09a4025846605f200fc23302f6113c1718093092e05f457640198002003403a8019030600cc55e401980123acc000801300960b640618019026a01e417781ee8033003400080170026012c16c80c3003200cc0b382ef044e0a64500863b0c5218b431c820504c2039402d40198096004c16c8017015e085c31a8d231181000600b80090026012c16c80c3001e04541048001034a005401e8107030602bc05240018026002408a81090186) (q (ReplayFast.packedGroup 2 0xe00088390002219c00380050006000402f85c71c5e14e44118009013604a403580371759002602f84491be2390c4318077109d001e002800100be171c003881500be029c43340079072017c17b882f102a2174411804d05ba082400686d90882201c0638183016a021c01c81b9182618b411c8637108a) (ReplayFast.packedGroup 1 0x1000a000c417885d1072013416e8209000e18cc05f400780be021c10d8273100d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20012 : (runProg 6 (evenMask 217) (s20012,get4 s20012 0) p20012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h42 h44 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s20012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4756 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R Z5554 u87 87),Z1005,Z1005⟩,⟨Z2277,(R (R Z7074 u16 16) u80 80),Z2277,Z2277⟩,Z3451⟩,⟨⟨Z154,Z4932,Z154,Z154⟩,⟨Z1385,Z6020,Z1385,Z1385⟩,⟨Z2478,(R (R Z7455 u16 16) u80 80),Z2478,Z2478⟩,Z3671⟩,⟨⟨(R u65 Z446 65),Z5132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z6432,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u120 Z2660 120),(R Z7762 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3886⟩,⟨⟨(R Z617 u80 80),(R (R Z5331 u84 84) u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u109 Z1905 109),(R (R Z6785 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z3009 60),Z4231⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4790 u72 72) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1169 u24 24),(R (R Z5617 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2316 109),(R Z7171 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3500⟩,⟨⟨(R u65 Z221 65),(R (R Z5013 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1423 60),Z6152,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2513 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3722⟩,⟨⟨Z502,(R Z5195 u84 84),Z502,Z502⟩,⟨(R u42 Z1727 42),Z6540,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R Z2785 u86 86),(R (R Z7831 u44 44) u64 64),(R Z2785 u86 86),(R Z2785 u86 86)⟩,(R Z4032 u72 72)⟩,⟨⟨(R Z721 u80 80),(R Z5380 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1966,(R Z6849 u44 44),Z1966,Z1966⟩,(R u109 (R u93 Z3141 93) 109),(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4828 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1327,Z5700,Z1327,Z1327⟩,⟨(R u45 Z2337 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3564⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z5068,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u29 Z1477 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2530 49),(R Z7532 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩,⟨⟨Z545,(R Z5229 u87 87),Z545,Z545⟩,⟨(R Z1817 u103 103),Z6620,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 (R u88 Z2884 88) 120),Z4122⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5434 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u120 Z2068 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z3304 120),Z4555⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4874 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,Z5956,Z1353,Z1353⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7436 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3613⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R Z5103 u87 87),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z6342 u16 16) u80 80),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2588 49),Z7692,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3861⟩,⟨⟨Z579,(R (R Z5269 u39 39) u103 103),Z579,Z579⟩,⟨Z1849,Z6692,Z1849,Z1849⟩,(R u60 Z2961 60),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z959,(R (R (R Z5486 u39 39) u86 86) u103 103),Z959,Z959⟩,⟨(R Z2210 u44 44),(R Z6958 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3351,(R (R Z4643 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4763 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5564 u39 39) u87 87) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7080 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3456⟩,⟨⟨Z161,(R (R Z4952 u86 86) u87 87),Z161,Z161⟩,⟨Z1394,(R (R Z6044 u16 16) u80 80),Z1394,Z1394⟩,⟨(R Z2485 u80 80),(R (R Z7462 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3677⟩,⟨⟨(R u42 Z469 42),Z5155,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6448 u64 64),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2720 113),(R Z7775 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5342 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1930,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1930,Z1930⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4258 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4800 u72 72) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1261 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3508⟩,⟨⟨Z247,Z5024,Z247,Z247⟩,⟨(R u60 Z1433 60),(R Z6208 u44 44),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2517 113),Z7491,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨(R Z509 u106 106),(R Z5203 u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1760 u106 106),Z6556,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2810 u39 39) u56 56),Z4051⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5392 u39 39) u84 84) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1973,(R Z6863 u44 44),Z1973,Z1973⟩,(R (R Z3179 u61 61) u64 64),(R (R (R Z4340 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4836 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1333,(R (R Z5763 u39 39) u103 103),Z1333,Z1333⟩,⟨(R u109 Z2358 109),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3574⟩,⟨⟨Z302,(R Z5079 u84 84),Z302,Z302⟩,⟨(R u93 Z1488 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),(R Z7549 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3799⟩,⟨⟨Z555,Z5237,Z555,Z555⟩,⟨Z1822,(R Z6640 u44 44),Z1822,Z1822⟩,(R u49 Z2895 49),(R Z4130 u86 86)⟩,⟨⟨Z883,(R Z5445 u86 86),Z883,Z883⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6942 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z3317,Z4583⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4896 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1357,Z5978,Z1357,Z1357⟩,⟨Z2435,(R (R Z7441 u16 16) u80 80),Z2435,Z2435⟩,Z3635⟩,⟨⟨Z360,(R Z5109 u87 87),Z360,Z360⟩,⟨(R u93 Z1533 93),Z6352,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2604 113),(R Z7715 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3873⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5279,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1855,(R Z6712 u64 64),Z1855,Z1855⟩,Z2990,(R Z4190 u84 84)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5512 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2217,Z7010,Z2217,Z2217⟩,Z3382,(R (R Z4736 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4774 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,Z5592,Z1102,Z1102⟩,⟨(R u45 Z2297 45),Z7086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3463⟩,⟨⟨Z167,(R Z4970 u87 87),Z167,Z167⟩,⟨Z1408,(R Z6100 u64 64),Z1408,Z1408⟩,⟨(R u49 Z2505 49),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3707⟩,⟨⟨Z476,Z5163,Z476,Z476⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6508 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R (R Z7802 u44 44) u64 64),Z2753,Z2753⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z692 u16 16),(R Z5350 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1943,(R Z6805 u64 64),Z1943,Z1943⟩,(R Z3051 u127 127),(R Z4278 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4808 u72 72) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,Z5663,Z1304,Z1304⟩,⟨Z2329,Z7205,Z2329,Z2329⟩,Z3530⟩,⟨⟨Z262,(R (R Z5034 u39 39) u103 103),Z262,Z262⟩,⟨(R u96 Z1445 96),(R (R Z6236 u16 16) u80 80),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2522,(R Z7500 u64 64),Z2522,Z2522⟩,Z3761⟩,⟨⟨Z519,(R Z5213 u86 86),Z519,Z519⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,(R u120 (R u88 Z2873 88) 120),Z4086⟩,⟨⟨(R Z772 u80 80),(R (R Z5418 u86 86) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2030,Z6888,Z2030,Z2030⟩,Z3195,(R Z4373 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4844 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1343,(R (R Z5791 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u109 Z2365 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3579⟩,⟨⟨Z308,(R (R Z5088 u86 86) u87 87),Z308,Z308⟩,⟨(R u93 Z1498 93),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2556 113),Z7582,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3818⟩,⟨⟨Z561,Z5242,Z561,Z561⟩,⟨Z1830,Z6656,Z1830,Z1830⟩,(R u113 Z2933 113),Z4142⟩,⟨⟨Z907,(R (R (R Z5465 u39 39) u86 86) u103 103),Z907,Z907⟩,⟨(R u42 Z2156 42),Z6946,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3323,(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4912,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,Z5992,Z1368,Z1368⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7445 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3644⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5117,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),Z6406,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),(R Z7734 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3877⟩,⟨⟨Z600,(R (R Z5287 u39 39) u103 103),Z600,Z600⟩,⟨Z1862,Z6735,Z1862,Z1862⟩,(R (R Z2996 u106 106) u124 124),Z4206⟩,⟨⟨Z991,(R (R (R Z5524 u39 39) u87 87) u103 103),Z991,Z991⟩,⟨Z2223,(R Z7035 u64 64),Z2223,Z2223⟩,Z3394,(R Z4742 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4782 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1118 u24 24),(R (R Z5609 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2306 45),Z7096,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨(R Z191 u84 84),(R Z4977 u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1415,Z6128,Z1415,Z1415⟩,⟨(R u113 Z2509 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩,⟨⟨Z491,Z5178,Z491,Z491⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6524,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2762 120),(R Z7814 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z4016 u72 72)⟩,⟨⟨Z696,(R Z5373 u84 84),Z696,Z696⟩,⟨Z1951,Z6833,Z1951,Z1951⟩,(R u60 Z3067 60),(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4818 u39 39) u72 72) u87 87) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1317,Z5675,Z1317,Z1317⟩,⟨(R u45 Z2333 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3538⟩,⟨⟨Z291,Z5063,Z291,Z291⟩,⟨(R u29 Z1470 29),(R Z6268 u44 44),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2526 49),(R Z7521 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩,⟨⟨Z536,(R Z5220 u86 86),Z536,Z536⟩,⟨(R Z1812 u103 103),(R Z6600 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 (R u88 Z2879 88) 120),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5425 u86 86) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2048,Z6903,Z2048,Z2048⟩,Z3209,Z4452⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4863 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1348,Z5809,Z1348,Z1348⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3593⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z5094 u39 39) u86 86) u103 103),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u29 Z1507 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2578 49),Z7606,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3854⟩,⟨⟨Z565,Z5252,Z565,Z565⟩,⟨(R Z1840 u44 44),(R Z6672 u64 64),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u42 Z2952 42),Z4155⟩,⟨⟨(R Z933 u84 84),(R Z5476 u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R u42 Z2160 42) u44 44),(R Z6952 u44 44),(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,Z3334,(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4923 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,Z6006,Z1381,Z1381⟩,⟨Z2469,(R (R Z7451 u16 16) u80 80),Z2469,Z2469⟩,Z3651⟩,⟨⟨(R u1 Z420 1),Z5122,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6420,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2628,(R Z7747 u64 64),Z2628,Z2628⟩,Z3881⟩,⟨⟨Z607,(R (R Z5314 u84 84) u86 86),Z607,Z607⟩,⟨Z1866,(R (R Z6779 u16 16) u80 80),Z1866,Z1866⟩,(R u63 (R u60 Z3000 60) 63),Z4219⟩,⟨⟨Z998,(R (R (R Z5543 u39 39) u87 87) u103 103),Z998,Z998⟩,⟨Z2240,(R (R Z7068 u16 16) u80 80),Z2240,Z2240⟩,Z3424,(R (R Z4752 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4758 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,(R Z5557 u87 87),Z1009,Z1009⟩,⟨Z2286,(R (R (R Z7075 u16 16) u44 44) u80 80),Z2286,Z2286⟩,Z3452⟩,⟨⟨Z158,(R Z4942 u84 84),Z158,Z158⟩,⟨Z1388,Z6024,Z1388,Z1388⟩,⟨Z2482,(R (R Z7459 u16 16) u80 80),Z2482,Z2482⟩,Z3672⟩,⟨⟨Z459,Z5133,Z459,Z459⟩,⟨(R u96 (R u88 Z1641 88) 96),Z6436,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7769 u44 44),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z3975 u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5332 u39 39) u84 84) u87 87) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 Z1906 109),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 Z3011 63),Z4247⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1172 u24 24),Z5619,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2318 109),(R Z7172 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3503⟩,⟨⟨(R u65 Z226 65),Z5019,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1427,(R (R Z6176 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u113 Z2514 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩,⟨⟨Z506,(R Z5198 u84 84),Z506,Z506⟩,⟨Z1735,(R Z6544 u44 44),Z1735,Z1735⟩,Z2787,(R Z4043 u72 72)⟩,⟨⟨Z722,(R (R (R Z5382 u39 39) u84 84) u103 103),Z722,Z722⟩,⟨Z1969,(R Z6856 u44 44),Z1969,Z1969⟩,(R u109 (R u93 Z3150 93) 109),(R Z4334 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4829 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1328,(R (R Z5753 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u45 Z2338 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3566⟩,⟨⟨(R Z298 u86 86),Z5071,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6308 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2532 49),Z7533,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3774⟩,⟨⟨Z548,(R Z5230 u87 87),Z548,Z548⟩,⟨Z1818,Z6624,Z1818,Z1818⟩,(R u120 (R u88 Z2885 88) 120),Z4123⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5435 u39 39) u86 86) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 Z2070 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u120 (R u96 Z3305 96) 120),Z4556⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1354,Z5960,Z1354,Z1354⟩,⟨(R u109 Z2409 109),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z5105 u87 87),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z6344 u16 16) u80 80),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2589 49),Z7706,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3864⟩,⟨⟨(R Z586 u16 16),Z5272,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1851,Z6704,Z1851,Z1851⟩,(R u60 (R u42 Z2962 42) 60),Z4167⟩,⟨⟨Z960,(R Z5494 u86 86),Z960,Z960⟩,⟨(R Z2211 u44 44),Z6963,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3352,(R (R Z4644 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4766 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1056 29),(R Z5572 u87 87),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3458⟩,⟨⟨Z164,(R Z4956 u86 86),Z164,Z164⟩,⟨Z1395,Z6080,Z1395,Z1395⟩,⟨(R Z2486 u80 80),(R (R Z7465 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3689⟩,⟨⟨Z471,(R (R Z5157 u39 39) u103 103),Z471,Z471⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6496,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2734,(R Z7776 u44 44),Z2734,Z2734⟩,(R (R Z3991 u72 72) u86 86)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5343 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1936,Z6793,Z1936,Z1936⟩,(R (R Z3048 u124 124) u127 127),(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4801 u72 72) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1278,(R (R Z5630 u39 39) u103 103),Z1278,Z1278⟩,⟨(R u109 Z2323 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3512⟩,⟨⟨Z255,Z5027,Z255,Z255⟩,⟨(R Z1434 u32 32),Z6216,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2518 113),Z7492,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R Z511 u106 106),(R Z5206 u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1761,Z6560,Z1761,Z1761⟩,(R (R (R Z2839 u87 87) u103 103) u127 127),Z4055⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5395 u39 39) u84 84) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1974,(R (R Z6868 u44 44) u64 64),Z1974,Z1974⟩,(R (R Z3181 u61 61) u64 64),(R Z4363 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4839 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1336,(R (R Z5766 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u109 Z2359 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3575⟩,⟨⟨Z303,(R (R (R Z5080 u39 39) u84 84) u103 103),Z303,Z303⟩,⟨(R u93 Z1489 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),(R Z7550 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3800⟩,⟨⟨Z556,Z5238,Z556,Z556⟩,⟨Z1824,(R Z6644 u44 44),Z1824,Z1824⟩,(R Z2916 u61 61),(R Z4131 u86 86)⟩,⟨⟨Z894,(R Z5448 u86 86),Z894,Z894⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z6943 u16 16) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,Z3318,Z4584⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4906 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1359,Z5980,Z1359,Z1359⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7442 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3639⟩,⟨⟨Z366,(R Z5110 u87 87),Z366,Z366⟩,⟨(R u93 Z1536 93),Z6360,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2605 113),(R Z7716 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3874⟩,⟨⟨Z593,Z5280,Z593,Z593⟩,⟨Z1858,(R (R Z6716 u16 16) u80 80),Z1858,Z1858⟩,(R (R Z2993 u106 106) u124 124),(R Z4194 u86 86)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5513 u39 39) u87 87) u103 103),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2219,Z7011,Z2219,Z2219⟩,Z3385,(R (R Z4737 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4775 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1113,Z5593,Z1113,Z1113⟩,⟨(R u45 Z2298 45),Z7089,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3464⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4971 u39 39) u87 87) u103 103),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1409,(R (R Z6110 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u113 Z2506 113),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3708⟩,⟨⟨(R u42 Z478 42),(R (R Z5166 u39 39) u103 103),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6510,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2754,Z7803,Z2754,Z2754⟩,(R Z4012 u72 72)⟩,⟨⟨(R Z693 u16 16),(R Z5353 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1945,Z6807,Z1945,Z1945⟩,(R u60 Z3054 60),(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4811 u72 72) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R Z5664 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7208 u44 44),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3531⟩,⟨⟨Z263,Z5049,Z263,Z263⟩,⟨(R u96 Z1451 96),Z6256,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u49 Z2523 49),(R Z7515 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩,⟨⟨Z522,(R (R (R Z5214 u39 39) u86 86) u103 103),Z522,Z522⟩,⟨(R Z1786 u39 39),(R Z6576 u44 44),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u120 (R u88 Z2875 88) 120),Z4087⟩,⟨⟨(R Z773 u80 80),(R (R Z5419 u86 86) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2041,Z6890,Z2041,Z2041⟩,Z3206,(R Z4386 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4847 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1344,(R (R Z5794 u39 39) u103 103),Z1344,Z1344⟩,⟨(R Z2381 u106 106),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3585⟩,⟨⟨Z314,(R Z5089 u86 86),Z314,Z314⟩,⟨(R u93 Z1499 93),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2557 113),Z7586,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩,⟨⟨Z562,Z5245,Z562,Z562⟩,⟨Z1831,Z6660,Z1831,Z1831⟩,Z2946,Z4151⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5468 u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R (R u42 Z2157 42) u44 44),Z6948,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,Z3327,Z4599⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4913 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z5996,Z1369,Z1369⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3645⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5118,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6408,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2615 113),(R Z7741 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3878⟩,⟨⟨Z601,(R (R Z5290 u39 39) u103 103),Z601,Z601⟩,⟨Z1863,Z6742,Z1863,Z1863⟩,(R Z2997 u106 106),Z4207⟩,⟨⟨Z992,(R Z5526 u87 87),Z992,Z992⟩,⟨Z2224,Z7039,Z2224,Z2224⟩,Z3395,(R (R (R Z4743 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4784 u72 72) u84 84) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1119 u24 24),Z5611,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7099,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3489⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4981,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u60 Z1417 60),Z6132,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2510 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩,⟨⟨Z496,Z5185,Z496,Z496⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6528,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2763 120),Z7815,(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R (R (R Z4017 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5374 u39 39) u84 84) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1961,Z6840,Z1961,Z1961⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4821 u72 72) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,(R (R Z5682 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z7299 u16 16) u80 80),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3540⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z5064,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u29 Z1471 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2527 49),Z7522,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3767⟩,⟨⟨Z539,(R Z5223 u87 87),Z539,Z539⟩,⟨(R Z1813 u103 103),Z6608,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 (R u88 Z2881 88) 120),Z4099⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5426 u86 86) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6910 u44 44),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4462⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4866 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1349,(R (R Z5823 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u45 Z2386 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3594⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5096 u86 86),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1508 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2579 49),(R Z7611 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3858⟩,⟨⟨Z567,Z5253,Z567,Z567⟩,⟨Z1845,Z6676,Z1845,Z1845⟩,(R u42 Z2956 42),Z4156⟩,⟨⟨(R Z934 u86 86),(R Z5479 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6953,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,Z3335,(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,Z4927,Z141,Z141⟩,⟨Z1382,Z6008,Z1382,Z1382⟩,⟨Z2472,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2472,Z2472⟩,Z3653⟩,⟨⟨(R u65 Z434 65),Z5125,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6424 u44 44),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u60 Z2637 60),(R Z7748 u44 44),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3882⟩,⟨⟨Z611,(R (R Z5318 u84 84) u86 86),Z611,Z611⟩,⟨Z1867,(R (R Z6780 u16 16) u80 80),Z1867,Z1867⟩,(R u63 (R u60 Z3004 60) 63),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨Z999,(R Z5549 u87 87),Z999,Z999⟩,⟨Z2241,(R (R Z7069 u16 16) u80 80),Z2241,Z2241⟩,Z3427,(R (R Z4753 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4759 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1010 u24 24),(R (R (R Z5560 u39 39) u87 87) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7076 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3454⟩,⟨⟨Z159,(R (R (R Z4944 u39 39) u84 84) u103 103),Z159,Z159⟩,⟨Z1389,(R Z6028 u64 64),Z1389,Z1389⟩,⟨(R Z2483 u80 80),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3674⟩,⟨⟨Z465,Z5148,Z465,Z465⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6440,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2682 49),Z7770,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z3979 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5335 u84 84) u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1924,(R (R Z6787 u16 16) u80 80),Z1924,Z1924⟩,(R u63 Z3018 63),(R (R Z4254 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4797 u72 72) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,Z5623,Z1254,Z1254⟩,⟨(R u109 Z2319 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩,⟨⟨(R u65 Z232 65),(R (R Z5021 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1428 60),Z6180,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2515 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩,⟨⟨(R Z507 u106 106),(R Z5199 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1750,Z6548,Z1750,Z1750⟩,(R u63 Z2802 63),(R Z4044 u72 72)⟩,⟨⟨Z724,(R Z5385 u84 84),Z724,Z724⟩,⟨Z1971,Z6857,Z1971,Z1971⟩,(R u109 (R u93 Z3151 93) 109),(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1329,Z5756,Z1329,Z1329⟩,⟨(R u45 Z2339 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3569⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z5073 u84 84) u86 86),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u93 Z1484 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),(R Z7546 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3793⟩,⟨⟨Z550,(R Z5233 u87 87),Z550,Z550⟩,⟨Z1819,(R Z6632 u44 44),Z1819,Z1819⟩,(R u120 (R u88 Z2886 88) 120),(R Z4126 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5438 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u120 Z2073 120),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u96 Z3306 96),(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R (R Z5970 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2412 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3632⟩,⟨⟨Z354,(R Z5106 u87 87),Z354,Z354⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2591 49),Z7707,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5275,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1853,(R Z6705 u64 64),Z1853,Z1853⟩,(R u42 Z2965 42),Z4183⟩,⟨⟨Z962,(R Z5501 u86 86),Z962,Z962⟩,⟨(R Z2212 u44 44),Z6989,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3357,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4769 u72 72) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1057 29),(R Z5579 u87 87),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2293 u124 124),Z7082,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3460⟩,⟨⟨Z165,(R (R (R Z4958 u39 39) u86 86) u103 103),Z165,Z165⟩,⟨Z1402,Z6084,Z1402,Z1402⟩,⟨(R Z2487 u80 80),(R (R Z7466 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3690⟩,⟨⟨(R u42 Z472 42),Z5159,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2744,(R (R Z7781 u44 44) u64 64),Z2744,Z2744⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5346 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1937,Z6795,Z1937,Z1937⟩,(R Z3049 u124 124),(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4803 u72 72) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),Z5638,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2325 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3527⟩,⟨⟨Z259,(R (R Z5030 u39 39) u103 103),Z259,Z259⟩,⟨(R u96 Z1440 96),Z6224,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2519 113),(R Z7494 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨Z512,(R (R Z5208 u86 86) u87 87),Z512,Z512⟩,⟨(R Z1762 u106 106),Z6564,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u120 Z2868 120),(R Z4062 u86 86)⟩,⟨⟨Z750,(R Z5403 u84 84),Z750,Z750⟩,⟨Z1975,(R Z6873 u64 64),Z1975,Z1975⟩,(R (R Z3182 u61 61) u64 64),(R Z4364 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4840 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,Z5781,Z1341,Z1341⟩,⟨(R u109 Z2363 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3577⟩,⟨⟨Z305,(R Z5082 u84 84),Z305,Z305⟩,⟨(R u93 Z1492 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),(R Z7556 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3811⟩,⟨⟨Z557,(R (R Z5239 u39 39) u103 103),Z557,Z557⟩,⟨Z1825,(R Z6648 u44 44),Z1825,Z1825⟩,(R u113 Z2921 113),(R Z4132 u86 86)⟩,⟨⟨Z900,(R Z5449 u86 86),Z900,Z900⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6944 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,Z3319,(R (R Z4589 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4907 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,Z5986,Z1360,Z1360⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3641⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5113 u87 87),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1553,Z6389,Z1553,Z1553⟩,⟨(R u113 Z2612 113),(R Z7722 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3875⟩,⟨⟨Z594,Z5283,Z594,Z594⟩,⟨Z1859,(R Z6730 u64 64),Z1859,Z1859⟩,(R Z2994 u124 124),(R Z4198 u87 87)⟩,⟨⟨(R Z986 u84 84),(R Z5516 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2220,(R (R Z7021 u44 44) u64 64),Z2220,Z2220⟩,Z3392,(R Z4738 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5596,Z1114,Z1114⟩,⟨(R u45 Z2302 45),Z7092,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3465⟩,⟨⟨(R Z189 u72 72),(R Z4973 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1412,(R (R Z6112 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u113 Z2507 113),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3710⟩,⟨⟨(R u42 Z479 42),(R (R Z5167 u39 39) u103 103),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6512,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2755 u56 56),Z7809,(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R Z4014 u72 72)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5355 u39 39) u84 84) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1946,Z6812,Z1946,Z1946⟩,(R u60 Z3056 60),(R (R (R Z4282 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4814 u72 72) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,Z5666,Z1309,Z1309⟩,⟨(R u45 Z2331 45),Z7209,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3533⟩,⟨⟨Z267,(R Z5058 u86 86),Z267,Z267⟩,⟨(R (R Z1463 u84 84) u124 124),Z6260,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u49 Z2524 49),Z7516,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩,⟨⟨Z530,(R Z5216 u86 86),Z530,Z530⟩,⟨(R Z1788 u39 39),Z6580,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 (R u88 Z2876 88) 120),Z4088⟩,⟨⟨(R Z774 u80 80),(R (R Z5422 u86 86) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2043,(R Z6900 u64 64),Z2043,Z2043⟩,Z3207,(R (R (R Z4390 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4859 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1345,Z5802,Z1345,Z1345⟩,⟨Z2382,(R (R Z7412 u16 16) u80 80),Z2382,Z2382⟩,Z3589⟩,⟨⟨(R Z322 u39 39),(R Z5090 u86 86),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1505 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),(R Z7587 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩,⟨⟨Z563,Z5249,Z563,Z563⟩,⟨Z1834,Z6664,Z1834,Z1834⟩,(R u60 Z2947 60),Z4152⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R Z5473 u39 39) u86 86) u103 103),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6949,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,Z3331,Z4615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4915,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,Z6000,Z1370,Z1370⟩,⟨Z2466,(R (R Z7447 u16 16) u80 80),Z2466,Z2466⟩,Z3647⟩,⟨⟨Z406,(R (R Z5119 u39 39) u103 103),Z406,Z406⟩,⟨(R u29 Z1567 29),Z6412,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),Z7742,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3879⟩,⟨⟨Z605,Z5298,Z605,Z605⟩,⟨Z1864,(R Z6747 u64 64),Z1864,Z1864⟩,(R (R Z2998 u106 106) u124 124),Z4215⟩,⟨⟨Z993,(R Z5527 u87 87),Z993,Z993⟩,⟨Z2225,(R (R Z7053 u16 16) u80 80),Z2225,Z2225⟩,Z3397,(R Z4749 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4787 u72 72) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1121 u24 24),Z5612,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2313 109),Z7101,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3491⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4986,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1421,Z6140,Z1421,Z1421⟩,⟨(R u113 Z2511 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩,⟨⟨Z497,(R (R Z5193 u84 84) u86 86),Z497,Z497⟩,⟨Z1712,(R Z6532 u64 64),Z1712,Z1712⟩,⟨(R u120 Z2771 120),(R Z7820 u44 44),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z719 u80 80),(R Z5376 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1962,(R Z6841 u44 44),Z1962,Z1962⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z4314 u86 86) u87 87)⟩⟩,⟨⟨⟨Z61,(R (R Z4824 u72 72) u87 87),Z61,Z61⟩,⟨Z1322,(R (R Z5685 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u45 (R u42 Z2335 42) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3542⟩,⟨⟨(R Z295 u72 72),(R (R Z5065 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1473 29),(R (R Z6297 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2528 49),(R Z7524 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3769⟩,⟨⟨Z543,(R Z5226 u87 87),Z543,Z543⟩,⟨(R Z1814 u103 103),Z6612,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 (R u88 Z2882 88) 120),Z4115⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5429 u86 86) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6932 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4464⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1350,(R (R Z5826 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3595⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R Z5097 u86 86),(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R u29 Z1509 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2586 49),(R Z7622 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3859⟩,⟨⟨Z568,Z5256,Z568,Z568⟩,⟨Z1846,Z6677,Z1846,Z1846⟩,(R u60 (R u42 Z2958 42) 60),(R (R Z4158 u39 39) u103 103)⟩,⟨⟨Z936,(R (R (R Z5482 u39 39) u86 86) u103 103),Z936,Z936⟩,⟨Z2189,Z6954,Z2189,Z2189⟩,Z3337,(R (R Z4631 u39 39) u103 103)⟩⟩,⟨⟨⟨Z147,(R (R Z4929 u39 39) u103 103),Z147,Z147⟩,⟨Z1383,Z6012,Z1383,Z1383⟩,⟨Z2473,(R (R Z7453 u16 16) u80 80),Z2473,Z2473⟩,Z3654⟩,⟨⟨(R u65 Z440 65),Z5129,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6426,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u60 Z2648 60),(R (R Z7753 u44 44) u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3883⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z5319 u39 39) u84 84) u86 86) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1868,(R (R Z6782 u16 16) u80 80),Z1868,Z1868⟩,(R u63 (R u60 Z3005 60) 63),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z1003,(R (R (R Z5551 u39 39) u87 87) u103 103),Z1003,Z1003⟩,⟨Z2273,(R (R Z7071 u16 16) u80 80),Z2273,Z2273⟩,Z3433,(R (R Z4754 u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4760 u39 39) u72 72) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1011 u24 24),(R (R (R Z5561 u39 39) u87 87) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z2290 u106 106),(R (R Z7079 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3455⟩,⟨⟨Z160,(R Z4947 u84 84),Z160,Z160⟩,⟨Z1391,(R (R Z6042 u16 16) u80 80),Z1391,Z1391⟩,⟨(R Z2484 u80 80),(R (R (R Z7461 u16 16) u44 44) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3675⟩,⟨⟨(R u42 Z466 42),(R (R Z5149 u39 39) u103 103),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6444,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2714 113),Z7771,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z3983 u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5338 u84 84) u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1925,(R (R Z6791 u16 16) u80 80),Z1925,Z1925⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4256 u84 84) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4799 u72 72) u86 86) u87 87),Z35,Z35⟩,⟨(R u29 Z1255 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2320 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩,⟨⟨(R u65 Z233 65),Z5023,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 Z1429 60),Z6192,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2516 113),Z7490,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3737⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5200 u39 39) u84 84) u103 103),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1759 u106 106),Z6552,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u63 Z2805 63),Z4050⟩,⟨⟨(R Z745 u16 16),(R Z5388 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1972,(R Z6862 u64 64),Z1972,Z1972⟩,Z3158,(R (R (R Z4338 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4833 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1330,Z5759,Z1330,Z1330⟩,⟨(R u109 Z2357 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3570⟩,⟨⟨Z300,(R Z5075 u84 84),Z300,Z300⟩,⟨(R u93 Z1485 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),(R Z7548 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩,⟨⟨Z551,Z5235,Z551,Z551⟩,⟨Z1821,(R Z6636 u44 44),Z1821,Z1821⟩,(R u120 Z2887 120),(R Z4128 u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5441 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6940 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u120 (R u96 Z3310 96) 120),(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,(R (R Z5972 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2421 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩,⟨⟨Z357,(R (R (R Z5107 u39 39) u87 87) u103 103),Z357,Z357⟩,⟨(R u93 Z1532 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2603 113),(R Z7711 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3868⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5277 u39 39) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1854,(R Z6708 u64 64),Z1854,Z1854⟩,Z2979,Z4184⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5511 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z2214 u44 44),(R Z7000 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3359,(R Z4733 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4771 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5589,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7084,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3462⟩,⟨⟨Z166,(R Z4961 u86 86),Z166,Z166⟩,⟨Z1407,Z6092,Z1407,Z1407⟩,⟨(R u49 Z2490 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3691⟩,⟨⟨(R u42 Z475 42),Z5160,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2752,(R Z7797 u44 44),Z2752,Z2752⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨Z671,(R Z5347 u84 84),Z671,Z671⟩,⟨Z1940,Z6800,Z1940,Z1940⟩,(R (R Z3050 u124 124) u127 127),(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4805 u39 39) u72 72) u86 86) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),Z5645,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3528⟩,⟨⟨Z261,(R (R Z5031 u39 39) u103 103),Z261,Z261⟩,⟨Z1442,(R Z6232 u64 64),Z1442,Z1442⟩,⟨(R u113 Z2521 113),Z7495,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩,⟨⟨Z518,(R Z5212 u86 86),Z518,Z518⟩,⟨(R Z1763 u106 106),(R Z6568 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u120 (R u88 Z2870 88) 120),Z4083⟩,⟨⟨(R Z771 u80 80),(R Z5410 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1976,(R (R Z6886 u16 16) u80 80),Z1976,Z1976⟩,(R Z3183 u61 61),(R Z4370 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1342,(R (R Z5790 u39 39) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2364 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3578⟩,⟨⟨Z306,(R Z5083 u84 84),Z306,Z306⟩,⟨(R u93 Z1495 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2555 113),Z7580,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3813⟩,⟨⟨Z560,Z5241,Z560,Z560⟩,⟨Z1828,(R (R Z6652 u44 44) u64 64),Z1828,Z1828⟩,(R u113 Z2928 113),(R Z4134 u87 87)⟩,⟨⟨Z906,(R Z5464 u86 86),Z906,Z906⟩,⟨(R u45 Z2095 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3320,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4911,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1362,Z5988,Z1362,Z1362⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3642⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5115,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),Z6392,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),Z7733,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3876⟩,⟨⟨Z599,(R (R Z5286 u39 39) u103 103),Z599,Z599⟩,⟨Z1860,(R (R Z6733 u16 16) u80 80),Z1860,Z1860⟩,(R (R Z2995 u106 106) u124 124),Z4202⟩,⟨⟨(R Z988 u87 87),(R Z5523 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2222,(R Z7030 u64 64),Z2222,Z2222⟩,Z3393,(R Z4741 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4779 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1116 u24 24),Z5608,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2303 45),Z7093,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3467⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4974 u87 87),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1413,Z6120,Z1413,Z1413⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3712⟩,⟨⟨Z486,(R (R Z5170 u39 39) u103 103),Z486,Z486⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2757 u56 56),(R Z7811 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4015 u72 72)⟩,⟨⟨(R Z695 u16 16),(R Z5358 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1948,(R Z6817 u64 64),Z1948,Z1948⟩,(R u60 Z3061 60),(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4817 u72 72) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1310,(R (R Z5672 u39 39) u103 103),Z1310,Z1310⟩,⟨(R u45 Z2332 45),Z7245,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3536⟩,⟨⟨Z282,Z5060,Z282,Z282⟩,⟨(R u29 Z1468 29),Z6264,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2525 49),Z7519,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩,⟨⟨Z531,(R Z5217 u86 86),Z531,Z531⟩,⟨Z1789,Z6592,Z1789,Z1789⟩,(R u120 Z2877 120),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z776,(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),Z776,Z776⟩,⟨Z2045,(R (R Z6902 u16 16) u80 80),Z2045,Z2045⟩,Z3208,(R (R (R Z4392 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1347,Z5805,Z1347,Z1347⟩,⟨(R u45 Z2383 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨(R Z325 u39 39),(R Z5092 u86 86),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1506 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2576 49),Z7589,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3841⟩,⟨⟨Z564,(R (R Z5250 u39 39) u103 103),Z564,Z564⟩,⟨Z1837,Z6668,Z1837,Z1837⟩,(R u60 Z2950 60),Z4154⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5475 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6950,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,Z3333,Z4616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4916,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,(R Z6004 u44 44),Z1380,Z1380⟩,⟨Z2467,(R (R Z7450 u16 16) u80 80),Z2467,Z2467⟩,Z3649⟩,⟨⟨(R u1 Z408 1),Z5121,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6416,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2617 113),Z7743,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3880⟩,⟨⟨Z606,Z5305,Z606,Z606⟩,⟨Z1865,(R Z6763 u64 64),Z1865,Z1865⟩,Z2999,Z4218⟩,⟨⟨Z997,(R Z5530 u87 87),Z997,Z997⟩,⟨Z2239,Z7054,Z2239,Z2239⟩,Z3399,(R Z4751 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4789 u72 72) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5615,Z1167,Z1167⟩,⟨(R u109 Z2315 109),(R Z7151 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩,⟨⟨(R u1 Z195 1),Z4997,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 Z1422 60),Z6148,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2512 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩,⟨⟨Z499,(R (R Z5194 u84 84) u87 87),Z499,Z499⟩,⟨(R u42 Z1723 42),Z6536,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u120 Z2774 120),(R Z7830 u44 44),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z720 u80 80),(R Z5377 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1963,Z6848,Z1963,Z1963⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4826 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,Z5693,Z1323,Z1323⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z7398 u16 16) u80 80),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3559⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z5067,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1475 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2529 49),Z7525,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3771⟩,⟨⟨Z544,(R (R (R Z5227 u39 39) u87 87) u103 103),Z544,Z544⟩,⟨Z1815,Z6616,Z1815,Z1815⟩,(R u120 Z2883 120),Z4116⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5433 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2067,(R (R Z6933 u16 16) u80 80),Z2067,Z2067⟩,(R u63 (R Z3237 u61 61) 63),Z4492⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4871 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1351,(R (R Z5830 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u45 Z2395 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3596⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R Z5100 u86 86),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨(R u29 Z1510 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2587 49),(R Z7632 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3860⟩,⟨⟨Z573,Z5268,Z573,Z573⟩,⟨Z1848,Z6680,Z1848,Z1848⟩,(R u60 Z2959 60),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨Z941,(R (R (R Z5483 u39 39) u86 86) u103 103),Z941,Z941⟩,⟨Z2209,Z6955,Z2209,Z2209⟩,Z3339,(R (R Z4632 u39 39) u103 103)⟩⟩,⟨⟨⟨Z152,Z4931,Z152,Z152⟩,⟨Z1384,Z6016,Z1384,Z1384⟩,⟨Z2475,(R (R (R Z7454 u16 16) u44 44) u80 80),Z2475,Z2475⟩,Z3656⟩,⟨⟨(R u65 Z441 65),(R (R Z5130 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1591 93),Z6428,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2651 u56 56),Z7754,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3885⟩,⟨⟨(R Z616 u80 80),(R (R Z5322 u84 84) u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1870,(R (R Z6783 u16 16) u80 80),Z1870,Z1870⟩,(R u63 (R u60 Z3006 60) 63),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z1004,(R Z5553 u87 87),Z1004,Z1004⟩,⟨Z2275,(R (R Z7073 u16 16) u80 80),Z2275,Z2275⟩,Z3434,(R Z4755 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20012 ok20012)
