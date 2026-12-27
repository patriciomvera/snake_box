import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s34361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 954848893110747164) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 8265042165009354391606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 17181868148) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 105564056256576) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 6346436651858344083484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 16846028880) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 1153030366324899862) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657363) (lf 1008906383028650038) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 7895981175048344272936) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933445) (lf 1130533262130511942) (lf 5704933445) (lf 5704933445)) (node (lf 17249001717) (lf 1044931881714122790) (lf 17249001717) (lf 17249001717))) (node (node (lf 14899396750) (lf 6420169578360718196752) (lf 14899396750) (lf 14899396750)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403)) (node (lf 3277089) (lf 1153055658313941062) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 864785696656195628) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 109964048269376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1153011673955860492) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7084346957107568115856) (lf 9371720694350722990108) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8707854107422429315212) (lf 1130504671472320532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630382) (lf 114361021104160) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6641530511650192507012) (lf 954873085252239432) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 9371810772940340330536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 81373255860236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 936856486444400708) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 92368640737296) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 7896107279136445759534) (lf 12684992669) (lf 12684992669)) (node (lf 1008927826794610844) (lf 12349472824) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 864790094702706740) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 7896161336625625464904) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 1062927584633028622) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 918826693899681832) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 7084369465202851627036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 138005084799008) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 1071964470836232224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 14228414548) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107875993) (lf 7084360466799689891884) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108007568553951430) (lf 108861583835156) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099734106302) (lf 1071986465498316908) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113757855906) (lf 7822230214356251344912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564847) (lf 7822239241346715402292) (lf 1564847) (lf 1564847)) (node (lf 6510223393) (lf 134152767569976) (lf 6510223393) (lf 6510223393)) (lf 3391803))) (node (node (node (lf 13624254603) (lf 900799095143686160) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 1008911879848591424) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 630859) (lf 139652204838996) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 9002758786880050085908) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 8265060165114212745244) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085524113) (lf 101166881923128) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826975031351) (lf 140753863868448) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 221195) (lf 17047249022) (lf 221195) (lf 221195)) (node (lf 499755) (lf 105564659515436) (lf 499755) (lf 499755)) (node (lf 761883) (lf 12348489760) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 1153051259327840312) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 8265060158517142978576) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 112162266251316) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 17181491270) (lf 1892581) (lf 1892581)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 828759099802173604) (lf 1144000077460652060) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125907840344261) (lf 8265060179407863906358) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 738667307118886924) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 112160387203139) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715618958) (lf 7527028272577902870556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 16846323828) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960495) (lf 1071946878649925664) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525670547) (lf 954868679756505152) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 6715425583125804515368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 1130531063778312272) (lf 5704818709) (lf 5704818709)) (node (lf 17249001657) (lf 8781478932684030279718) (lf 17249001657) (lf 17249001657))) (node (node (lf 35736342732817) (lf 7379400270195359711248) (lf 35736342732817) (lf 35736342732817)) (node (lf 1548349) (lf 7822239238048180518958) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 17181212708) (lf 6510321749) (lf 6510321749)) (node (lf 3260709) (lf 9076870055333542608976) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 963864888458526764) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 9371864829330008408128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1062946278478807052) (lf 1892455) (lf 1892455))) (node (node (lf 3154255887) (lf 954848888547205148) (lf 3154255887) (lf 3154255887)) (node (lf 864788446912512144) (lf 7822203199355556839452) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 7449698375) (lf 140747421474836) (lf 7449698375) (lf 7449698375)) (node (lf 7449944145) (lf 135251742343200) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813353) (lf 7896125290236420390952) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 127552744914956) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 1044943977013116998) (lf 2056435) (lf 2056435))) (node (node (lf 88255274378863047984037892) (lf 7822194185559232315408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 7896125293534955274286) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 15570698344) (lf 8523620447) (lf 8523620447)) (lf 3522863))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 1008905282778824756) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094345) (lf 123158724870216) (lf 7047094345) (lf 7047094345)) (node (lf 15503777959) (lf 8707800029585975410702) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389081661512728588) (lf 11275624488) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864357) (lf 100066027552796) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 1130504672546062372) (lf 6510223377) (lf 6510223377)) (node (lf 1675403390463148084) (lf 140750776483872) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 14429642887) (lf 1008923975214694486) (lf 14429642887) (lf 14429642887)) (node (lf 106115288703129) (lf 98967589650476) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 135249863294996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249067233) (lf 140753998577782) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368103) (lf 7822239221555506102288) (lf 1368103) (lf 1368103)) (node (lf 35738222010401) (lf 7527136372163099492404) (lf 35738222010401) (lf 35738222010401)) (node (lf 1153045214564942032) (lf 127556503011396) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375425))) (node (node (node (lf 1155085) (lf 963877532305375248) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 1008916277895102536) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772246155) (lf 2056219) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1153030366190682132) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 8265096193911231774748) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329702032) (lf 138004279984232) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783987) (lf 1044931881579905060) (lf 17114783987) (lf 17114783987))) (node (node (lf 85837127663781805736280084) (lf 783709907710230544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1007679) (lf 109962706092076) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 15570108448) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 1153030369411907652) (lf 3375377) (lf 3375377))) (node (node (lf 8486322021408760414342) (lf 9371900831738748370960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231119024) (lf 9371900851529957670964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 17181573200) (lf 1876131) (lf 1876131)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 1044936280432255140) (lf 864783497632940072) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 125907571875973) (lf 9371900852629469298742) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 882782497342226444) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 117657945423939) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524526737) (lf 9371702679952213475356) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960662733) (lf 2097403) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960495) (lf 96768163627040) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525703317) (lf 1008913531800387648) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 7084369471799921393704) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 1130538760359821392) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443580601) (lf 1153052357631524902) (lf 16443580601) (lf 16443580601))) (node (node (lf 1297089471455658000) (lf 85771570872336) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 108862791794726) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 1153052362329145452) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 819750799894036526) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035945575462789314) (lf 8265105220901695832128) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 8781587004781436207116) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956875) (lf 1008895937198424092) (lf 9731956875) (lf 9731956875)) (node (lf 3557187603) (lf 7084360458003596869660) (lf 3557187603) (lf 3557187603)) (node (lf 12322920481182422974478) (lf 11812167712) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7986913395) (lf 1044936275599491104) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893331) (lf 963882476215304259) (lf 10268893331) (lf 10268893331)) (node (lf 1405158271937314856) (lf 9371900844932887904296) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 7986667543) (lf 17181016076) (lf 7986667543) (lf 7986667543)) (node (lf 14093884496544902529086) (lf 1044949474571255888) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 95119098552453) (lf 7084333429808762830864) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 116559910174766) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 16510222454) (lf 15101321431) (lf 15101321431)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 963870386016665654) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 9371900864724097204300) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 828743699054985236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697059469) (lf 810742501865848876) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337380) (lf 7822284264148849655836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 1130538757407031332) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 1098992666072973344) (lf 16443662517) (lf 16443662517))) (node (node (lf 101165338640532) (lf 1144031966183538774) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 7896026213243641315372) (lf 12416622745) (lf 12416622745)) (node (lf 6510256201) (lf 11812388886) (lf 6510256201) (lf 6510256201)) (node (lf 141304291655872) (lf 1153029269094957112) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 88859811084653856798556166) (lf 7527136352371890192400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702560) (lf 105565196386356) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 140752589668560) (lf 135253084520516) (lf 140752589668560) (lf 140752589668560)) (lf 3506497))) (node (node (node (lf 24740957888517) (lf 13087408144) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318524477583) (lf 13691453516) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 16845553686) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 936831191234117654) (lf 7315693613) (lf 7315693613))) (node (node (lf 945853788350218387) (lf 1008905283517022260) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 9371909845535072895004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718232147) (lf 138004682637422) (lf 7718232147) (lf 7718232147)) (node (lf 17114783959) (lf 140749300858916) (lf 17114783959) (lf 17114783959))) (node (node (lf 103364630315148) (lf 900803498022076432) (lf 103364630315148) (lf 103364630315148)) (node (lf 94905178124558540946620442) (lf 112161729380396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 2097184) (lf 1827037) (lf 1827037)) (node (lf 3522835) (lf 8707908145663846449220) (lf 3522835) (lf 3522835))) (node (node (lf 57727112241189) (lf 756690509506084892) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 9371954894725486215220) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 135255500439656) (lf 1892515) (lf 1892515)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1008898685709058088) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 9371954895824997842998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1098955282677235724) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 1597592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766697) (lf 7527046286976412385308) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898132676) (lf 140754333827084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663206) (lf 1107976775717404704) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626117) (lf 1144019869408149568) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 7822284270745919422504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 140754334613612) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753999134904) (lf 1044936280431722552) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1368227) (lf 6715371526736136437776) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 7896071250339426730030) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 130853024677926) (lf 15101304989) (lf 15101304989)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3277173) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1008901984243941422) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 9371954901322555981888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 738668406630514702) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745239183) (lf 13087506460) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 7896017197248293535772) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 138001057775648) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 1107986671322202144) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 13691805772) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 139649252048936) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 17181032462) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358953199) (lf 140751448440912) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413499013) (lf 95667175669776) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 123156980039726) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 114361557975096) (lf 1827031) (lf 1827031)) (lf 3178809))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 900825488791502912) (lf 25841409253391) (lf 25841409253391)) (node (lf 127556839325892) (lf 139651667968076) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638241449) (lf 1098959680723746836) (lf 15638241449) (lf 15638241449))) (node (node (lf 114358941237388) (lf 963877534184423468) (lf 114358941237388) (lf 114358941237388)) (node (lf 99517816152213) (lf 7896107269240841109532) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 1130517866820010022) (lf 6510223377) (lf 6510223377)) (node (lf 134705544077493) (lf 1071986461069115424) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12349284502) (lf 15033983072) (lf 12349284502) (lf 12349284502)) (node (lf 12416524441) (lf 7527136367765052981292) (lf 12416524441) (lf 12416524441)) (node (lf 189122443116616) (lf 17181098006) (lf 189122443116616) (lf 189122443116616)) (node (lf 3318163) (lf 8781587028970692018232) (lf 3318163) (lf 3318163))) (node (node (lf 127005338443943) (lf 8265042144118633463824) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557171377) (lf 109963242962996) (lf 106115557171377) (lf 106115557171377)) (node (lf 827427) (lf 129755660517446) (lf 827427) (lf 827427)) (lf 3227973))) (node (node (node (lf 86321394720907) (lf 92369916723240) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403519221903) (lf 14362542166) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 2056368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 936845489583292438) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 864791188510081078) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 6641602578033813061672) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1130534360702631992) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 1153022670682914852) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282651824268) (lf 10201726992) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2056381) (lf 116559775957036) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 107763145932836) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 8781587036667273412678) (lf 3391773) (lf 3391773))) (node (node (lf 101716168335525) (lf 819740904289386524) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 135255768875116) (lf 1990851) (lf 1990851)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 128104984289445) (lf 963856092365504540) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 109963377180726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 17181884534) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 107215269855296) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 6420223628153316507676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 16846225512) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307430383788) (lf 96768029392928) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516071190675) (lf 12215148598) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 94569274638376) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433491) (lf 1130534361642156102) (lf 7852433491) (lf 7852433491)) (node (lf 16577896681) (lf 1071953479478394918) (lf 16577896681) (lf 16577896681))) (node (node (lf 14899724438) (lf 6641530507245635469328) (lf 14899724438) (lf 14899724438)) (node (lf 2056371) (lf 139649520484396) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 130852890460196) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 1153056757825585222) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 900814493675225132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7822338327135587500096) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 792724803277864972) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582788) (lf 864780749122306076) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 864788446912544936) (lf 6715398554930970476572) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8707854109071898083468) (lf 1130512368053829652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 129754184122400) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822122132367603810436) (lf 963880284506996808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 7822320299542938452008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 9395503116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040507) (lf 1044942877501489220) (lf 1040507) (lf 1040507))) (node (node (lf 24741763391493) (lf 9371702673355143708688) (lf 24741763391493) (lf 24741763391493)) (node (lf 864795044384964764) (lf 109962840309806) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826911) (lf 13154779204) (lf 1826911) (lf 1826911)) (lf 3408175))) (node (node (node (lf 4764852231) (lf 3342711) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 900818891721736244) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 116561655005256) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 1107963581577822222) (lf 16040911015) (lf 16040911015))) (node (node (lf 18143082831885) (lf 954870334661230632) (lf 18143082831885) (lf 18143082831885)) (node (lf 1482805) (lf 7822239228152575868956) (lf 1482805) (lf 1482805)) (node (lf 663625) (lf 17181925408) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 1098986069003108384) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 14227767363) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 7527082324569524437036) (lf 12416639145) (lf 12416639145)) (node (lf 999917328870719638) (lf 114359142055956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099733975230) (lf 140753327489132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412490009117514285188) (lf 98965710602256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 8264961099116549947444) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600452128) (lf 17181376568) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3473723))) (node (node (node (lf 11476787339) (lf 900827137522073616) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 12886147136) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 876619) (lf 123159664394326) (lf 876619) (lf 876619)) (node (lf 15906726091) (lf 7674674278363839266836) (lf 15906726091) (lf 15906726091))) (node (node (lf 82814444134824463330082835) (lf 864786796906020910) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 112160655638556) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 138001058758712) (lf 123159329734856) (lf 123159329734856)) (node (lf 65427854778423) (lf 140753998102560) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1286173) (lf 702645114417414160) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 9371810775139363586092) (lf 516147) (lf 516147)) (node (lf 778315) (lf 13153894432) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 9076870042139403075640) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 112159850332176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9445602264933595545776) (lf 9371864822732938641460) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 127557308317776) (lf 1925349) (lf 1925349)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957412) (lf 783718704340123688) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 112713432342661) (lf 112162400469046) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 747674506507845644) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 116559172534356) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 7822176177757792567324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 16846340214) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040495) (lf 1098968476816801824) (lf 1040495) (lf 1040495))) (node (node (lf 117110136283283) (lf 954870336271843392) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 7379508369780556333096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852433429) (lf 1071971067906097179) (lf 7852433429) (lf 7852433429)) (node (lf 16577798329) (lf 8781541983078813581350) (lf 16577798329) (lf 16577798329))) (node (node (lf 53328528777233) (lf 7526974222785304559632) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362575925) (lf 7896026214343152943150) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 11812519974) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 1153052360450097232) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 1008900884732313644) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023060679) (lf 7896161332227578953792) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 140749300662284) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154239499) (lf 963859940924637212) (lf 3154239499) (lf 3154239499)) (node (lf 864788446778294416) (lf 7895990175650529263644) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 7449665551) (lf 1130493676490096662) (lf 7449665551) (lf 7449665551)) (node (lf 7315726417) (lf 17181311008) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822230220957885309060) (lf 13423370312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558569) (lf 112161460944936) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839151175) (lf 129751768203276) (lf 5839151175) (lf 5839151175)) (node (lf 2056427) (lf 1071965574777389126) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414891845003001860) (lf 94567664025616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 112161863598126) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 15839133804) (lf 778327) (lf 778327)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 12080840756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 139651399532616) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 8781713106670514438158) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023081257508878) (lf 13087604776) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 64325255864341) (lf 9371765730346996776988) (lf 64325255864341) (lf 64325255864341)) (node (lf 663569) (lf 1130512369127571492) (lf 663569) (lf 663569)) (node (lf 13724904574675183108148) (lf 1044949469739221024) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14429905047) (lf 14362632278) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 9371756731943835041836) (lf 12953526453) (lf 12953526453)) (node (lf 6510272597) (lf 17181081620) (lf 6510272597) (lf 6510272597)) (node (lf 17249067201) (lf 7305793459875714990136) (lf 17249067201) (lf 17249067201))) (node (node (lf 30239724216359) (lf 100065222246416) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806208975238779568160) (lf 7822284277342989189172) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709958095056) (lf 129755526299716) (lf 123709958095056) (lf 123709958095056)) (lf 3408193))) (node (node (node (lf 24740957921293) (lf 1008895936393117712) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 13423018056) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 16845471756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 9002947938064399990804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 116558702215196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 138004548419692) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880279) (lf 1062946280089419812) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 810731505474502672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 417835) (lf 7822338316140471222316) (lf 417835) (lf 417835)) (node (lf 1007691) (lf 15838576672) (lf 1007691) (lf 1007691)) (node (lf 3408145) (lf 8707800059272789360708) (lf 3408145) (lf 3408145))) (node (node (lf 8486322024707295297670) (lf 117657408552976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620096901296) (lf 117659824472116) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925351) (lf 129757942218856) (lf 1925351) (lf 1925351)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 918826693161484328) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 117659958689846) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 891789696731185164) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 123158389784672) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783081) (lf 6641602571436743295004) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323533) (lf 138000521592844) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 828753594659684384) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 8264961092519480180776) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 140751447654427) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248886969) (lf 882806693846089784) (lf 17248886969) (lf 17248886969))) (node (node (lf 303139) (lf 9371648630159615164432) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 7379562416274619760686) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 114360350015526) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 1153055660998295662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 864786796167823406) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 963880284776317062) (lf 117660629778496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 9002947933666353479692) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 1008913529384468508) (lf 96216999387275) (lf 96216999387275)) (node (lf 7717953587) (lf 7379508363183486566428) (lf 7717953587) (lf 7717953587)) (node (lf 12322920488879407054862) (lf 16845766688) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 111830139851395719213236274) (lf 1062950674377408544) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615582834835) (lf 963882483530252364) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 117659019165736) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 108861181181966) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093884496544902398014) (lf 1062963873080770640) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692598437) (lf 7379481334988652527632) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 9371900848231422787630) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 2097328) (lf 17114603743) (lf 17114603743)) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1008906382290452534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747652) (lf 117661435084876) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 882786895388737556) (lf 15638257865) (lf 15638257865))) (node (node (lf 114910844559503) (lf 819749701120606252) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593337364) (lf 7896071240443822080028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 140754334023716) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 140751447654432) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268885140) (lf 15033172003) (lf 10268885140) (lf 10268885140)) (node (lf 106115288604825) (lf 8264961094718503436332) (lf 106115288604825) (lf 106115288604825)) (node (lf 189122443133012) (lf 107762206408726) (lf 189122443133012) (lf 189122443133012)) (node (lf 3187075) (lf 7674737348549831868472) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 105562780467216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047669792) (lf 9371810779537410097204) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 140752589652176) (lf 17181474884) (lf 140752589652176) (lf 140752589652176)) (lf 3522881))) (node (node (node (lf 42334217805837) (lf 1143993478645571600) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221927) (lf 1144026465739718732) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 16845668388) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 1107967979624333334) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 12080930868) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 138005085290612) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 7231952429390097743908) (lf 17114783927) (lf 17114783927))) (node (node (lf 120956816359564) (lf 918817896531591184) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 91270471270436) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1153052359644790852) (lf 3277077) (lf 3277077))) (node (node (lf 57728185999399) (lf 774704908015599644) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 139650057355316) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 17181769832) (lf 1990891) (lf 1990891)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 11275534376) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 139650191573046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 140746883858444) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 139648178307139) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390276241) (lf 7822194192156302082076) (lf 97318390276241) (lf 97318390276241)) (node (lf 8117504253868195217548) (lf 1130493675953225742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 140748628738080) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 1144019866924638272) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 7896071247040891846696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 1130538762373087342) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306679992) (lf 1062950678941237304) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1400995) (lf 7084306408210998558736) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 134151559610406) (lf 14832804045) (lf 14832804045)) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3309941) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 11678187566) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 139650862661696) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 747675606019473422) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 774711505823563816) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 138002668584992) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 140749836845088) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429659287) (lf 1144026463994478659) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719529) (lf 7084333445201925619756) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 9932374036) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887647) (lf 1062977067220303976) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 9371729694952907980816) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9371954891426951331886) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 127555697705016) (lf 2089183) (lf 2089183)) (lf 3211577))) (node (node (node (lf 2885804043) (lf 107212585435152) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 918839887301017664) (lf 61026049810471) (lf 61026049810471)) (node (lf 127557309112518) (lf 117661971955796) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638012073) (lf 140747420729364) (lf 15638012073) (lf 15638012073))) (node (node (lf 936845489248256140) (lf 11544059948) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322573477) (lf 109961632350236) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1130534359494672422) (lf 123709085556937) (lf 123709085556937)) (node (lf 1103514964915290292) (lf 140753326932000) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12349284500) (lf 1144037461594194016) (lf 12349284500) (lf 12349284500)) (node (lf 7084382990303170461848) (lf 7822284272944942678060) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778333) (lf 11006148640) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 9076734934150581715000) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 109960827043856) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728441) (lf 9371846808334429126708) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 130855172161606) (lf 942183) (lf 942183)) (lf 3260741))) (node (node (node (lf 95117487743115) (lf 94568939978796) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 1144031963297857622) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 16845832248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833233612) (lf 1107982275423682582) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10182981059645553156114) (lf 900819985864613942) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 31339772796967) (lf 7084324435803647606824) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 1130537659237564472) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 1153030367264423972) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12819030159) (lf 1143997877900525584) (lf 12819030159) (lf 12819030159)) (node (lf 1564851) (lf 9371900847131911159852) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 108862657576996) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 9076734941847163109446) (lf 3473693) (lf 3473693))) (node (node (lf 128104447402149) (lf 864776900563173404) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 105565330604086) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 17181802604) (lf 1990819) (lf 1990819)) (lf 3211609))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 1008892088639291420) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 7822338321638029361206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 7674512144379207122956) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 109961363914819) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781442908838841073806) (lf 6715371533333206204444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 16846258284) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 828752495148040224) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 9371720700947792756776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933397) (lf 1130537660177088582) (lf 5704933397) (lf 5704933397)) (node (lf 16577896633) (lf 140749300875302) (lf 16577896633) (lf 16577896633))) (node (node (lf 14899724430) (lf 6715317483540607893520) (lf 14899724430) (lf 14899724430)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 1126021967398977738) (lf 134151425392676) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3195173) (lf 8781713142954398154832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 918828892184739884) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 7896125303430559924288) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 1153012773467504652) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 900827138327379996) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 7084333436405832597532) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 7449747527) (lf 1130537656821645332) (lf 7449747527) (lf 7449747527)) (node (lf 7449976937) (lf 130853695766560) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230220957885309074) (lf 1008916278633300040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 7896107275837910876200) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 11812306956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007731) (lf 1071964475265761348) (lf 1007731) (lf 1007731))) (node (node (lf 29139809902597) (lf 6641602564839673528336) (lf 29139809902597) (lf 29139809902597)) (node (lf 1564735) (lf 9371846805035894243374) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 13288996934) (lf 6510338135) (lf 6510338135)) (lf 3440943))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511117) (lf 954862087250280500) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 117661166649416) (lf 5436416069) (lf 5436416069)) (node (lf 16577781959) (lf 140747018076174) (lf 16577781959) (lf 16577781959))) (node (node (lf 44532435656717) (lf 963877533915988008) (lf 44532435656717) (lf 44532435656717)) (node (lf 31339638579237) (lf 7896026204447548293148) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 1130494776941264932) (lf 5436416017) (lf 5436416017)) (node (lf 64329148440629) (lf 936857579513495584) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 7822230229749414133804) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 127553281785876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099197104318) (lf 140753461706862) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526037914533249156) (lf 9371756716550672252944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2089151) (lf 100067638165556) (lf 2089151) (lf 2089151)) (node (lf 141302345490641) (lf 108864805060676) (lf 141302345490641) (lf 141302345490641)) (lf 3522875))) (node (node (node (lf 13624270987) (lf 954842291477438480) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 1144019868669952064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 139652339056726) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1153022669609173012) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 9371864809538799108124) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912656949392) (lf 138001998282822) (lf 114912656949392) (lf 114912656949392)) (node (lf 13798732086116386390102) (lf 792724804888477732) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 18143888187405) (lf 756688309945958416) (lf 18143888187405) (lf 18143888187405)) (node (lf 516139) (lf 7527172396562072010796) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 13288128544) (lf 1007711) (lf 1007711)) (node (lf 3244301) (lf 1153052358839484472) (lf 3244301) (lf 3244301))) (node (node (lf 8486322024707362447522) (lf 9371864802941729341456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 7896161325630509187124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 129756331606096) (lf 1990885) (lf 1990885)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 810740302104395816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377215173) (lf 7896161326730020814902) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 96766418747404) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 116558433779779) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524526761) (lf 8264898035527627112476) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306155323589) (lf 2097179) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1107975676205760544) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657349) (lf 963875884313002048) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 7822230227550390878248) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1071971068778758224) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 8560226090190170095654) (lf 17248985321) (lf 17248985321))) (node (node (lf 53330676293661) (lf 7822122127965194256400) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575917) (lf 8264961095818015064110) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 101166210285606) (lf 6510321693) (lf 6510321693)) (node (lf 3326245) (lf 1153055658985029712) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 11543969836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 118210990497927) (lf 116561118134336) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1153022669072302092) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154239495) (lf 963856087936163868) (lf 3154239495) (lf 3154239495)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054918) (lf 1130504671606538262) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 202317522370640) (lf 882806686598234144) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1237015) (lf 1144024264971190339) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 7896161319033439420456) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986667591) (lf 130851279847436) (lf 7986667591) (lf 7986667591)) (node (lf 2089087) (lf 1107994371796418630) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 9371720687753653223440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 9371864819434403758126) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 15973351534) (lf 8523604055) (lf 8523604055)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 864791194214334518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7896161338824648720460) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 747678904554356756) (lf 1908841) (lf 1908841))) (node (node (lf 1225023081257508876) (lf 1144021519011135528) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 64324987297813) (lf 7379562406379015110684) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 1130534359360454692) (lf 5436448841) (lf 5436448841)) (node (lf 1675403389523623988) (lf 1062963868517138464) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7896026202252887867526) (lf 14362001475) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973658265) (lf 7084369473998944649260) (lf 101716973658265) (lf 101716973658265)) (node (lf 5839167561) (lf 90170020102166) (lf 5839167561) (lf 5839167561)) (node (lf 141304358772929) (lf 7674728341350577111096) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 56628003282983) (lf 9371765723749927010320) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702584) (lf 7896071253637961613364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668572) (lf 130855037943876) (lf 140752589668572) (lf 140752589668572)) (lf 3440961))) (node (node (node (lf 42333143965709) (lf 10939924496) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221931) (lf 954875281389813836) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 16845488142) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 738672804677025814) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 9371900838335818137628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 130853695766555) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1071953479344177188) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 819738704729260048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 352283) (lf 7896125292435443646508) (lf 352283) (lf 352283)) (node (lf 614427) (lf 16375513120) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 8781587035567761784900) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 123154966773776) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 9371909858729212428340) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 130857453863016) (lf 1990887) (lf 1990887)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 954855490180513832) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 9371909859828724056118) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 936825693675978764) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 1335448) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524493969) (lf 6715389547731715719196) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306960629957) (lf 1130504670935449612) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 936839987327189024) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 100066832859176) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 1130534364192292972) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134952) (lf 891813893100847160) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 319523) (lf 6346436645261274316816) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 7527136368864564609070) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 127554489745446) (lf 15101305045) (lf 15101305045)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 918829991696367662) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035937878814244998) (lf 9371909865326282195008) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 8781713105571002810380) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (node (lf 12282405043) (lf 7527082315773431414812) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407022094) (lf 101158828113947) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577896691) (lf 1071957873766367264) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 13691543628) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974313) (lf 123156577386536) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 129751902421006) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544365527102) (lf 1071971072335528016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517145063557) (lf 7527055287578597376016) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 117659421818926) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 107764488110136) (lf 1843423) (lf 1843423)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 12215058486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114362699792580) (lf 9371909871923351961676) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638257833) (lf 936830091722489876) (lf 15638257833) (lf 15638257833))) (node (node (lf 114910844559501) (lf 864785697394393132) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740197) (lf 105563585773596) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 138000521805862) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 1071984262045827104) (lf 16443547829) (lf 16443547829))) (node (node (lf 101165338640532) (lf 15033720928) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526441) (lf 100067101294636) (lf 12953526441) (lf 12953526441)) (node (lf 189121772027976) (lf 127553416003606) (lf 189121772027976) (lf 189121772027976)) (node (lf 3285391) (lf 8560226100085774745656) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 9371810759746200797200) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187618913452064) (lf 7896107282434980642868) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 843877) (lf 114362497499206) (lf 843877) (lf 843877)) (lf 3547567))) (node (node (node (lf 81000834017446539126980612) (lf 89620667891740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 1008922874964869204) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 16845684774) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 828759098526203926) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004465171) (lf 13087703092) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 139648446742556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 1130512370469748792) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 8707691955289546227748) (lf 16577781975) (lf 16577781975))) (node (node (lf 120958896808084) (lf 954846693550620688) (lf 120958896808084) (lf 120958896808084)) (node (lf 1548467) (lf 7896161321232462676012) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 11812503588) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 8560226107782356140102) (lf 3277079) (lf 3277079))) (node (node (lf 57728185999397) (lf 783712107270357020) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 7527136373262611120182) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 130857722298476) (lf 1925315) (lf 1925315)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 1144006674530418728) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 7822320312737077985344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 792723703766220812) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 756694358065217564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 7895981168451274506268) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707800064226900869260) (lf 140754333843470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 101166881374240) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 918844280247222339) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 8265006128515753967656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 140754334629998) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999036600) (lf 140749837828152) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1466531) (lf 7527028265980833103888) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 105564793733166) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 135251071254566) (lf 14832803997) (lf 14832803997)) (lf 3457325))) (node (node (node (lf 882795696851353733) (lf 3162487) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130303739125925) (lf 1144009973065302062) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528773) (lf 7822338331533634011208) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 96766552965134) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 878301994170105896) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 98966515908636) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 130849265942555) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 936856480001851424) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 963886874261880899) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 7822203208151649861676) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 11812372500) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358887615) (lf 1071984266475061352) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125905692565637) (lf 6715425569931664982032) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564855) (lf 139649654702126) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 129754720993336) (lf 1843297) (lf 1843297)) (lf 3277113))) (node (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 954868684320047168) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557309112516) (lf 9371909876321398472788) (lf 127557309112516) (lf 127557309112516)) (node (lf 1049465172316979368) (lf 792724803814735892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114361021636750) (lf 11543273516) (lf 114361021636750) (lf 114361021636750)) (node (lf 134702322573461) (lf 7822338307344378200092) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 140754334040102) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 1108016358136594464) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 17046986878) (lf 237595) (lf 237595)) (node (lf 516157) (lf 7896071249239915102252) (lf 516157) (lf 516157)) (node (lf 761931) (lf 11140382752) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 1153035866164822072) (lf 3449251) (lf 3449251))) (node (node (lf 127005875314855) (lf 9371846788543219826704) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197728433) (lf 7822338320538517733428) (lf 141300197728433) (lf 141300197728433)) (node (lf 942187) (lf 134153707094086) (lf 942187) (lf 942187)) (lf 3293509))) (node (node (node (lf 112709673787531) (lf 98966986489908) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971407) (lf 15033630816) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 16845930564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233580) (lf 7305739397988488773654) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10182981059645083369476) (lf 954870335600754742) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 7527046293573482151976) (lf 34638441930791) (lf 34638441930791)) (node (lf 8929188018558074372242) (lf 1130538758749208632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 1153051257985663012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966513807) (lf 6198808649475800924176) (lf 14966513807) (lf 14966513807)) (node (lf 1564843) (lf 8265105209906579554348) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 114360215797796) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 1153035867104346182) (lf 3490077) (lf 3490077))) (node (node (lf 101716705222823) (lf 900805697582202908) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 9371810780636921724982) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 17181818990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277145))))) (node (node (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 128105521225897) (lf 10470227996) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111747322053) (lf 7896125297933001785398) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1153003977374351372) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 112161126023244) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651726) (lf 7084306414808068325404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 16846274670) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735147) (lf 891802890870751264) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516339626131) (lf 900827140743299136) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 8264925063722461151272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 140750776918086) (lf 7852433477) (lf 7852433477)) (node (lf 17249001705) (lf 7674674288259443916838) (lf 17249001705) (lf 17249001705))) (node (node (lf 122058542596238) (lf 7084252365015470014480) (lf 122058542596238) (lf 122058542596238)) (node (lf 1126004373065187498) (lf 7084369475098456277038) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 135250937036836) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 1153051260938453072) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 954857689203769388) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839052807) (lf 112163071557696) (lf 5839052807) (lf 5839052807)) (node (lf 9003074085041038983332) (lf 828759097855115276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140973575) (lf 918820090991370268) (lf 1140973575) (lf 1140973575)) (node (lf 864788446912544912) (lf 7527055294175667142684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436399631) (lf 1130538756333289492) (lf 5436399631) (lf 5436399631)) (node (lf 7449976913) (lf 134152230699040) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230218758660702340) (lf 13423108168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 109962437656616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653250196) (lf 101164465455116) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089211) (lf 936857585956028486) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414894044227608610) (lf 7084324422609508073488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 7822338317239982850094) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 13960085584) (lf 794719) (lf 794719)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 130304812916909) (lf 963869286505037876) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028805) (lf 9371909869724328706120) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1071953477867782158) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023080250851340) (lf 1008898686447255592) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339638464533) (lf 8264961085922410414108) (lf 31339638464533) (lf 31339638464533)) (node (lf 794705) (lf 138000521789476) (lf 794705) (lf 794705)) (node (lf 1675403390463279188) (lf 1107994367903711264) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12282159239) (lf 1144030866671910996) (lf 12282159239) (lf 12282159239)) (node (lf 106115288703145) (lf 7896017206044386557996) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108003719927611542) (lf 129752305074196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9408965512754617893054) (lf 1108019660563857524) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 7084369458605781860368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 9371765743541136310324) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 114362363281476) (lf 141302345474257) (lf 141302345474257)) (lf 3350935))) (node (node (node (lf 909820592747806859) (lf 954870333050617872) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142328850567594819598) (lf 954873082366558280) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 139653010145376) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8707754996888236507156) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 7896161312436369653788) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734800) (lf 138002669371472) (lf 123159329734800) (lf 123159329734800)) (node (lf 13798700558169410289718) (lf 828759099465728036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 85835946946058649289785356) (lf 774702708455473168) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516123) (lf 7822320301741961707564) (lf 516123) (lf 516123)) (node (lf 778267) (lf 13959299104) (lf 778267) (lf 778267)) (node (lf 3260687) (lf 1153055657374416952) (lf 3260687) (lf 3260687))) (node (node (lf 8486285992611741450374) (lf 116557896908816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151792) (lf 116560312827956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876163) (lf 134154378182736) (lf 1876163) (lf 1876163)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 1044936280432255142) (lf 819747501359153192) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 117111478853765) (lf 116560447045686) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 828739301008474124) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 116561320018004) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 92369446043676) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 2097275) (lf 114912724033677) (lf 114912724033677)) (node (lf 909359) (lf 140748494503968) (lf 909359) (lf 909359))) (node (node (lf 99516339658901) (lf 1008911880586788928) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 98967321215016) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 1130534362313244752) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985273) (lf 8781587019075087368230) (lf 17248985273) (lf 17248985273))) (node (node (lf 53330676293649) (lf 8264843985735028801552) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362575901) (lf 100067235512366) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 107763280150566) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 1153056758496673872) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 1144008873553674284) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 127008023044231) (lf 9371900858127027437632) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961448974183116652550) (lf 963877533110681628) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 9371729701549977747484) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 1130533258909286422) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 202317522337872) (lf 936849882931986464) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10256777044238822162438) (lf 954875276826345539) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1405154423445291048) (lf 116559507521576) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 5839052823) (lf 134149814779916) (lf 5839052823) (lf 5839052823)) (node (lf 14093884496544902529118) (lf 140750777352262) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517413531813) (lf 6641611572038928285712) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 7896161322331974303790) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 16376004724) (lf 1040479) (lf 1040479)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 954863186761908278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 116561923440716) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 96766955618324) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316511015053) (lf 783720904101576748) (lf 97316511015053) (lf 97316511015053)) (node (lf 93089501971846011145191444) (lf 7527136358968959959068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 1130537657895387172) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 1071971067906097184) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462613) (lf 14362894422) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622761) (lf 7822239236948668891180) (lf 12416622761) (lf 12416622761)) (node (lf 6510272585) (lf 91269531746326) (lf 6510272585) (lf 6510272585)) (node (lf 17248821441) (lf 8781532985775163473976) (lf 17248821441) (lf 17248821441))) (node (node (lf 30239724199943) (lf 7379562399781945344016) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806208975238779568160) (lf 8265006135112823734324) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942032) (lf 134153572876356) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473729))) (node (node (node (lf 42334217707533) (lf 9664225296) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 963882480644571212) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162629) (lf 16845537300) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742765) (lf 891795194289324054) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161436819) (lf 963877534721294388) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 117658213859356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 130853695873134) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 1107982276363206692) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914386137229) (lf 864774701003046928) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007659) (lf 8265060173910305767468) (lf 1007659) (lf 1007659)) (node (lf 104576584825608356753915930) (lf 16509747232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522833) (lf 1153035866970128452) (lf 3522833) (lf 3522833))) (node (node (lf 31338833174565) (lf 139647641436176) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 123157382692916) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 134155988795496) (lf 1892547) (lf 1892547)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 963862689435271208) (lf 7181033515) (lf 7181033515)) (node (lf 125907840311429) (lf 123157516910646) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 1062926485121400844) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 1245251) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783057) (lf 7084324429206577840156) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886822541) (lf 140746884603916) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 1071947978161569824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 7527136365566029725736) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1130537662727225452) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153056760913526968) (lf 936849889374634040) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1351843) (lf 6641584550441164013584) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 7822284274044454305838) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 129753513033766) (lf 15101305037) (lf 15101305037)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 963865987970154542) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 123158187999296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1153055654421626892) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 10469531676) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 7822230220953321111580) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879004368910) (lf 101163324604448) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662547) (lf 1098979471933243424) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893319) (lf 13690830915) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 9371954888128416448552) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038389123694614) (lf 130851414065166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457101795695841518534718) (lf 1107999869354557520) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229469349) (lf 7822203192758487072784) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581247) (lf 9371909855430677545006) (lf 1581247) (lf 1581247)) (node (lf 17114587351) (lf 108863999754296) (lf 17114587351) (lf 17114587351)) (lf 3473719))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1144014371111813174) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 123158993305676) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 1044916484389994516) (lf 15638241481) (lf 15638241481))) (node (node (lf 96766755192972) (lf 963864889196724268) (lf 96766755192972) (lf 96766755192972)) (node (lf 101716973740181) (lf 9371810766343270563868) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436416017) (lf 1130504672680280102) (lf 5436416017) (lf 5436416017)) (node (lf 16443416757) (lf 140753058463776) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165338640532) (lf 15033172035) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 9371765739143089799212) (lf 12953526425) (lf 12953526425)) (node (lf 189122443133000) (lf 129752439291926) (lf 189122443133000) (lf 189122443133000)) (node (lf 3293443) (lf 8707800052675719594040) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 7527172381168909221904) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197744817) (lf 8265042163909842763828) (lf 141300197744817) (lf 141300197744817)) (node (lf 942181) (lf 127556637229126) (lf 942181) (lf 942181)) (lf 3195205))) (node (node (node (lf 81000834017453136196747268) (lf 107212853936156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131404458762415) (lf 14228324436) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 1441915) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 891809493309505558) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 864791194952532022) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 6420241649148895789096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1130533261190987832) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 9002839860469435924516) (lf 16577781943) (lf 16577781943))) (node (node (lf 120958896808076) (lf 1008889889079164944) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548459) (lf 8265096202707324796972) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 101166076067876) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 8707800060372300988486) (lf 3375389) (lf 3375389))) (node (node (lf 97318121824421) (lf 810733705034629148) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 7822284278442500816950) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 134156257230956) (lf 1925283) (lf 1925283)) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 819749700382408748) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 7896107289032050409536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 783715955829489692) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751733905) (lf 94568469331996) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854109071898132620) (lf 1130493676355878932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663150) (lf 107763951239200) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117110136283269) (lf 954873077803057219) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 105564391079976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 1130538762775740532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753864818872) (lf 891820490170613828) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1351717) (lf 7822176171160722800656) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 9371810776238875213870) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 17181229094) (lf 14832738461) (lf 14832738461)) (lf 3522861))) (node (node (node (lf 1105927) (lf 3211639) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 819754098428919860) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 112163608428616) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 828740400520101902) (lf 16577847527) (lf 16577847527))) (node (node (lf 783705509597364358) (lf 864783498371137576) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308920467) (lf 9371756723147742019612) (lf 16308920467) (lf 16308920467)) (node (lf 663629) (lf 138004682096672) (lf 663629) (lf 663629)) (node (lf 16309182643) (lf 1062957271447273504) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 963886881576763476) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526455) (lf 95669054717996) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 101165002326036) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106334) (lf 140753059053672) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6641602578041397330052) (lf 7084360451406527102992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 7379517383576880857140) (lf 17114325175) (lf 17114325175)) (node (lf 6510321697) (lf 130854232637496) (lf 6510321697) (lf 6510321697)) (lf 3359035))) (node (node (node (lf 11476770955) (lf 864770297789153296) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 963875883574804544) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7231871355800711905300) (lf 7315742763) (lf 7315742763))) (node (node (lf 114361021636748) (lf 13087637548) (lf 114361021636748) (lf 114361021636748)) (node (lf 103916265447589) (lf 7896125283639350624284) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556881) (lf 101166881374235) (lf 123709085556881) (lf 123709085556881)) (node (lf 65428660084791) (lf 140753461166112) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 221203) (lf 17046683715) (lf 221203) (lf 221203)) (node (lf 499763) (lf 8265006130714777223212) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 1441824) (lf 1007709) (lf 1007709)) (node (lf 3482023) (lf 8781713129760258621496) (lf 3482023) (lf 3482023))) (node (node (lf 100617059360903) (lf 7822338300747308433424) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197695665) (lf 7896125296833490157620) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 135253218738246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439))) (node (node (node (lf 95118293049483) (lf 100066498117686) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 17046896766) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 16845946950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833036972) (lf 8781478923887937257494) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10182981059645553156100) (lf 963877534855512118) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339772698647) (lf 7822194198753371848744) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1130517868967493702) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 828759099599945766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12751913102) (lf 6346382602065745772560) (lf 12751913102) (lf 12751913102)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 8781713137456840015942) (lf 3522845) (lf 3522845))) (node (node (lf 128104984289447) (lf 918820096091717660) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 7896107283534492270646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 135256305746036) (lf 1876069) (lf 1876069)) (lf 3293529))))))
set_option maxRecDepth 524288 in
private def p34361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4e4068792a21f15ec24c46a38c7e1bfc2f986a28a930fb430685070805151e2a385790a91443601c8150a07b015481e510b89e61512884c6b50c4217f240dc50908050c861fa881a863f0c7c1bd83208f2318bc02281d288630fdc21847758f2220a43ba4435809e10d217bc1b5023e0bce17b837505e5441e2ca91058b62172a80ec0552039440e09d85b90a89440626d8fcca1ff177c372881d109220fa87ec38b071a2d2287dcd691ac207d46ad4ee19dc23a3c1668e5aa1f334ec6b682cd1ab543de0cb8033037d43d6194832d149943ce07281209f9b16542e54683803202047e6467f8d06178c33f479d90621e723cfc7d50f3d43c63168650a1df085413250ed8c4a071a875c5110b0943a602e8098a1cf0dcc872c5b50309438e2cb90b483d70ef41e081eaa1c3166485a50df87760c6286ec5e10bc61a6a7e0c2650e463f02866c18b140d1e668668798a1b7187480441a98326009c11581a8a1b3017405f50d780ba027286ac68b1e89434e0c280e500ba008a868cff1070e1af41604f358afa0e1a798cf331e6a1a9479850cf85320e641db90b6a19b212c4284fe19fc2161285cc571217142ee08490baa1970664864c64703d5431e3a785d088ff0ed423f50c5817e086c02e82528ba70fd42e950c3876e0f822e9c5950b2e10822e8c5d30ae217423e2c85906e21f543e250c18b72150285fc309217b214c3dac8450f6942ee2ce8174a17302fc0c250b786aa0f8283bd077031e062c4fd50b58b6a172a859c05d013542c627a86c0906f212441b50af8336086c01150ad8602074a855c3b507c142a63c48839905220e2853c2b5070d42960cc86430bf91cee39d869ea1471a844104cfb84320a02652ccfb058e3292850c6bf070d427e1b887c9109e1efa84ec3a9079910061f68400a137211c3ef5099832606a284ac7292129425e34e8219070d425635b8584a12718142238650a1230cbc3c788470f71423e0728122a11b060c1e283c10d3d422e230858b08f1422609d90878b72061a051c5bb078a1d1204fc09f0012028a7e1c3bd1f8542162cd84070935420e1dc87270dd21d2c3a150818b8641fe1e8907d902a205c3e8507b8b6641ea23fc219051e0a1a23dc47b0aba11fa83dc7270e9a41e61dc8744a0ef28140c48a6087d7131c095c68b1f150496092800b02550fa61f5837307d141d601c841aa0e713ec01080130a8a150c3228434a0e3199c235506f80c2121404e443980a610e2836c5c30e6a41ae7d9880ea0d30a3c7fb443987ee14fc3228438a0cf0f0c3a350658c2e1062831c6070351418628785150b09417e31e81e8a0bb066431e81ff03cd416e2cd849ea0b31b5c38d50578072049a82ac7850f751ff642388208eab1d543fe8554a0a703940a65051871a3e9a3a3c7270e8d1ef641487bca09f13cc2c2483b889a1d6a3acc759107541363c28822a097189401d841ca0931fec3c2c8490f0928361938a0c8f1b113c3adc63b208d09be3ad878c84d309bc134838688670fdc219504787ee10d2822c6410c920a0a81ec3f72079410e16d86230d721b6a7dfc5a90e461a2c25a87350fe73efc3f950418cc21a6281fc72703d6190c3238746a07b192421a503b8c8e07a281cc19903d540de26d85caa06b16643be503384320a34143503187420f4a817c11b0212008a816c105022a008a1e9c59d07a540ae2cd851ea0530fdc21c502787ee192421c5025833219240f550238e921d2c61b484189e614923b2c8410ec940863cb87ef909e1fba3b9c8290ee5209e4208826a03f21243eb501d8c9207a280dc77910211d7e3af87f28ff3212c3cc475d8eba1fe280cc59f202f0e6c0bb478b8fba20343c5501587323fba809c65b08b940462aa900f8fae21243fd4fa18b3e3e823a0c7270e8140363eb88491045402e80090098cc219f2803c2931fe93fee7fd86ac909b18fc34c47ab909a213c3d5500584320a0a0d9c2190cf206cc12650038bda17cc34c50018bc2178c34c4fff8d161cbc7fec6af1ff72134427882a9ff3047c20a8526905f1d7c417472f8e4616bc345872e9fef0e641f04ff586a60f827d5c3491f553fce04981769fe3066c0ce83869fdf08641284fed814a06127d3c7230d163e9a7f5c4670b093f261d38fc89fd31f2c3bcc84b0ef1124e1ce8219051a06bc7f3849304993f9e0d7839d04953f961c68b689fc702f40c24fe181da060a7efc7cb0f5b212c3d64fdd87f20fec2c24fdb812a06e41294fd9856a3f527ebc38f15b53f5610c839d070d3ebe2ad8fae9fa70e7c7e8c10f02e93f3e1ce825304a206bc1544fcd82ee05cc1cf81269f9709941b583089f930abc1844fc7868205627e2c11702b53f0e09c81829037188420f46a1908e1e3a34fc69f0bd61a823e9c859079a1d8e3b187d28f531d8c3d447538ea6206c2ef4fc19f761cd27dfc83110a93ef61328fbb90aa1e9e41887a68f43213c3d04fb981ca008a7dbc4f30a413ed63b48fb3909e21327d8c3e106ea0c6a7d7c55d09653eb61a38fab872e0f827d4c39d04993e9e1d585af0e6a3e961e88fa3909a213c3e44fa1812e1df61d081768ec30ea41c7815d07a201ac3e8816b0ec21df27cfc15d00d605ac7cec0c91f371de4425876a9f33131c1eac5a70b850f4e088817486bb0f541ae83d29f2f05742c6838f031a05a27cac4650931) (ReplayFast.packedGroup 6 0x1ae416051e780620fd428d802308420204094511d806244728f2c051061a07a28f1c0370c460bac0e251e1806a106a8efc625007610828eec06120e1476e3e583cea3b319a411151d781d213f28e1c2712385475601d841e81fb03f40d551d38896207a8e8c61708a2207a845c0392115207e01a881ea39f1fa4400444d8c2e1132102c2050c32473617181c4a397015441d51c78592471a8e4c0530eb546fe31d91bea38f183c0d5466b88ca19aa8e2c2b50639470e06982a4a0ab415419751978e22148a07ed19701f9470606a82aaa37f113c21a51bd8c761972226c44d083946ee32481e6a37308dc1c351b7808a0bfc8a351b58c4607128d9c5710a8946c62f09046a35f0e747f751ad826a03c28d5c619038546a61a8871aa34f1b5c29151a58c4a07128d1c39907c246861be8250a33f1f14398519d8c4a070a8cdc24103851f86023852f0eab1d543f051998f0a06aa8cbc7730f114656087839f2327167c0ba519184f202fa3d9c2792245128e3d98308893b12742ba84a28fc718d402486a10fc607428a1c27f0c8640e2851c0e52145213e13f884e808f011c8a1518f867a0f82858c2bd21611e0611085fc8ecf1e043b3518d8a3610828c5c66900be088a8c4c3b707cd461e36b851ca30b18dc8905183877e0e1a8c0d0030dfd1f5e1bb81768fab1f5c3ea517f8c8240a28bec5950a3d45ee1e291798b7606128bbc597093145d680f8823212545ce08580f0a2e31834201516f86e60c8a8b6c61708393a1e1cd81749cdb39b4743516b856e03c28b4c2bb01e13b967728ee6a2c7167c0b9514f8af6172a8a4c345063d44262da81809cdb14bc736508b8a360c82831c5bb030d40fe23380669997332c2c24ff98c261972244c061091241c235ac71f0d6a1c727f9c6370cba1d248004fe380f2008a7e4c74f07d13efe3a485d09dd316640b94ee59dd207cc7724f9f84e6213e32181e6886f18ec21b484b9fba4522422c3951f3d20d6317914e9063131c7df4829833240fa3b0c1890ec1207e1fa91628bab01142ea481b87ea442240bc19320c5205625e908a901b166c7fc416982ba05a2405c59f1fe5069e0c981a6835b064c0d641ab832606aa0b5c15d02d505b60ae816c82cf05740b3440587da1012404c3271f9110a61f7842883a306540e8480787823f8a398c7230e611cde39187368e671c8c39941b3851a06ca39ac7230e691f56223881a81c71f54071477f8faa1dfa3b7c7d50edd1f0640b87c0900b205c40a47eb902e1faa002c80d00091ffe40687fe8fd320c43f4476d90621db2359c8450d651ebe42287ae8ee3212c3b8475790961d5a3f3c84b0fcd1f0e42787c28f63213c3d8478190521e02359c8350d65177e40f85de8adf202c2b74803900a15ba400c8070add1f0e400856e8f8320242b74771900615ba1b8c7c306e11d5e3e0837081c71dc407140058eae00128b3c5f30cf945963208430a233012488c443587ee10d20f5c19903d543b60cb90eca1631ca485841a98c1606a2838c3f920e141d61fa9074a0d30ed483450798e4e41e2832c3f520c91b0639486c08447066c111473f8e4e1cfa3a1c7270e851d16393874483cf06640f341e583320792235c3f908d5071e0cb81c6838b065c0e241c1832e07020e1c1970385078e0cc81e288370fd420d442187ea1082335c72b0cd510de1fb84368583067416044fd87f613f20dfc197037d10761fa841c88330fd420c503b80a240ea89ec645227944a6026912881471c9c051502580aa4092825c3f52095458e247841ca2c30e041be831aa2bf008c2f781e6a2bb13cc2a0515b8262008a851c0b1004540362de87508f23111c80641d38c5e065485181d284ab0b741c3424f849e0ddc12a47758a92403c2ac412f808a065409787750f21206e016881aa2b3006404c47fd8c82411a3c7c62d0f1e1ff48784fd987763f623e3c6430d311e563e387948fbf15cc2a0478f832a0fbc3c787df03a610a417c85290299455e1e08184a2ab053400c80bea2a716dc83351518c7e19842fe500d805a424c806881aa0db16a4836514f83e62124851d0a30ca1453600480bea077066418b903a8d07167c341481b87da181440d514b9fd20f2a8a1c3ef2285452684a858501da13f2813c055204d43ae07485848a2f145c875440387da100a8a3c19503a5451631f9120a19301440cc83172191450e2978428a283013c81446638cc6161289fc6610cf514e629e8538a27b0fdc029853f086d44ee2cd8520a27318dc32e47bf909e1efc1b851378cb217f289ac5f30d3944ce1db817ea03b066480e481d8dce20743ca505f8df20c7a293c19920bd148e29185730a4d1e4e0248792a2630e64125512f8df2151a20fc3f5083d44b62ce8172a257178c34e50ad8afe15ec2a045d9873605c22eac5d90baa0bfc0e942e185c20b5c1c34793a22e1e4c424c19521591f5e3eb850910921fec2ac412f81c204ba894c27120b91f8e12b80be8f271e4c3f145398a721612893c14102b1449637485fc908f113432e481d8f8e210a3eec849103a177a0f4c19903d11d663ac87dc907b211c41e512380ba033c05f50ad8c6642b2890c6610d39414e0a79052a23f08841c3511d82de04a288dc1950c660c0c0e95119832a18d40e9511787de18c42968428a22b0f14889c5bb030544461228239070d)) (q (ReplayFast.packedGroup 6 0x45461dc907922a21d0a9c8c3b7262d4e3e2c5938d899e170a99dc59326754e2e2da85cca713164c1e78fe9267549ee2d484c724f54e1e0ba817700ba40ba9c2c11b02f1437e0ea90dea45b16b491653838b660efc3a15381871a0f2a9bfc591260d44962c99124a6fb1b5c2905273874249ca9bdc08b25894de604692faa6ef15dc0bc537586560d72940c5bb078a1d1c1a2813925022e829b9c29d07cd41ae8358732a4130eec90453718b760f143a1456f88c2163c2b752758ae215e436b9274a6df04e41de8318a47f0e7491f82eea6db134c064527d8072145c93e536b8b3e05da892c06d02d5418e377912497430f1483144958d262e82243c487092a16129b4c14b228507ae32490290b7207ac0c1536781ce1ae28c6c03923194d96017861108054d8e3208698a6c340e414a81e8a6bf0b340d5535d800e411a9adc40708b94d6634c86f124954d5e246867aa6ab023c33d5099805e184484c535392d603e44b1535188964d3e246904aa58300dc960534d80764b029a5c61323794d2631f869ca583090c96040fd8c1e0b3407e48478c76211a9a3c61904061972186c30d03c546ee02a91baa68b1e743e7532b8de215024cec97d133a01cc4ca507da0fa3e62434c0372655219e434854b10cd4d0e01c90f2a6831984852533f8372092a340c5eb0d01445e1808b088eab14b43aa9116a67b0b940e0533b80e605aa99cc61d0c36147299bc5b90df2052c2a247cd874e0c141e787b50f994cd639586670b094cce2ce806500ba16141bc8176a34f047c8d35331831a258a997c1450292008a996c5a90e4605742c68770a6570bac97f5329843e0a1a993c58b252d4c9610a80a926294c8e1de85b90296060a990c5a50b5230d298fc45d08aa18ec814531d8b1a062c983531b877a04e40bf53198b7204ec0c053178b7204ec0c1531587621a4c7e05313877a051c0bf53118992169c987c58d03164c36983930ba036170a3b7c76f10314c260498178846b15fc2bd8544846308d41b08230a60f0e54035816aa60b228c0c5885ca6070a5406e5301821e0bca97fc623038d4bf61e182898de216dc3a1428585120df414252fb822244b2962c39f25894be603480d8a5ef075418f52cb8dfa4b2a97ac1d522c20a0a979c13f02b14bc63399294a5df19cc976c4bf25294bae2d9874907861d12974c5991fa54b9e3498264a5cb02340b952e3852a034414352e187721d349694fbd8d263ef439b41e58c8e0792803c3b5200d4b7e94d85d125bb165c27252db876a0e6c96cc3570e9e0f9296bc35725554b563a785cca5a70e5c1a483e4a5a301340f152cf842a19cc0398232a59b08540e58260a597050418e52c98b661732963c3b5052e0f82962c10f02e14b0e2678ffaa583187c0e152bf84ca4854259529f876a4a7a35dc0e90d7613f295ed0bd0e6d4aee1a583e4a57301440f1479b87221e6a90dc35524351e6e157832903420b3c3cd8234a56f187c0e052b587364932959c595244d4ac636e872ea55f0ebc93552ad86ee0dcc1ba81d505061ce418d52ab87360f92954c7a104c94a9e0469018a54b1a3413052a3875e1cca950c58b0ce6133c94b529f852e3eaa94ec21504654a6e2d987af8e9217323cdc7af0f354a663848546a52f118423e529587561a2c949c5af1ff54a461e6928f8f923ecc935528d83be437a945c3ab0e654a26196909ca4d716bc935518f8766463a7e4c3571f91494e7fd86ad0ac6494c416528788461502942c4df0b2e172a03dc08700f54a0e19683cca503213c18f527f835e0bb203dc07b004549f630e841ea4f71a2c7fd52798afe127a93bd0bd0e6549d608b8520a4e7166481a8175006201fc0808022a4e3190c0f25269874249a2937c5b30b9549b627b80f0a4d71a2c39a52698b32483a933c35707c149961a98158a4c7043c1785261835e0bba918c399051e48c292fc4f30a850c1e0e58306a4bb1184259525ba29e127a92cc11705e1495e3468ffaa4171794905525586ae0fa23dbc2670f4e1eda7fdcffb0e69494e3f3847ca30318fc8c0525187660cfc1f0524f8b6a3f0a1b8c2af03960dc43d38260a4671c8c37082af246549361d9833f07c948861e09220a497191421852498fe612b2923c5af248b118492052438d261cd2920c7350fe612ca91fc381049948f6279851ca4770df4126523987721d341f35237823a05d23f5c7eb10ad48d63e08856a4671f1439b5231876a0f9a917c2270ead48b63708732a4571d3c90f5229855e1efa913c5b10b99484e9098478a44b0e442c78073244703e40b652218172439290fc5950b9948761a9921b853e0fa290cc0b9050d485e8009138a42b1ea43fa52138fd21dea908c6230381483e0458176a41b092c10e867aa41717cc33d41bf806e06fa904c1d50501481e30c81c0a40b16640bb520380a610ca808c509005a404420148478c2e211a82ad1c7059241523c5c02f238e1e2c2a4484b8ae6144c425520182fa145a7dcc04b1f7118d631a81d0a3ff039c1605143809a450a8fec391055e0eb410a91fb8eae1e8c13251f98b661d0a8fbc04f0ff947d630c865ca2e314348b851f38ebe2002427c04d109d47c63178650a12718bc84951ef806244740948ff11fc544d62f69134a3db00cc0e151eb8f7e1f241e851d58c4a4752102c037040947a62dc81848d73) (ReplayFast.packedGroup 6 0x2a4133482b856a50fc7ec872910554fee1c78fa6860b097c1b58304a76b42a4365530784f2454a952c751275946462dd83c5282540ce15b80e505d93f9ea278c169f9716ec05193710306061434286dd025a02947e547818b5a4d7a34bc69f1dbd10b68a5816683af10b41d5895512b21a5c1cf810f03ae2e041c6944906a23f9c15a919105da1b54368819f20662ee41dd81e10e5617ac3c05033842a40cc3cb822c9fcf10b434b81d71702043c1a8838d182e0eac1e893070f91075e1a88697021e50e41cf895912aa075c15a944090570ad47ec83bb0e5607820ebc3510d2e043c1cf93f918ae25644aa842d0e5a030460b875109a64a940d782ed06f60e0415b882b17720a3479c8fe709d601fc048865b03ae008a415d3f918ae134c4ac89550d1a4c1c3b4882b0d5a19b4129806900fe02440648023014a04dc0bf53079f6648b48bc8c62a54b043c1cf93f918ae134c60b835101822cd419584e71eb945e609d8154a0cf1b5ca0e50338f424dbc0e492a496ef1b5c08b82f28ed74dfc62f469795e60e3c7d3842c8d1318fc37f442d818210b434b84cb1702465462b867f09ce19cc766442d885a319c1e18af3071e1a5c5c0806b16ee1dac265868896ef2e04035895912aa0d443bc87f916ee44949bf930718ae317c2c386d724ea148c29082f30c4a13d40cf8231045a19b410993af20c6419a34bc42d18ce25644aa9453078650d41a886970daa50cc8bc4697878640cc34b869527f510b61a8842d056a319c1df86f302720c72216c42d276a319aa24c06900de05e42cf8c56a76b0304a23442da7ba319c5798bb9085a2e0410a806b071e0d441e887610f9616443bc87f918be2ddc11686d7289110b69ee8c1715e60e3c1a883d10f921f2c3e787a10ef220bc8928c57287a4ed4034816b0b22317c36b82f3273a148c0d78c49091e10b459a543d81e6045c0b4859118bd4ed61a8943912b22554a1e866d0cee418c9da93bea87b0e745dc80a90d1e09941338213287a513aa2ed41f2249516e0da82f2a8b3191c9df4b7781e6045c0b481670b2201ac5bb4f9d80da3e72344d3b10191085e10b868904c9515e26580c8a8ab0df412954538e4e319aa28c38f2249513e59a81cb1771490e2d79242a88f0f142dd942ea76f012c0a95179a81245e2216c4d7288d03fe9db885881f704fc2168546800703fc00180faa89b15cc2bf84a0a897045c15b9436a893067c179544786563abaa22c19d27fd510e19589009fa30e741e092c51fa201fc04885710aee201ca1a8022a8830ef409c831d0dda50463959410a87f0e740dd86d505dd456e09b915aa7f3025c9fc543d835e094aa1dc3c5276150e60dd86d505e550de098926ca86b0adc7ea5033878a1c9c7ea82b7043216ec05193bf0e0250cca049033030d502605e9408a86706e408982f2a6130464984543183963a4a3cec79d0ef550bea1592c4a85b06e4859425b84b61efaa15c18500ba4f52a14c05103cd509e2dd8fc2a84b0e1c0c2942380c64f52a10c1070232008aa0fcfe907a14f262cd93c8a83b0bcc8ce8522a83707a41455419a65e060aa0bc585282b119c9ea5413905201348bc512b8bc244aaa08c21d070d503e1098386a73f19e49cf540d87020ddc3c041d783ae0832a05c38106ee0bbaa04c0bb0045501e0818022a80b116c2468458a807060c7f0814c8d830ae436053fd8cae4ff2a00c2ef05e200dc0e15033a06640ec14551538de2454a9ffc2b700454ff636a871a8e2f1b5438b53fb873a3f547f882b90bf94fe62cf8178a7ef01a40bc53f5822e4e7291bc59f073e48dc4058175100e1a0c9f9c10700454fc614193e3050d088e232846704454fbe10f828aa7db00d422e53e182ea4f840bb47819fe21e041c353eb806646aa9f4c5bb03060c3c3a353e7806643a29eec3a927b94f960278458a7c701340f453e1806202729efc17702ea00c486b4e3d9c7a2c745cd8bf925a2072c74853dd874e2e329edc2b9070d4e669cc82f4a7b30e1c7f8821d0bf94f0e1ce93c2a7af014441453d58306061402580bea7a74314027845aa3730e7416a91b8a7a300d421051558b760f149b88183030a1bc40259154a79f00640a653cd89ce3b4a9e5c4e709963ce29e4c40709314f1e1558eaaa78b4dc49a480a2a78709349e0c2d5070d4efe2dd83c50e8d419e83393bd8d2e17f29c3c59d270d4eee2609296a773087433553b78ec60f3a9dac68509961ab29d9c3a1012e09429d8c0a522f14ebe34a866aa75b0a3475553ab8de64dc29d4c76307a14e9e1e0828aa74b0c941ae519b8066466a9d1c39f246d4e8608b8522836f06dc108539f8812189a9cec4070a454e6e32d871e83c317f437681e106354e661c08252a72f0b6412946f7849e094c10c82a88ddb1bb437b85fca72b0e7c0ba5373835e084292bc3b124ad212e2bf884aa3cf18848f3506d8e4641b23eac4470fa91a0e0048682a6bf0ec49215331876e4dca0f5c05503d54c9e307935ea5970efc9655325897a4c9a931c5af264949860c79330a3230e7c931509383e6424a392c39d24c1057e069919081c7057c07146b38e4a1aca99ec395267548b61d7922c8c6b012431a51718c464cf2016c02d22e1483e1d0920ea46f167491b5393876e43929b3c39b07a50b7616e9366a31b18848c6519d80764672876c03b21d9))) (q (q (ReplayFast.packedGroup 6 0x59c0798a7d0272055aa75cc37072a53aa12fc2150752097c3ab81c9055a4dbaa55c279054d515e27b84f505814e061d39380a4670e1c8ecc27d23b1099e1338b349d53498c5c0426795e636340eb8267182e48cc3a58c6728ae2ee41498a7d2722318c370868b1d524604752545797de0e4c0ae8b81042a29f47d8939118c548ce1aa92332a022ee2919cb8103ae2fbc1c9815d042a0eb453e939118c63ec463380a322f61a1405294aa9f630eb434685ad2465099e1aa8af317023634a2b826717720a4c0ea8fb10e0e083aa2bc355170254045dc8267842a52ec63381d717de0e4c0ae83b70d1a099ca2b80a5263629f2133c3b10e463ecc3d087bf04c20ab40e4944904ce0c6a7d8c1d505260edc7d855038636072413042c586d60b1411650bf875e1b8485f922caa030a4c1f452818de64a026cad31b027236549b754ff8c320712133c6dd18c616b439b426384ce0d9413154fda9ca15fc84246278e0e1c0483184130c4d53ee36986cf1f3d53e6369871ea9ef0e4c2c880f902d1039e37490630582104c0738522a9eb04c416054f39c5a43dc77c54ef8c721bfa7efc03b23490b461e58fdf05a152c6a588bc3065a2fe2a58c32906562f3a366c3b5051e0f8a364c6d30bf9175e36685d70d914ef61d5926a9f3f1a549de4e3da11e532a3b4c2f1006e0bba134c01d001e02620ebce3d1f3e0304134895512b22e0426594b1186e53bca4281d70b7645ec3428279014a3a8427392371b1a2bcc3b480c8a9e3105408f902aa9630d2c134476b8b3612842bf852484d352c471e83c1078e0e5c1f290231c7a0e5c1e083e118ce1dac1d78c17056a09a453e476b98ce1a2c2d784cb1f3e2e049358ffb0ce6315c3b5919514f91dae42887791c7a0e5c1e083e105263e7c5c08af30ed629f28f6c10f23da4b12a77c7511ae1521e2f7863f27de008a134c3bb02724dbc138948704d153b60f98d9ea9d73e9c63354e9843e020481f4faf874e0f2a3b4c769108a1fbc7d754e789e65396203902aa9c7117c250528d828e4a32a70c7511e39537e30d867ca9bb014414240ff81fe1cd2a6dc19b03320a0aa65c2ed2996070aa6cc67d0941535e30f867ca9ab1b8439b41e1856a1b5436881e0a23f1cac88f52938d16132c94954d389e650f62cd84070a39419e2f5867c8ed70e547cf876b287a419aa68c1470286008aa67d3b100a20a029edc72927b55296018803305e54ec61438281209f190c0f44e3da7620ce4a528e3d14f935762cd904e9ab735a46ae81f11ab553361e2942aa993001c05f51d980c6476271ed3b11f3e03040eb834d054238f2a52c34b27614c262cf839f2611517e1c683d0a7634ec4a5853f3a7460e7c2cf919510161a0c9f953b1a8be1d2c9d8545f9772517ca5253f3a7e64e52a2fd26318cd51261de9448823b1b5c2ce811ca3db532c8f682eca76353249d8945ea9970bb431182f0a9934ec461b54c7876202a434985af0982118495f53b1a7620e7ca45411d823a3edaa62d19d0941530e177861f28013ef62d78fbc8447088c1c354c18f3a08caa5fc6590419516e089945aa97b085411654bb8e964eaaa5cc63d207152de1dc874b25a54ec69d894b1a96229f2a5ac2a729671d4475554b183ae30da973c3b101524b9aa57c3b125cd4ec69d88af2a9530edc0c253b1977252a4a52806b2762515c3f784cb0d1e3ebc42254ad8b3612629d8c3b7276152a65798bb9294a08540358c6707621a34a5494ab84ca1e84a2b54a981522ee2a53c5b90296061aa52cf9f1701515e3b49456a9470edc7d54f0183ea3c026cac1e7063936365c0806b15e535ce6c68d7303ea3652a50c5810aee147aa38d4711ac1527e2dd8fdca8ef18dca3b549d89825262a4dc77b0eda526605480c8a92f0864146824ca4a7134c1d8868d24a538f65cd80a91c79523ea478da8a48316bc92052719e8a49c47825495856a0eec1c3549389ce3a82a48c13d251948ee91d83e2a91f35d40f88d8aa91b17bc2fa8698a9170edc1f254898af601fc03346c189f21bac36886c0a7874f0c34c54878afa061aa42c0a30e124efaa41ce9b06023aea9e1c72b0cc24f0aa40c18300960612a3fc39d023202440b8547d8af2060aa3dd0d902fd51e6018824ea8ef18e43a3519f85f6467aa0ec04d26254ddea0e8d9e85c70e748dc824105c64dda0f3c647009a079aa3ac4fd0b0951ce6ae81ef1ab551c66ae81f31ad151be16c8386a33f0eb41808259233d51b689090c4a8d70ec4349873110aa1e9ca095469856a1bcc18d46978d1a1d4434b546789ae3ff2a30c65b04193e7ea308c3706963e7aa32c3b907c91ede3db83068e8306ec91f41e5a4e207943a0540f89ae31227cfd4611f3e30dc1ce90c29f3f0e74a308c37076e519c15a941128ca25644aa828f26462ee4631946918ce0ec434685ad287e1bb49af831d063621540a381c91f3e1e9c1308cbf281d51a6a339461186e0a3c15a83b7073a030439394258b765092a33d461186e5194a3383b7073a0f8461b83b7051e3f9c811946903c64b44028817ea8d32ee4633868d0d3e3a5aa33c3b7073a0f92a32d461186e0a641db8faca8c710ec3285461878e517e0eb8a7ca8a7141c7a8544f8122092aa09c6932825512637c814b063951061e887c91f66490aa1cc1e5204a078c0288546a83b36240f88df2a827) (ReplayFast.packedGroup 6 0x16ec8bd86dd0d0a3f0c0c180a5182e04b41168bb904cb541492a422d855e0e4c0ae8215075a09948fd87a30f4a157c3bc87f90f6a05b411682c7061142f6a8282a4833f067c63350b78d1e3d127e8c5af015254227b2c3ab25250c1e1d786e129aa42f418344938726124a689c35902b1124e2c89222833f1c8c0cf80c129e6124c1928c3703120eac5798a7d1eca3e848188c5718be134c2c78fd107824c5c27385af24d611846318d1310a213bc3b84fd197721a341a2835905523f9c9384f6587562e04563c38d2521182e052931a892753cc0cf80c114fa25644aa8c3703120eac5798ac7099649ac94988590ec6182c7d084931fa2139c59a8f5d1eca52c2305c9591702039c1c69195079a2fbc193832d182e2cd498d95490c152b1e0cf94f3186e062457983ab01822ee4346953f1f42315c26980a9248d124e0cf8189051a4a94a7092111f4222cc85b84cb158e3ce4193849315753d96345813926363d94a708f45109e3c14a8a831e9ecb1a2c13882791e220c7c7b2951583e61b747ff50b7851a04e4a97860b03aa0c7c80090b70dda1984a8a553d8b3e0434a9e554b8fa648b2aa4c19d2a9154fe153953ea48b0ebc2d7868b248955261ba82bb10165022a79d4f306ae29f2a79d4f32a8f0e64a4555459f76098aa83c6d724b153ce53e83572a0e29f41db92d327220f941f4838907362e045f78af31b1a305c631815d1f622ee41498b3503420ca4a794fb1842a3ec2a83ca7d28630cf4a0cc13902b14fe62dc9418a7970e849fc419f98ce075c5f79529033e30da9e3d50705814e162ce83a101224e120cfc19f073229f495ac3572915484606093caa04707c46f14ebb875e5352747c3292861067e0cf902301820f1c9e347aba4224adc87b90ed037e1daa0cfc19f2a8a30dcaa392b50f562d4c1948ebb06ae28aa3d5d02303ae0684747806920321eaaaa3d023166955165c09023019a06840eb8d8d1d1f386c87b8e8eaa330ecca8c5543a6de09c498d55418d1a08541b8502383da408a169c38b05a554fe34f90d4a047408c633553d812605ca956c2bb2559408e0eb8bef2a52408aa9dc7c91f664ef2a9cc6eb09f21502a9bcda908863692a0ac57b282954d610a94c6aa2708541c88756a3130e6c8c455098d2613029d6c86904194ab61a190dea047033461b839b076e0d541f247ab8cfe3b6c073cc570ce62e02066cb35275a039c06687ab12aa0a340eb80c120462fbc4ac9513099645ec75080a509ce4ab460b83271f5e1f3c3b680caa55b0a341e181d52a5e1bcc1a19509255a0af40d98f9eaa270e2c1c78abaa75b03349d680e68c1707541a0936e81cf039c59a4245838a093a073caf303ae2fbc3d585bb14fa3f0c8bd80a5019a039c1c49513044a0d6461b93dd07a21f243e587a10ef2549c8928e9d048a08fc1238e0f1d0a3acc0d4860b0f0e209c33a8217177154ae2329348aa1f166c2509535093d039e579953701ce2ee41d4838f07a21f2c3bc912518ad039e073819f83ae2fba073cbb92a6e543c3d580e7071e4f741e887cb0ef21f240eb80c1033d096e0a78182833f1e848c8815d182e54ac6588e91055e096c0cf5537aa2630daa0bd457070d503e00c8013017d189e20a803c85a31bc4885423b8de61d1a073c0e715e5067e2cd85bb078a1c9c8bd80a504ca084c1c39457282d039e0eb8bef0f56543c8c880cd2a26075c1c98959177230dc60b83ad07a21f243e587cf0f421ec43bc882f29ee449462f8c572a6e039c9df868514fa0d640cf871b0c9a196ca0786ae833f0d641c983ad0d861c34168819f0419039e1e287271fe216ec38080e7070e504411d82370c4d039e2cd872728ae039c2328584aa6f166c1d685bb078a1c9c05193710d0a1b74404812d174202941328213070e515c99a9348aa1f075c5f787ab2a260e4c1a186f3277e1a145dc8c3707520f443e487a114fa04e45d0950f063d54d620384e88acf099495f87a30ace1d5a914c3ad245152763b6949c8dfb1bf488555338d7e13ec16047ab8f562cd2a98c2bd063554be14681d50776401207fc3ab01fd4af61d792bd06151f3615787ccaa4b147c29086d30839536e2748ed2a54b0f042f885f70d32536a85bc3c1051a08640ea9209057642dc80247cd864e1f323d5c7ab2a4a4a9406642bf857e0e1aa96c5f10bee1a62a46c0190016026a85bd48d28111eaea9290b701990b3e3d582ceaa5753dc62f535b8cb64d6a85bc3b507320a3485b54d58b5a5352a2ec38f28b954965dc952518cd0b46157832705a154a61c58fa6aa4f0c9c60b5525aa261a5aa91c5b92215526e1c7806d29364492a90c1b10421543e052950eaa3f2ee4346951d8d3e3d12a8dd05d0e39546619f83e2aa27544c59a549b89a6526aa81c36b055a540a933c3b724cd130623084c10965545e345868f177554560d88095049d544e86780cc9feb0edc7fa551185760c72a87c1c904c5543626584acaa171b74a84c3430635541e801828aaa0b028c13c917aaa0318ec2fe54a786ea0c728acc3bd294d4476018915922394cee94e879d267553ae32d820e82cf059c9045381877e1bcc133c74b0e85059e1c090de819b2e041338c3715e6363459a94eb03ae2fbc0b38c17064e4e043e7876d099603320b3c39506861bcc0b383d1075229f45dc813925ed059e1ca87cb0ef2)) (q (ReplayFast.packedGroup 6 0x185c32b8b272b9a572aae7d59325a5573650d95c5165e15349c88b32a47b165491e55c58b2a5712ae5cb27166a153c5999391143557263398b02ab8f42a42eb510f8b2e443c2e455c58a3a15e42e653f9876e4fe2ae1c5951f6d4e661ce81af27314ce600480072285198e99c867b0e56198a92cc2b5066e4962ae0c2990732463aadfc3c10b7645ec0c18131281156f61d59290ab770c9c1e655b98c7610c2adbd323130956d632984528f8b1c8c10a87c526bd56ce1c98168a8d30ce4a34539b86b24e6aa2dc34d28b550de0829436a75f08849d752438762490a993c02b264d4cc61cc93308f1f01243c74371875a0dc2851c04b21450bd61cf9421288a0bd2ad8ca590aa22972ad7c3af170d452e1c7914a8e8318543a055ad87560ea41d38b90ab57422c17655a98b1a22e2ad3c141225d248e4918c450a96310a491c54f0aa2316a490d5a71246152c4904b7786a22ddaad3c54f0aa224fa8afc19922bd452e8a5816aa35b040c8d6557f8c2e55faad2c6210841568e40885c2ab43152c60f559f8022001c04c559d8c9217f2acdcbb12af3152c5da53c1985a152c6194497892e4f024b8d57912e12cb681d854096472cb4591854b16492cb62a8854f16595526aa4841aab330e3c84055978afe15d429054f3a9e6215aacad06b0b853a7e23a8e9eab270dec1b982eeab23043c0ad558f8b520eac840558d8032002c04e558b88ea3852ac4c0e9024555ee0cb957aa85b0e74126942d04a1561e1d5906ca94b529485950ab872e42aaac2c063070d532e2c68990856f002c15b810b2995146e28d849aa2e713dc8b95583812a552424e5581a84205d2abfc035083d55f61c7816aaaf7066c12655798aa225d28d6c4fb235955de825841920ea188417955758c2a18641775573831627c2ab4d569083555c630b841ea4ef0ebc93b830aaadf29742a58a5eaadb29dc2a58a78aad716342c5858915b9552601d9548a7130e549c45569873e046401a8170aacf357c6d380c51a4955961cf944505e20bbc0cb9420aac7167c24c5561832e06641065551832e5542aafc41d001a17f2aaec089004545ce15b9172a35b0adc8d646818bc21a02aadd19d0a49273e2c6858b15c526264c489cf03162b324c4c18f031a26224cdd55b1336062c543555b831e06344be5559a77e0f1489e8182a7b30e749ec55578b1a1624575555586e61d1aaa9c37b01e1501e0189406aaa30664104554f8ef24cf2aa6ce8504563aca9e8c61d08314f0630e93d08df70efc37d9530a3070e3c1c68a9e85bf0b7c9e04dbb8e4e0ad48c14d739b7655346bb81f11ae555366dd81f31ae536ee6bf8dbb03de35ca930c5bd24c241dc4b75549873a00d401c9398aa83362c6d481f31b4154fe1928158aa5f04ec2a1552783de3a0aa8ac38d11b554261cf93ff9fe24ffc1c354f3900a170aa70c08d26d553262c58589189d52fe2b980f0a79f00449e754b18b3a483aa3cc013000e04a2364c6cf0d9151b699e8fe928bd1e6694e879926bd4cee039867326751e6e339879a9d633a149038eb0a89f24440c353ab875e0e443919540a4e308541305189a33a4adc8b0d0f70939450e816815a9de3068477841bd837a462285ec2af2a25414e87b81bf02e13f3e2ce81769b1b0d0c0ea916124112aee30f81c6951b43b40e3861f0931244617183869167043c1a3c35102b503360668db28627549c5f742458362513a0cfc59d0a3d03360cf80c1048a5384122819f0b76033406083131f8649c4a829191074225641a347b7812204340b84347aa0a0f142dd818326e22444a5f82e28627067c1e285bb019a1c9c189948103060d1c3d2c3c527560a240a64347874203ac072911102e10c4e122819f018249c2171c3131b1909160cf9371014618fc1e285bb019a03041cd948b22f65204a8281bd068e42f4171946c837b4dc41cd948b078a16ec0c1830f290245ec05187271b1a0e1c8ec911102e20a2482940cd833e03043d280cd0f6e41dc4598a391576532454685bb1f86028c8bd914326e218fc1e2818329021ba4122800927aa06f47cf4245826218fc8ad9409296242bc02e91210bc63f3c12241bd837a523c38586571ff251e40ad54c9957603343db9077033e16ec7e180a322f6450c0608359041e196c27484cb1b4d2aee3db80c1033e541415487a5157652fe9b880a30c7e16ec1e2948122f60e740d7946c95771edc06080cd033e5414154907706b222cc1e285bb03063f0c051917b22864dc43d28abb1b1a244411f820d0cb61c0c27484cb246335f46dc82c91bcd28e64588189121d24461ac83c50e4e3fc4a08838720c608dca5f48b39166062448847b78f4a067c1dc839907ca48c41f38299064a0cfc1ab834b1492294c51c8a19055e0eb40e59371014645ec36e8685014a1eda066c0cd1d55455600494c8819b03340f6819f01824554a70d5050551519631086daa2ab067c3d2828f01824eaca32835722a951960cf87a507325192a6ac45909d152c6a049348979f071c01b815a95772aec0c48bcea4e354141534d8d81d61af23d2c7a524463632546cb1d03122a326c6c19f01464dc43d28a7d03ae0f142dd872722f63f0c0c191d902623632911caf3031230da908c1b5041136361d190d08d7b1af416047a594fa067c1dc92d317de067c1dc8a7d15e62e046c693710146) (q (ReplayFast.packedGroup 6 0x33640248cfe8eeb33c43548ce68ee71cac394819707ea18942fe4765a3aa136c8ef46cb8c42570a31ad3cf27a9176e09192d30251175e33989e28bab181421f90f08a7b141c30686ca85b30b648ff433183124492197c68d20d906960d28eb084cf0ee413342fd8b6a0edc0c141ad8056183c0d64075873a3f54a08869c80071c1c0018f5100ea07fc6cf4077904e378203ac7071b65000e38380031ba61c1c21d843d00ea44f46f040758e0e3d4403b8075040636ca03bc7070e06380203ac7070eb23d4428381ed00ea0b2417e8d5880eb1c1c6c440038e0e000c03a8e2d2396367a03ac0030e0e38b402c87070e06380403a843b227a35641fa8f5103da1d640d186391b12065c8ea904b09fe0bf41658d4b08621bac29e80770bf90bf617f832f0f720bf435085d480eb1d64383843b227a356417f8f5103da068c164860f00ea107c27f832f05fb1eec3dc88370d42176a03bc4650a2d01d6012905480b31c1c648400387ea10ec0d186390e0e474400191bf00ea01641bf83790e520e143958c9d26b217f4aaf8d1d032e0664246825319a633741458d190456097446740598876000c02c8003087618e49ae40758006474438380752396389203ad1d10e0e1d6421d8003227a381c3818e3719323d440f682ff00b2009401d90551c41016601381a30e0618e420f841d0916120428b8774804f14f492540038e0e1c0c70081a30eb23d447b091d103da10ec31c8d311b3e37846d993471b120b2430780271ece06ac17d82fd05fe1e0c3c387891ab21a843b287730f7a20e431a833100b2419420e84ff0072352c00181651ae101660138c8f191a11b42468dfb0456175c02c825900ea01dc0c4838f23d5175e2408c911a72175c6a580392402107a2ebc50b0bad3d9e84891189ec307fc6d94f5188763c760d18eb18c721972716cde9088237826c1cd9f03de362233ac6751efa11147b44827887a374a33ac423088219d23edc8c72886243a3ecc465093d1dd67db84308d8f080c3634241848246723acc7070e16370a363c24127d519d67b7843d1ef9176e36585db236d068e0d186190e161c0c38386751c0236246e1802f0a0e0b24ae391c68ceb1c1c30b8dd287c742a40d541a3834a0f8c30b86570e16068c33a93ab227a05645314675834606941f186590c2e186432b870b1b06298a275c2c91b5d10161668e6283471c1c381861709d61c1c381870b0c32185c0d185ff0809177601781ac880b374c6c48dc31c0200bc19685d7215206b20d1c1a507c6196430b86130c321c0c38382250bba36240d182ab1bf619cc1158675080a13546f491c11a6119d688795c5189d101662f94ad18ad068e30b86130bfe1c0c6d581a3034219cc6d18daf080a1d642eb45dd8c2e1c0c38384eb9ba6141c70041a587c6195c61086590cae2c9c38387030e16195c30c86170cb24c041968ef90e0e1c0c38585ff0cae186430986170cb24c04275832d034a185c38587030e0e3d9c3ba8f5089d70cb42de8f671ea23d8477c8f1d1d6200bc0d084030fb21f6c41388390d8e177433a846d099e11d47c68e2d01aa13aa77bcef70a0e3bca980c5ff17b2572c593832b2602300aae5cf671ea23be4758802f0bae1d6420153018de60bcc15a8a6b189603cca1f93010756460c56d941f249e3122a79d2210d39507e7cb818d283d514e3bc88111f3148ee2cb929aa23b165c2e64eb1a8a63d9a491c59b0941135ea79928a87cb36d42838dc087c7447426b864d0e0e18e4381870b0bca195c30c86130c2e1964ae583e3124648ec4f583e513da135475843e5a23a135c32687070c721c0c38585e50cae186430986170cb2572c1f189232b8a0f9491389e71386165c4f183ff2bbe3bca91dc54f0a9a27b4ae289e6a23b135c32687070c721c0c38585e50cae186430986170cb2572c1f18923223a27b4ae283e513ce270c2a6832913d61be44e5511d8aa2153c4f389eb12f22ddc37c89c30652272a26bc64d0e0e18e4381870b0bca195c30c86130c2e1964ae583e309ae360c0ac913d2755360e0ac913d207657740f7923a89af1c1c31c870b0cae186430b86592b9619343818613124617941f184d7223a40046e18d830d1629fa6c1cdcd1b0610f40f78ddb207a3662ae6c1ef1b25551e6d1843d1b494eae6da843d1b6d48ee6c8843d1b1d447686392dd2535135e383864d0c721c0c38585e50cae186430986170cb2572c1f184d7124613a46f44eb189d23d721f1ceb124760f8c5b48ef117b13ac64918a6b1d62551c5b44eb193b6089415283b525ae2b6c1f28bd903420894aea81590ce640ec61f911d1892062ca398eb092475734ae78b6907d20a5c5d183e517b229acaea8673187e4a9c88794ad15b63124491815d0df21bc460193ab1895573e1f482972b9d577e6e782c91b6957766bc843d1af5576e1cd8fceabb315fc2ba851cabaf522c1f4839905490f8e1cb959307c557560ac903b2ba736046de81ef1b2d56562d49594a95b166c28e857f295a035425055d18b361472887c4df221d573e6e98d891b8610f40f78de12376367aae6c29d2475275e26a84d913ad3e366be8f8d05923d723bac5070ee9447688784df0b2e3f2415295c52b9e489c2e683b52b9a15ec96b84a1223a056a91dc3992475573694d924d0dfd0f961cb959307c9572e38187070cb2) (ReplayFast.packedGroup 6 0x24aa3f0c5b10a851f761db91e88f8f0c0445e47bd8d3a02fc34780a91c8d1eee1a490aa8f730ed467d47938b6a1e0e2cc85cc8ee7044436d47538e02028a348c3c1262d081e2b88174840710f42218dc883f707ec10383f507ee10f422387531bad07ee34881fb0a9e25620fdc94f07ee081c21e84471bae37741fa83fb03f614742b880030a8107ee2f385ef08760fdc103843d088e375c32e8507111e0d64ad38db711fa07ec3b9890a83f707b41fb843d088e375c1fa83270006377c3588301040636440fd95dc8ee7081c2839391111d1d4e3868076840f0fd41038da28a7f16dc29f420787ea0fdc2f7843b1b8a110c6e493472bba179c32e81ff1b1e081c6da81ed00ee000c3868dd12bbe1c861808f668dcf111c6eb46918d220fd41fb87bb0d4201da359c74b26611a8e3458ece8d430fe41fd85c50b8e1612348c3f707ea1a446e284411b8d1a46222843d1ba91a1e27090b48c470f040c14549853606bc127453f87ee0fec995451580da484a287c3f707ea196c22c447387560f3a228c4731d7d0f8e3bf856e862f1c9c2d98fdc840b198433282868407183c01783e30a7908061008e6f0a623b1a100c52f0a5a39ca02cc0591ca6141c72c40598a1614247614041891a186c20c85150a1e198c2e284e2805b00bc201402980820164014802d09fe080a016c02900b201043b98201062e342401686390c7a081218bc02900b201043b982010a92343c32086430c7e081667f87830eaa3442014c0410c4600a42258316805300a40208fdf040a123436b91de862f114429f8317005201047ef820505ca478c3b9919d0c4a0fd439583850e520de42be85810dae477c24782510f721a1c0f98c75214a2e92343cb2f1666152c0ad8a188c4708140148041094b12947ef44518082188c8ea84511905188e01480411fbe1b5c102453f805201047ef820505ca31ea252c6d723a90c5e01480411fbe081436b8764840b00a40208fdf233a081431284010aee1604290876523aa477c26e93cb06961c9c3a88351062e330a102c041094a47542288c83008212948ea84510ee614fc10246098c8e1c6a29fc71b0c7e14fa252cc7b00821294225845106f200a47ef838305e2042c08b84ff0ee618a410086090c7e191c6418c8918fe321c63a86030fc207cc2558c71191e31b2304c041094a114430445d5991614b463f44a5805201047ef84a51906416402087730c7e00a48ce934f070a0de4312881f174a094229fc6a5190d12960208773040200b463d838306fe18e431e831b0afa16042a08c75191631fc180852d17fd080e8ef820319cd10fe215854085d7172c3a842419a0614b468d4059887e0bac02c824119c9016621f82eb19ca01043b9864100b110fe252853e85d7129425c80410ee600a42118c7905d64d3421f863708b512962ea80410ee600b431b8c7f094a321a304c02920b23f7a2eac6ab1905010602085d5190600b463f45d58a9217540208c7e8bab20dc64345498d4a081229fc7bd190913c6343875288eb45d42a4443f894a3452020c43f0082108c100802908b22c9a21fc041190631f421f80290e5231ec23a862323c60b94a5086da88eb16042bb851d0082108c22c8c890402141c621443f8c5a01042118459040200a42c1857703e631e463e8c75040a1ef421f862323c6466ca508c6f094231ac2848475187910fe63e83251912141c3f08c7120761c6a102c2051909100601b91cc80830104102c7bd18f101066428c7d0c1208140208c8918fa186421182010e561ca42be85770b02065c36e851d0a82141c2968c41127e194c2fe420598fa080401491e318de1c0c645852d2021080620084f10ee618e431e80291fbe10ec8ea82010afa0dfc1c18581087e081408b831b0a8231fc6458c7b18ea14b41808a5089e308043dd443f8aee16049be4401990608042218c7e862f41dc930897685f7034c0c242eb8406412a120c02d19d1080e01485830aee4d34120849e8403080463e87730c82321c21d802d19061aa464087730c82321c014919d0c4a00b4641838506f24d4440f882704a108062238c83005b065c30c802c83ef1cac39483f72b3900a601481f718f1074661a86931731038e39587270f8d01663548cf080af1ca43938647062e1bfa024c449190100a6014820118f100a60148c83040631e2020c059191500b6395872907ee5402014cc7b0f0e07b4326820f0f2631d463e8605005231fc0168001008231b421c8c8b060201248f8843b104e47dc64340499916181431781ed0e52208c410901f107a012429486e70d62111c3c88c89080631bc31182ea8093014c6469028805b00a463f862f03da1ca4393909310421a84424914719160be429f402983da1754302843f009220d464583ed0c5e0654634812d0e421c9c4118821104a407c350909b03a2451c214825705f20bec29485ab0d46321c25584a9094a1a446368c810fba012c89180d30fc613c463580570052001420184010b1e15bc40180e3005a1aca175c4ff05d61b6a647c04b0f1d1e4e647864d041e31ec63a877303da110c3c98c8b0c7e2e92647c7730c9a083c63f8c8d8c822e964138c86919f1a2c5d247bd8e561ef241bc72b0e4e4d8a413c72b0d4a32143dec24329ad1eee63e843d18fd1ee637a85408f0f15f41bf81828a7f191429f86fe8f07))))) (q (q (q (ReplayFast.packedGroup 6 0x26c4ac800f0b4e0edc134829d07320f84ad485c306aa203c7588fb3248623a200bc3b704d2003c14e839907c217d42f392a704b6005a00ec90512c1005e33d83b704d2003c14e839907c2179c0458cd30bb2093c2a48400801f21c444c809b12b2005c29f800f031622e2007ccdd04d2003c413809b12b21364ad4896110ce23a200bc09b12b214fc1348cdd001e209c1cc8017003a0edc93390b904d24e441db8cdd001e209c1cc85ef07ee008400b85f91fa6405ca3d823902721bfc1608387129e09044b0868d11d122f6147824a915f16a49af486787620cba007c269073233742f7800f076a0a3c10c90071c6e4fc2007c2690bde008400b800f003a40e4ae0915e904f0ed4147900484b70edc045920f0bb215c412d47e38526241a134c26911310fe67728e5303de3c02134d4310fc6209c04d85f50bce0fe40cf82690cfa248c27343f98136256449c9391117a0d5c1fc87e310ce062c45788c38a962512457c00f0bce070c2fc83f511fe24fc4578cfb0db623bc46c83291ded22f6462854b11850fe6482800f0bce24e40e183f9014a4c6c2f7801703d24e441ab88bc8d4309c475643f98fc624e400785e7038624147229391104e026c2fa85ef002e0fe41fa83570d42237c13881e91ce63f0c134857129b2139a46fc3572722241400785e71272070c1fb88bd26de04e415a88cb11be253c47a81a11cd922f62f785f90dfe38ec7428e8d28e622f271dc5ef0bf21bfc71d8eb91d3207bc4654e3b97fe22f2350c5ef002e17e498d8e391c7e07a437f8e3b0d42390a722d3910bde008400b800f0bf200748af80bf263638ec71c86ff1c861a841ab8e3e99f7003c00e8cfa89573b7c76484ab1c891f161d887c49273143c3f18827013613a23f1c9390a1e1f8a49ccebf1d860f7c00b8021001e007414b915f104e179c0e185f50bde19f44658d732ba6197426e89389d87026c4ac853f1d7e209c069931b104e3afc06a8c4106ae17bc2fc8ec327221bfc38c4ec38bea179c2fc867d0db6248c49c8dfa98830e5c6204ebf904e1f8c26e89390bea179c33e809b12b214fc66e89610d163d02758c3b719ba17bc05c828722660a141bb91e507c13ab6a53918e9ce70e6c8c74e6f8736430a724c4ab1c9139963399256919b0ec434980a9248122f646688c50dc222f2729ceff03e23c62725c09b12b1391e05c91589c6f0cf483448d9918a23bc0d088d89c570ebc8364e258172455a238c39924cd11be238846f1c2d24e646f86731271248e1fc83f5124538867d084e69c0f0ea41e84db7873248e26dacebd2b163b32696c395267533762fa85ef120a1a623dcc28f0f71241e1cd83e0920b026c4ac853f8a7e2262452c0b922f5218e1a192f68a7f07ec8bd853f120a24aa29fc3c50a7e07ec66e850f10c6063c0c589071a5a229266ec53f19ba1d2c6da4cdd8a7e33746dac9171a73063c4384cdd86ae0fa4a8295d6920b17d42f783f707ea02e422c869d0f8f1f1c051453f8a7e253c2a581fb1256143c465853f129e169448288b91a7216f42f3800f07ea251467288f5038a0fec48b8db71b6a166c66e4db786ae07ec495850f11960fdc00b83f524aa116414b905d17fd36d60fd892b07ee0fd427384549a0703cc0ad43fb83f624ac1fd8d029a7324140fd853f07f61d2c45c894f122e24ac2d2850f1196152c254894511ea340e196835d0f961f443bc88051f2e4e3c07994e51271241639389050b76340a482c7e30a1e34dc29f894f122e24e446585a5271e20643b193752502241269bc3b91a59275e26789d69a5b1d2c96b4d1d8fd2204a68dc42509593466aa788109a2b15c42924d11878a0a22687c58d03162112684c0a90981340e2cf8fdc99ff166c292430f877e16ec0c19371061e0fa267dd195013a4b12678c3bd02724712672c6d727413376393949e833f04440cf4c6987ee0fec6344835a2f620d40514cd38042003c1d08cd299b30b049194cd3811652c40938170998712fc94b4c9d8bea179c1fc83f50b3e0234250920f0cf932662cf808d02f1067e1fa83fb033d220e1cb8882991f0f1498b4c8d8b3e4b92640c35702b531b61e293d498d316e4a9748939fd205a2441c2b506660bc243bc2b506660ecc18c485b90ee224c0c5818d10b64cc44414c41876e4aea61ec34f035e0bca5ffd4731ac12e96196835c92ef0efca34450586a21412485c4c70b8514263a887188a0b043c8bc44a983f616f41fb892b122e242c4a2854b1132253c28783510a7e569c4658905065612a445c810f0a0a1d44732450587ee22642a5894f2b4e24140fd892b0a1e232c19583f50a123ab2254c54b129e14fc4b083ab0b521c8c1fb88992b4e24140fd892b0a1e232c195858907ea05741c78faf0f921f2c7d987790e6a3e5c28285090f8612a47a5490b87ea1b5c29181171131223e2d4928a906b02e434e47c78e0e4efa061cd2d018634da350c1ef0f8d026e41a8fbf106a48ec04d84e10fc50c5e0618d2a8137003c41a8317003a026c39388710d42242c70d888f1271242e007801d0136242c8bd8017003a02fca828e2a921721c400b801d018634e405f88fdaa0a36ca447c06d11710c5e2cc8316907b0a3c80a48358bea17bc34c882712c21a2c6fe8c870d41209e1fb83f508aa1f8a253cf851efe129c72548038e9253cc05147e383f6) (ReplayFast.packedGroup 6 0xc40074a19830a285e1b98176942b0e5c96349618de64e0a4acc04f08652546330864101c5253e84a90610db5251e2d8915c8b9f165c26f85ce827b04cc09e850e928b034486b400f801e3ee249fc00f2b7d24e600793f89267003c99c492b801e5602491c00f2ac90bd600782f49243003c9ec4917801e5112482c00f228523fe00793fe91eb003ca8448ef801e501a475c00f28411b2600786c891d3003ca6848df801e456a0f0c00f03c123660078f9e919f003ca7d48b9801e4fca42dc00f246d20ae00794089043003ca06481b801e20aa3c7c00f270d1e2e00790628ddb003c9a04651801e49ca314c00f0dd9182600791508bfb003c9974495801e40b2214c00f205d0bfe00791ee80f7003c03d42eb801e428a0ffc00f215d06a600790a481c7003c2fe4023801e008a026d0470bd611aa024cd65087a358a023c02919fa33441648d1e80830a4c3a8402d8082038c0168c7b005207d46394041808240f400781ff009201040cc80e30c9a00b4014872b0b061ca42be85770b020134665862d03520bfc24a86470bfa206c2ff82eb21e200e4410909b008e10a4655804321920394a048c9a892b003c2c08583005215f42bb8ccb0352066439587290e4e15045928c470e36188485285fd199a076424a42ff808201342c08583005215f42bb8ccb035200b407181ff009219341bc838305fe1b742a08bd52b561c6a17fc041009a00a401681ff00920664395837907063344323881b05de2f620d4c0290a5214b42978cd100ae32aa026c00f005a038c02081ff00920664014872b0e520de42be87270706160430381a90c42422c2fe82ed0c52191c328854110461e140268b0b17b62f540d581dd00562efc3708ca6809b003c016804100921ca4395819903fe06a431085fd211616042be86470a82013442d8cf5058e328a026c04d19f906a600780e3005a01040ff81990c9a1cac39481a90c3a18242fe41a9805a038c3038041009219340d48cf71a02345c31690f10592208c410878521361c6c0d58047000232bc214852900ad06a6007802d01c6181c02081ff009206642be837f05fe1e3c175862d21e200e441188210f0a426c0d480470f163254656805121a51e2e1648c8885ff00a41c18379005a0bbc0248bd883ff0124071802d192207fc0fe8c7d18f607d43c5857d0b0231fc64487010a82216c64541ffa07a0102024c0e30082110c81e8c7e8083038c326802d192200a41c28379070622e410688cf009231d463d81ff18e632242238c7d0c42422c020881f05da31bc6428c6b04a60b1c1158af883ff00a41c183790d860bbc326820d11720dfc63982c9088607fc63f913d063231c417f8b08919f038c326802d0052083459388b98052233c45c8cc8919f00a40fa81f31989232e3b188c5864e3eba461d0e92a1d22e60fa81f119ad1e3e68282c919e91dd65f086731691038e6418c9118f200b401483790aee0e0c2c08c7b18e6038c78e870d05de322416481ff0c7a197430b851d18fa141c5f341ff991600a46398c7b06fe0e0c63a831b03de445a071c1ff01c61c3464440e398ea00a46398c7b0e561ca41bc837f07061b0c16482ef01c61c1c64540e3801e1b74180831b11d6038a362c70d05dd0c360148ce3198e0b2467942eb80520bac6648ccf0596327a175cca505920b3465041938052331c649822b19d5038e32a9136809b00a466882c7194d00b645c8c8318f2324407181fd03261c3c026802d0e56110c2238c7f18fa20dc64386a5190a18749ab402d801e07c4317857d06fe1c9c328882310421e140c28183009632249938c6f01ca053c3c78c7f106e10d464385f1005a21c463e8039281101360268c7483fb00a4639404d83fa15f41bf818503060134138830c83271c3c17540e3992222e4071819289e3544c3e54193832633a46738449032633a40148cc719aa07c41058b2685d700a43038603199d038e07188b905d61dd467442eb9922064e2be85770e4e0f7c175402d805e1e140d5901f005a064c1f687270d8a13c462548b98e26324244cc68f0d162eda438c68f119d216e2968c4481d303a47f0873f86e605d21eac4c907a917e601d919d235e46922a4c1a30cb908c60d082308a1f003c03e955c8953003c0428fe287f7285450c854b142d0fd674f8e0c83f755bc530419f801e187c9a0409b87164a0a007ce4b0136003c45c409b833e026a007c00f113231a44a7400f813607ec2a483f50b4a003c49584a90a1e23d41fd88ca8a7f132484043f7877a04e419b91c48137226404d895918d2230c4a743f58136256444c853f18d21cfc2fc819f193a216c4a88933097a15241fb83f51242116434593bd0c9a3ff242dc53f0bf2067c2a4885b0a964ef44a3485b8a7e17e40cf8855105e216c1fb83f508b2131c326854b128e1a2c357485b913231a42fc819f12411cfe69c85488bf3152404d8959031a22e22fac21904b517be05c931a833f067c44c45e79f66490a2a4c00f122d11ce05c83c104d30864148828684b70f0490c42418df2218a11cc5b91c4900862d9873e802f0e3c239400f804207ec00b8269001e0a741cc809b04720edc1f0885b07ee0fd4495871308b108e6134800f053a17d42f3808b254e334c2ec867b0a92468c200824e804309a41cc800f003b0a749334017813625642638017003a)) (q (ReplayFast.packedGroup 6 0x249611383510be217ec92786ff1d72240c4a586e112b9243683e835c920307c463a48f1831e0f52470d4831dc5235e0cc819d068a4dba469ccab112923462d885c8916316a439a48ab8e4e0f147f843db876e0f6a1f3c85124850f6e1ed837907ce22c41aa83db0e2622ac46448b187b60de41f048ab8332065c6748cc703e23352435c86b11b5222e1a583e090d719cc49a43db9b66066c0ce838707b60e5c0cc819d032e22ac1fc874b0e0e0c6c44a8159025a21ac46888d311c20ca415790bf2722235a435c19711e6240c0d083291dcd007e006801f025221ac0ad888a91570f6caa888c891431c1c18d487d833606741cc838690d7089c669886b10fa2284478818d190223b2435ccdf112a0d5c435854b02a604ec486818d115521ae1ab83450be200544588901121e0abc0c4886b124a054c096813b1292256c8148345120217a40068ce108b61374210495b864a1c4c3859371217e256a670c45508b212e432687130e164dc44ad86e11ffd24964928153027615344a44cdf82b6225266ec32719af0abc85f4cd39a76142c6b64cd18b6a48aa667c41d0a3d32be27090c692331d3c9c5489d8b2e137c85a47bd9f4642723d6c763213909661bc8174844f225411382590f2622d212cc7490e9e096448988f312ba0b4e1c583ab2a764a0a113c2d30e922574169874f044e4fec48945d38b2e496a113c2d30e921d3c12c82270ba603040c488ed123216d492788f7113a0abc3d683c105521ef23d6d3170306243409690be85a7174c6b8818912260d5c65742599192089e1138cd106b2174c2fb85f10bd200349278ccf11e6240c472838b064e0abc1d383cd0f921f2c3d68259116a16647d0903107424a6c210894102ea257434d80f30d1a0b4c2838f4e84b323940608199002a006c0ae8189196e3a4c3df8259017e38fa664c5f70bd23e841d0867b2af5089e66883590bee17a433e8cc9249e43f40cb88f311b6240c1d38327055e3c6c77383cd19be3384113909e99930d640cc8197041a174c0608cc9054e0d640cd819d0cb605640ad802d078204ec1c383a30222249c4a5854d1281334666489128f7b238c06085f70be2005400d87bc999f0d64146955099971d2496f4cc986b21d3c657c15b195e4e2a660c3171a69174e2e98cb8995f003400f8cae997317c42f48199032e244c436874f06ae431c90e84e1119219746b945d38bd20664006801f0bf623cc436838b249e488448188e5064e0e9c65c85d30b2a166436d8941025222d407c8cc103962324662c35902b5330673085071cbd32e694d929112b932be2ca8599025132b62f3909c99570d64aa84ca78b2a4a6a652c7491a2123061a1865b0e3522ee26d85c8913b0ca419688f690f7050482f487590ae49aa411c75723b5207e3e4909c85a316dc168431989b61742000c60723e2074c4118001233105be26d90e0809305bc45d889d10ea03040cb8199041208340f6819d0cb60c6415383bb21be0c6c89e8d23124e35942f480490882207c6b34319833200340ce819700360be41d9831b06321c1c89e924d073602647048e0b1c1e384c1648f6682df0ef40b7409d801a006c04c9193013905be0b781991176067418d889d0e0655820b7cea70036003445d8015018221d470c80991246330443d8eb7054e065c7458cc1033606741dd838702de396416388f291770d0c44ec8c9113a21d40608199001a065c00d88bb0132230415583b307363fc4a398cb89183329474e48bb8332065c7048e0b03de383a44ec0c1067e221e1558d5e90eb03042fb85e9032e21d445d806f194e221c44e88c107360a8433e8caa910f221c65380c1113f45ec00a801b017d221e65388bb00d6221c43a80c1002a006c1de80bf27aa15c42be85a31fe20e24656889f195e02a471f4cad80d2405c656891924c6238a656c95d033206741d583cb0f923ecca858732994f22ec037888710ea03046538cad0bee17a40cb867d05560d0caa64ca7994e4a92657c3431139329e1dd88bb0bd206640cd8197194e32ac8048282994f50ec44388bb194e0eec0cb954d195e09e49f44caf9c7208ac7204cad852622741cd88c0917721d445d83431ac2221e443889499573a8c1158e82994f17dc2f4867c918301a444e936b1181221e1928199033a4dba43acca710e921ee1d9839b1fe121d66af887b1ac207b40608875067a0aaa43ac06f195601a443a9019110d32ae06081ed055521ee6b0834510f5329e0cc819728e532960cc81972a4e3a4244ec8bb00d6227243ac87500d621ea651c3bb04320a1c1d0838705760af40cf807f0122008a650c4bf24b9327e0d88208993b20ac8bd476f8c7645022ebc5d71355032e065876f0b85326e1018dc4992b33948258b7698d700440038c6a992748ac36d4c8b8b6a173a644c3a928d9321e1e090e498ff16ac2628c7b884a12d2639c3c1017205fa636c5bb18d931c61e08b0884931d241244c6b8b6a237c05a818098d30ed41498fac988f0e6c2cc920517aa05d2622c18529021e3a3f1c3550fc52f6e27d81450a892f5617e8a612725067e10c82811fde067c12547438b661d341dc8742802f0e3c4498016977f14849a1851c964b16d440345e78bce1f22585c5c31a3a11da584c5b521ca003c0c142498b324b2211ec23d04920e1a57cc6390cba1c2c1044a6180ba) (q (ReplayFast.packedGroup 6 0x137406f4803800233241ed47739192000446945fb8732430a0cdc0010336065c89883da8be336046f581f11b2d007e1cf94e0800300042fb85f10bd206640cb85fb052e0a7c14e869d003e1dcc9bb8dfd0cfa19746fd886b0d4e13746f44773800217ec14f88c8803f00042fd829d053e0f7c1ee83d7119217a42fb867d0be206640ce81971ae6574c7f8865d0e1a21ac2c182ef254e13749e4801e8bf717ec489469b898e42022fdc8950ee617ec000869b053631d446447dba0fa0f423b9c895044e22542fd80010bee17c40cc81970ee622d488a88a50d36063409c869d0536231c3ed9485277e1d646b94773912a17ec00088030d3700042fb85f1106a229434e82a3277e1c1c34d45fb912a00042fd889f0ee6243a44fc0c119711dce2fd895d0d1654b400081990b7a131c44f88d711c623dc9218855105e1abc326869b117e072c3a88f108bf717ec4ae88b5071e1dcc436c18d1f4d1dce11389548bf7000440182272a5a227c15183590ea21dcc46b85f10bf6056438c813b0dfd1dce2f485fb02b656443b94803995621b2113c22725d2200a44fc199033602e49d3487f842a52ba237c46f1c2121b60cd81970116392a34dc3592ac111466da846f08a10cbe6c18dc2813b34c41158dfa80930ec41974047865621fa00ac4c91da5000643680471226000404e83c3002a22d44a48189071e163426c917b0b7609e43a385a70de642041d38902802b011c48980010e4e02741e1886d0bee17a4006819b002a065c00d88f51fe223cc1c483a1055619f446d869b12aa063c0248903074e0abc19383cd0f96227c1ac8894913f3acc7428cb5196e48ba34dc0010e4e02741e1819b0036005400688f5044d027644f8001808e21b42fb85f10bd217ec0ce895d124e24d4472869b0d1a027465f8edf000224841138750813b0274489493592ba244c2fb85f10332066c14683c111921a6426585af0d164ef41458855014a1d7c4178ca10d5e24d43268fa119aa200c51c4927808e244c4369515122625747d3809d831e25544a4889525d2089a023c86d0bee17c40cc8e6112aa011c464809d12ba249c46d82a5076a1a643459311116a0e6c6488ccc924f02744ae804711920e6414788e5076e324466d409d813a0e6466b409d90da39844aa84d9013a236a023c86d1cc2255426c829911b6011c04eccd722f60e6c0528d0f1169011e4368e6112aa0a6414983b7008e249c1ee839b1ca5011e2f885e9033217ec0ce818b116a22541cd809d06a64e449b3936f19ae3fc436d88f312961bfc481895d0dc2011a730c74f1882089a72fc4db218d249e4ae85f70be2239434d868d0002249a729c8b5001a006c46d809900d6386a455c8ab0ea133e63f3882d0d59339e1e18ce699230f7c6488ff099b717dc2f881990e5a1a6c3468ccd9fe2333467c81ef19b502761cf810f013a4b1263acc751ae1392e1d082529c8b1b247204e4398b2449457a4e418b3a10a47db4b2da03a2cb218ac0bd0176008c47492ac86230c541888386840f081c0c14e3b809638ea41dc053107538fe31284009c7702fc0bd958481fb112c21a40e181c203f271cc1a329f1000e38c80030e3d285e0c0817f0ae2285a172c2e52369389e0058007029933dea2994f6828316dc0a04bdb864e005a0f0c33903c11f8e2648cf6847b00a411e46fd876a1f8a0a0c1410df9212e2bc884a91a31654468487b868a21ea366c5b917b518461cc86cc8bbb18442ee4331871e0cc20d6c2cd03590e161be838492c31d244b041f7833207da711c677277133360148ccc9c3b0eb47e54e1984ba467a709d48128050d8e1b195029c1f191ca43485ba32a216a706c3911f6107861dd81e09c134f44aa4492b873e24aa3e6c38b0f990b161af82c49adb00a48dc4d618762504a40dc3391035356e1d88fbc9a7316ecaac4d35a74655a23a0c6130e810b7e01482de90430d44a834385870a2082144c3b90e960a22691d11305d645ea68fd42b25f534761d4855b0aba12cc95f87f506c24ea2672cb77233a339266bc19b033a1c9c1dc838690f30f0c1c3473d825a335a13bc68f1dbd000613b8edf076e09dc1b983c50ea2000440189128003089c2cc817525d20004389834f19aa21e2000c2c3032e3a240cc8e97033a3ad417781ef0e1a1c0476a8edd0602000421d844721163b0213bc2770e7a54b213bceab0bee17c413b869c90fb21f41ed48358bee17c441a4d178ef220441ea4d058b1a0e3cac74a39947203040c793049a030c9c9c44cfd871e507a67dc4c9293133de0548d0e99eb16349864cf38ef220449c74ceb87264492674c199032e387471181ef1c4d339e2d9874499c73e74a28432f89b20cba670c68d099e561a66fc58d1f3133560cc81971d2e3a240f88ed499a736440f88dd6998f1a3492181cb2a8932ae2fb85e91f4219ea63ac199032e356c3898bfe92b70f7c74d494992aa200e4018894924f066c0ce8cbf070d200e11383511006249609d81589007249445a85f70be2249c0c4880310d9249e1138925124e0e7445549418d1e4afa493c92511b616cc45a874912c2240c1d3946d223a24d2492c895124a252c0cb822716ee25041928199249e240c19588c90a9a51844934925844e22d42fb85f10bf622541a889250312252c4ae886d249e488437f890311ca1a6c370868d1ec5) (ReplayFast.packedGroup 6 0x1a2c256487590b622b2432c85f272616d4444872308da1d3c8638fc924564e2c25c80d3127a165c43285ad10ea24ba444c85f08da1454668888d123d21d62c988748f071d3c3c1487587da0fcc1f8815d00da28e2097c303025d11b62d8846d0b321734439c74f10bf0dbc48a446d86de11b442f8ca51235217e236828912bd11b62d8885f10e621d40ae836708da229a43ac68b0b5e1c8c1f783f1122621d43f883a51fda12da439c8b70b2624da42fc5b10b2e172c26f836f10e6217c99188f9194a246c1d78b2890e7165c96a47e5a2f647dc69c45cf8162065c646451f8332006c20a851e86df1f94444836f0a2a21cc2d987490b9e487c48e892f191e1534498487386de14544398597123a32fc49d48898fca0dbc44484df0b2e1454442926f113532fe2618a609137130c530889a90e742d41b784b909be298449d4861805a16123f2c8610a2a332c3f248618a2a21842618ccb10e629862d783ef07e22982218c43108661784003841c9123014c823488d911a15344484ca38c8a10d2648c3a1206a01fc0ba809111692c2620d8419000e46c2521c4e521c1239e88185430dea10d223dd1151c264f3c838446d87de0fc425f85af148649aa1b7c36f0a2a0fb445b89290b3213342368b090b1e250c47388dd0ce611ec94a806900de257c0b9886f078a046c46a48e78b6a0e84934885d10de0f143f2cc9112bd11b61b788b70b3216d42368515125213343f6879f0fca3ecc65188dd0ce60e344738a19014a1fbc1f783f1277a12c44af868519571d2405148e791ba19fc28a83ed00d24a744739221190e139486b80351ed5328e2cc83a1206a01fc0ba809111560f149de895e9613145449484cd07da0fc423b84790ce601a481a88dc86df328c43792210b2605741b78b0912bd0dbe2c9815d07e60fbc1f884bf22f60294473889707521a3c64784b1129a1fc42d5877106de4afa584c3ab10eb1c8c1f983f10b5e21d228ac5b512aa145427090b50a2a16d47128cab0d3e138458485870b32257c39183f307e216bc34593bd10a21dc40ae8d0b097e229a65cc13b22061c240ac4cab97aa14564378b09192232ac26d8937161232ac25c851512be092445b4cb58b320e8481a88d302e932ae65590e1116d32ae4378b091946438c49b4ca389a6145264ec2b5289132461d58b29a4d61fcc5944c75856a0cdc9654c7181e631ae03494fc96132c244378caf1229311e1d88c45897e49025eac4e11f7d2c2658490c712292ca62d783ef07e21a2ca864b098972136c5848915126e0fb41f783f127262c04052859300da11e43f287ef095e16bc4af4b09922a136c49b907b0d0a12e41f683ef07e22c042c9806d08f21f943f784b1014a4e4a580c85b116d14561f683f10662164c28a4a678d16132c9204a61a77a290e34592489473473c23c495d87e60fbc37085369177165c45d49558b2e40da4a8c32502b521d63e08874929712e42e849498b72497a49fc397214d24e605483a90992063c2d38d1d21020f541b092a9101d24d6214818692670124519482387561c8c10a838d104524ae59486731601249e24090eb20ad2336024855d1199248680d8cea92270fc41f987708faf0eec97a446f89521f5c033445188a211ba487c101095121260f78848920b0a3490449038b6a19440c147418caa06bc7d48741247e0874368802291ef12349e848f382724c6c0a880b1016a0662074c0e90b0923be1c6958e91db14c42968e7c8243006c090812700fe3f3a475c03729fd23a610c828a91cb02e414248e3a4d6132c7fe48df8d163e4246dc4d919e9236652189fd01f2299a0d5c2cd276a06aa000c0011c89235e0008e40862b000418a48d58002348a469c00114c1233e0008c6a827b000409e48b98002254245ac00118e122ae0008b08914700045ea48a18002328a43ec001193921760008c4490b7000462344a9800212a2287c0010a1d003e000800e9057000449f481b800224e2401c00112651e3e000892a85eb000417a478b800224123b9c00111dd1b2600088ea8d8b00043644651800223a2314c00111bd18260008e0e83c300040f045fd800223622fbc001119d17a600088b8892b000442d4429800220aa1edc00110350c6e000878e85d700043c54227800218a20cec0010c11066e00085fc8333000424a4197800210a203dc00100f5038e0008650808f00048f3404580020baa011c00101c5006e0008022801b011488d400180021dcc45a88d3003600340008199033a066c18d8197008e31e443e419b801a065c1db83bd008d065e0008da0803700040cc8773032e0fe438388b4801b22d43b98001033206740cb88d707f2006c1b988a10ee6066c006832b1205066e00088d71b41006e45a800d044e0f1c455400d800217dc2f4800d00361b141ed819b26aa55ea362c6c5000206643b9819711ae0fe445a88ed0e1a00040cb8da11b5e0b246ba46c5803600040cc8773032e235c1fc88b5033a1b1200dc37300020de443e8912801b200c46b800d000211c4489400d8ee60004006801b07b6235404c885d114601ac67448d7916a1dcc00088d38332065c389948e919305c40b98373118f15c40c14881a22a1d42023c773008e220245fc52d1e5d22d60008db281c3142c01580e0913f0e2cac748958de24efa435c3b11f81200e4018912906b)))) (q (q (ReplayFast.packedGroup 6 0x98a729c399076e4b62705cc33047e27ac7058eb51ca6319464893fb15dd3ad60c48c9115dd394e53c8ce7047d382e619823f13d62ed47058c651ca62bbc0c4838f1cc33e9c6324e539f4234e46294e0ba22a45ec65a8aef0312394c68bd23b18a52ca61c9816a847f345c11f828f08e229e211fcc6313d629e45948d171f422bbc0c5858d09b22ed4433823f18c9345e5948c6313d6136453c8c331a2e063c7d08aef0b1a0e3cac78c650b4e42041d388631825345e63189eb1866383c5da4b2993d629e46298d1707323a2453c89eb18a6345c74f8b3318c6162c26c8bb516522bbc0c5806d10ce31942dd942722f6304c96881cb299a382a594cbb514f20e644f58b291cc1345e6318c33031e162c7078bb51d6a2bbc68b83309d6b1edc415891318c93ace2f291669d63165c2e284db10c1069638c8003034a1c7a756c063282e161274fc39905323fd274ec1cb28d5339e1e1874923f2339c34a82eb034620ac1dc8ccb0823104422c4e9ba7da42ca74cc8a90af204048b4486382724a0437988629c830eac7204e97881612723dbc3a10f6d3a0e1cd8fc31d064c6a749ce7d05811eee80c953d010218a49324369851e1eea002c00506d13a362cf90192a7a3a1c04081010c5222a2745c3991d130a3c933456d8ada47ea11fc357076e52dc3a585bb222a34dc13380a3026245149a493d52856199c004950f0252056a11bc237047e0e1a742c1af041a1c341794e838ae24f7a594d11502620edc2dd948122f6509c3938e6d165207fca1583870bb247fc35e8e7d8bda17cc739c69d277d39b608680910bb1398669c8c649ca7526c57783a922f6445465a8b7f00de517ca4e87ce85b30eac1d38c14812f0f0c393821927660a349e5809707420b6412985e527b600dc0e242d98742025c9e5838705b2094a648c5991921392e1ce93990bbf0aa4128436986d2177a002c369000936d61b490fe88a311446da4e458b2e136c9374e4187522eda708c42929d1383e34789389b0750d47ec814c9a733f443f992429a63406440590bb010219444544d23a822513ca0782c09a331d2c6204d07a74655b2466c4c91199236e57788db16fd0af67f7824b033e0af411e4cf5856a550a674c12d2265337e15a8d9499b74b440f180512265335e0d083291df13356349894a999b0f046438183026210a2664c599240a05d40188902997f0eac5634903877a240c02e90e4965351fc962805d0c512c2e3a5925496031a4c25e924694c30eac7d2935e92bf0294650495781d624524a6c3ab071a510249dc3a921012456028814c9227131c34595868a2b0424a72446d9a324e3a1f9c28f07e30d2c85543058f621e841d381cb06090fbe205931e8773191449d436f814a4c621b4c3f106de0da41f7436f86de0ee448a838f07e60f421f8c7d1100a0fcc1b78cdf0a290fbe1f9836f0a2a16340ae85a712250ee61f883b90b76060c1f983ef0e9611b4133491f8c421062400c6d729a50fce40083f18a2a0dbc1f983f112be169c99687f1123d00761cc801c900314542d3836f031a16340ae83f307de0fc48bd80a5129a028c9b886850dde12dc3af88011a2224ec683494d8e9624524a1c29d24a90c2e18481f3061524ee8148439126f013c5d0492f8dea1bac011492982760b421f6c3b70b7224bc3ee436f86de0fb44ab48b78ca205fa44bc5b90336061a437c6d727e911e6214818487db22dc1f6847910de250c2a58897129a2ca41d5893a90df0fb44a1886f0a96225c464894c9227244c46ec4c72b4511e61f6847891130204049801a88f3257c4a1854b08f2225a1f6c88912be225c23c889707da24dc088854f1252539427b9379222a45ec09b92fb2a7a21f486c43ed912e298446e81110b3a0fb2530d367122a063c97d886f222a45ec098808511f123762d28479991e25321f6c4cf0b160fb41f88a61271e19cc40888dd0fce0e849fb847894c30fb41f8858b099e2c2a51cc40709ba576424d4889912e4d9c4448914942f1f942a0495d878a2352432cc8d011a167c432493d87a60dcc98b48c9927a23224a5c21510d5232609d9317263223241bd8373016a05d4a5f84a8927b043408088f92631247e345891e92774e4448a493189e64cda497c8d3030506f63a581bc925b13ec0a2810722d5247e1f783f1098e12b248ec5a7095d246e1e992fb06ea0dcc0428079286e23e4314817e921323e450b4865aa7a04040bb837311f205fc50c813710ca18a247cc0b511f123ee98d888d11f302c400d48ad82220f4ca9e88ac918f1d8ca2f48ada5f60dd404094370c52006c1b993b702fd22a61e0842902fd229e3149114913722341de859d02fe06140a1857b095211bc43a488d816a4c4a444c4c714c1221606792508b9f173c8bd4875832e44b2439c751019921962bd846e8b9f02d42e7485f87360edc42e47f7876e231c74341bd988206f228ac36f12ad11b621c8ec886df11b44a687f710e6217c28a836f125a16cc9c985d10b9a22142cb8fc901a613921b7c54d06dd1fde1b7886510ea05742c8854d0b5a1c8c48987f710be145417e812d12ba23ec927888490eb2c0442f486590be11b443a872310ca0dbc1f783f102ba16442d789130fe22222432c85f0e9e252a1b7c88d06de219448d8ca712112236668894290cb217c432874f0b6a216c90f88a89113) (ReplayFast.packedGroup 6 0x42462c68ad4a0e3119c0cd906baa463dae37a8f6aa0c72fcc63094f715e9135e2d484d691cf04ec2dc88e691b313242de84e90b72260446c90551da5236626485bd09d204744c088d920bf1d4476948d9991e13640928e5511b2154453b4c2998522f4c6758ad69cb7049480b8e5aa0b3103c22c505589e61d4450bc6f1142d40de1c7899093bb27a443389b6936726cc43389dca05f1bc43a84491892216122efc6f10bbd40b61c7893a9ecf3d9c041801aa02f4d4c4ba5013871624ea43cc727043221e27e0c5e108413e7625e89e2932f45547e0845485af115422d8657084104fe2f085e50bc60b0484b411d932e0e8416b859d270a0b4408e8111027e01fc0bc411d85a21bc42db84f30a82014c2ce811d270a0e847ce810902413e761d081749c431bc42db9012802b139c00a42d785ae323c4cb477da04a083415442d7932e1bc42db93bf05ae177c7b181490ffa1df22efd0150a8d0b5e4cb83a1222a3d8c16b8170889b44d47ce869c85af265c37893bf0b6e0f142de9115202619047108f630d9a1c9c1d08fa10bbe463482b8039089a1c6c16b80748bbf1bc49df845d0cb6195c2ef85f30d8219ec47586f6a0273d8c3bec77d0a81177e22e90130cae3e9445c85fd043a177a80ad3bf23ee2e82808c6671fe301942354f4b8fa220149c74e83858217b40f4487bab4e40f443d4c9d867232724cbcff11f423d2c2dc93171f8608fc98c85051d863a0c1d280a50dba265a7fdc4bd13bd3fd625e89729fe33d2c4bc4fef8ae646ca3bec5730ef93fb621084589fd30e049cb4fe38cf219dc0114f679ece006a7eed4ff1fab3f7c22c4fcfa9da37ca7e5c4e9093649f424f4e85869e3a127e0c42123be185c30e93d29f7b1c0438482f09f7300a4a374fb78b5241ac1ea4fb187560ec4ad74f6380fe3d8a7d4c1b100793e963298657004524d61e089349f3f13e42a24f9d858250427bfc04d0b093dbe99a8e229ed713cc362892f1ed3104cae84f6783fe40fa7b1c09103353bde2ba8066848b086414682449ca70ebc52641279ca64534093424587420912462c38b118904fe09f8ef6994301fc6504eff8b123bfa7b0c58b18b13d4621185469e9f0c9c52a4f4b9f4226042de84d90ea24f3278dc37d290207fa78cc5b9078206140c1814508513c061548ea09dff162c6284ef980462c0634f8e2281f7006c07d870916013bde09a801a9dcf12f44f24edd83fe0e1a580d2f3003526be3f78918930316e4991898107423e844d783c1043206140c180bb03360244a3f81710efa00dc2bb8253070e482c8ff49af930226bc76e9391160206f44bd4b018fba02947d09323139626e44f183af16013b8e1d88b009dbb26bc76e8ee29dcb4e442dc83b7030605143ee83b729020e8405f942b001204842ec4ee3a7220a2453f4edd935e260476ad3911f4228ec763cd3914e126be76389af12f13b2603f80670aea1df2763c9af1d7f063c53149bd9a72296a4d7c9811f423afc76186dd26324c8c7418505014a4c5c1d28c8f132f3b1c4f785a90e66215442c87a70ec63b244d789bd132e072c34982629d930e2c1e6832d064e2662763c9b113aa2c044e84ebf9302063c75f4ec38f6e4c6409d85470d9a440c0278573003601743be4ec1809e006a75fcc8f18763e8475ccc271a722e72741c13b1a25331e457838b064e1ef24c0c98107824c5c4cdd0cd12f126064c090cf24c204ec6898981a6463a0c930899b191e4c640528981031e062c56b8ac11cc22a924c0ce8324c24c8c98c80a5191e266c75c8981130a331c4c94eb99d06498498c80a5191e266c991818d138e26c473089d49d1b1a4caa292429d074c8c9c887dd014a0a24741897b12da259473089689d0702940c5957313f227d45048e61839616a49af868d2a89394e0098007024d34b634592409a2f136c203845499cf255c1404ca18122006a23ec67308f91fb637485fc8a2b13dc28a479f974253a43284233871a13642c5806f0ce632849c7856308fa1fb43b1879f046532861c6881110321fe43b1823384660d94a2f423380de19cc1194ac78d1e43ba48cc5a70152236e3478ca0919720641c588ca8c8f191c37f479ba0060b0211fc3c104320e843db8207115210a431494890309081e0988101040d08b646d823f16fe29e44f58ac715de345c619822d18ca339c5da806b249e304c2da83b51f921d3c48c922b05264b4c2cb8c5b16662fac62980f90f35339e1ca815d0d1a0ec410a8723076e4e4c92780a5182647ec1578beb072e4b62116c9eb14f208fc5bf88db158e2bbc68b8c3319ce01aca1d92e117d61d0c36e907b0d0a0bf4927812d045a304a68bc23f16fe2b1c577839513d6062473089eb14f208fc5bf88db158e2bbc68b8ce799ce2ed268bc1891a5a345a563c8db10b608fc5bf8a7911b64ba45f58c33249e304c1d3832704922b1c6324e0b8ce61ab246dcc63047e27ac7298c650b52382c577818b11b5382e4f58a79047e2dfc6318e5318ca498c5da85a909b2382c7468c531d061a2c3398c13075e3fea729cc6313d6136411f8b7f1ca62bbc2c6818b1d6f50ec4224e5394f234dc705c23f16fe30cc1c68c6313d6063c53c8e6118c62dfc705931115dd382e6318c331c1e2ed41c6818f0b763f0c4158c130b4e54f41d3853f0b16314a11fca79047e394c7054eb58396)) (q (ReplayFast.packedGroup 6 0xd2c4c0947f07e63c6c7dc8bff02ad093622c8fdd092e0932137c2510c3e092a129c5812a660e1a0ddc01b1942019a0dcc58b175506ce10d8ec8824300541cc85b9076e4e440c194811ec605142ec8121006e06cc10c88bc83673b9400a4157802a4e441448ed5143904761c98ad4807f111c6e3401582ae274c01f8463002900fe01f81b325fa055c198811d130206e4a6589d5098e1a2c7158c9d138d06e600a81b30662055c10c86c1073a16e41e08f190d2206140dc8095035e56c412586770cf23f8c13c8271125e1df20d9c15713a616f44c0811d0662055c01f81b31a22555c34f8e2305aa238446c41b3807e277200ac981007e16f400a403f807e094c19885bd0bfe1d4201fc15713a6403412983c30e4e1cb410c83311302089429486c122a61bc42fe81bb0daa00fc32b93fd1ade4e7c2de84d909ce35f47688ecb05c21ac43158e550dca06b41378842807f0cc412991530d8217f436a81bb0de21c9c1e194350e5a08641ce8981044a14a42de84c909d235f429e86790366560c37b824d010609cc00d803f1ade3b4474a86b10c661b9441f88430f0a1e540d688491caa0b84757453d8de20b0c112887b1ade3b4475e86b10bba1e2441c853c85ab24cc53242538b7a094c23182d5191e1d42231c46306610b562de811d06621d442db8727205e0e74991917b078a44548c893bf22aa38eca15908f05aa3a1415442538b7a1d444eb83310b7a094c378872706620e7408e85bd09ce265a4ebcc8f02ae0cc42de82532b6124e676f8e231f4a1a9476b41af873a3f6a0abc1af02ae0f0498b89788efb3e94215864a8db316f426394da835f06bc19885bd0efa1b6446c8b0111c11df664786d982ae25e216ac381073a092c12882d505b6461438d41af930226cc2de833112721df408e8157299626040d78c950db11df663a8750835f260419889390b7a139c2638f0106a206bc32d845b0efa4dca36cc9d7191e1b6249cc9390de21b7408e81572996260426384d712f524e649c89dd930226ce2de84e7098e3b4a49cc3310b7a24e4129c2530ea124e649c811d02ae532c198839d130216f427384c71976265c489897a932f16e48bd9115277e40442d085850a76265a49cc5b90662055c49c897109e6130436b85410eb61c5249cc5b90b7a41544b848e186a240bc49786d503461c7a46cd10309f204ec2a383510ea21c6438e86d50c763be243dc4190c42382236cc9dd0aa226ca318c6d91ed11306279854100a6442a231c5b90dae13cca69913b0b365744406802d0a2e3dbc83841578662055c4c085bd08c617fc3a884c1002917fe1e085b909e61c9c8bd94350852285c20791a688c70cc40ab8c9d023a26042de82532b5a1d442608463071e41fc4c0811d0662055c2de82530ea213044e783d489830cc436b89810b7a534c26494da88c7273c26c8af50b5221ec2e142538b721b5c279839d0e4e0b44378917b078a4efc2a086411c7650ac89083811fd2392a0abc253099216344c083d510321d8c40887792afa01a423183c1043216e41c7858d06620e744c08c9d02ae3c640c281b9049609e41e8958f22a60e9c52b44639302094c2c685a7071e0cc464e84632b5a14fa231c58d07aa20643b1880f0fde169c264838f0de218c49df868507a224e41d38a3084a70cc41ce84c1078208649ed85b908c604744c085bd193a555c1ea88190ec63c640c281b9012a092c129827104f23f8c1ae91530dea0c943a888e11591130608e8e0f1559118e08e956b13020f5440787ef0b4e1324198811d0b7a139c260846320bd055e1e091ad06a204ec84484290226055a231c6c122f6454c13f85fd1d2a17fc36a819508c63b42260c3d5101e1fbc2608e0f12262aba43dc80f1f6621ea260c5a70de245ec9df80a51c1e1a142608aa690f72bd44578aac86630cc443d89d2895f169c23084bd095d21ee61488d909e6047419894cb13024cdc43d88190ec623144e54c298662270a46cc8d91302047419889911852204440c87790ec653dc4629323139130a608e833113022f8ea658f9891b30cc408e89831302169ca65887b101e20443f787791f2e405c26389130c62271243dc9811f310cc643d8f6b09e62364198811d130213242d38be30b1a0f5440788111f661fbc3bc8ceb2b6603cca738a5b22061b7499b863117ea4a8c6144f6b93020cc446c8be30b1a0f54408877929ee30b25f1c11d06622b52527cac1255e2b5a46ccbd10663132446c887b023a26045f1858d07aa204440c87790ec60cc47cb88c501e6293c27994e7266e302a527c58d07aa20443bc88190ec62314a7b880f0fde169c5278631113e418a527d323149d2f8e43d811d17c610fe2c385b92aae273c27994d31ede3dac21f86c497c7260408e88d907aa20643b188c526462b2246cd093130216341ea88110ef23e5c0798331101e1fbc7d985b90b4e21ec08e8a4b027618c446c84f32216539436e888f17c523662c683d510221de44078fb3277a418a318d17b014a2362231c5290e5a1bc48bd93bf1ade029434286b1096612d423186311b69424e08e8abc91b304ec37893bf0a8e1a1421184b490f723644e984c7023a23644c089c32126532c2d385c3102220643bc87631f2e23143bc94f710f613cc99b89ca90f7405c43d89c8a127532c4c185a70b8620643b188c52b6d) (q (ReplayFast.packedGroup 6 0x21d40cb8375010a12a4328926c9c3b23e406b4e198dae1c7a704c60103a501161d080449b87169c7a54915878a1c9c10c9435052202e47ec8ba1122a0a026dcc5bb078a508c8bd4d798fde236a022c08b222a45ec713804502e11ee610f94948e5f0e341c58b4a8ddb02e4712888d18e615c42bd814308de1e3a351c3a917790c564d3933d130d0916122831512091a0634090408a671a7c351447f873649421b3c72308c21a2c397926b095a14cc1b3877083f302e414b83b707320864834847f0f72333c80190010dda07e4a4b4ccf8172533c639497392e6279252bc58d1225005600a8a70943b13649874973a6222dca4b6ca2512e64c3c4ff401594ae28742dc8a57199e25b400a83c1030a02946bc85bd09ce041c339867f260e3cca4b6ca570b7200541e08185014a4c8c230896d14aa299c53f496d92da25ec34583af248135e6991810712ce35e450f8461051228bc533c3af14cd363e0378e14999f295c2de84e7020e333a6bcc967031e28821b2c67306c909060a5824090ef4abc5a643b3876609ec43b4d3b89ce3e1a52bc5b91c4a00521b2c38d28da0d9452b48cb91964e3a670c1a11dd5333e33f89dd1d990af60378673277509a61dd83a10432022c14882bd04d132ce1a18295195b0754a754ca184421a62614c39b2bb642ec2544015802a0a246144c9d899e169c230894098eb0eb49664c2994e230a45de8c29002a133c99187dd014a491451847eb8fd64c92614c01514fe1f74580c0a51dc52a9e0c5897894af4cf403994c094731a4c7674a1d89a23fd250bc3b10e4642f2505c399053a49424eec673145924ce14f8fac83ff12fc49941bb83fe06ea182c32b0609275e2cd8a388e830d3c3a042e785ce3ee249fc18929350ece1d9893e823b0e2c08e49b3820e08b2482c2191209212e2c0884a84bf0e3412f4997878a38724a7c621129d14fe0c7853e93031c8c70c48d58312517223ac44708e91e6e052886a88a30ea41d589ba87af13247734331899225ca00ac4c7002904fe2c58ce0802b298c198813f07ae2eac00a8b71129a316200ac5a7002a11342e1880f1f66490c62c444d939e52c4a6443d7827e2eac09f8a6306620f5c2d383a90b722dc41c6897121021f2437888950aba53243f7868509e64a1c25643d7878a04fc5318331002a0f5c1d08679222a22549918145089a190471043d78b4e273c8168ae2827f28ec09f833114c6162c2d3938d10321d8c4b88a2c827f0cc45318981002a04fc3cd8a3a827f005490785770742022c0b893230cf20f1488a917b11aa22540a28037007204fc22683d70bd6034c33d84509303169c51d858b205a281a4b8c3a928bd24e69de8aae92671a3c70543319476298c19888d9031e25e43cdd3230cf21e6a470c19b03051e6e52a8a4b14fe0c9c1c58cac8663298c46c9323112a45ec1988685014a19e451d8a7114aa292c3cd87ad864e0e2c3d687f491b3298c45ec18d140d22861c6909c8cf316e44968679010a01e447c883d8336060233cc5b9125a0464484819b11f219e208cc39f023205c2198c83d020e0cc2421c7a1158d20f675f84c9020e16f415394928cf306141be8ef714310cc62de84e7054e131c33f85d71e6509be3848544820f0054083828f1302357a083c0152722041c41e8331002a0e644c0828910861a7c43d89b3114209ba083c83d066200541cc8289249a1a7ca1c810713021b644d988a11f42396c3608fe30cf1210e8dd9439225e546437c833f00a2546a41fcfd526ed20f6198884313020054144883d10f61a7c450826f107d228621586530de921ee2de84c709d2359a424c4c710cd20f64c08d5f066220f4421d323287120f600a82890d3e2604083833112ca20f41ef883f1c463e84a388fa50d82405c0928d3a907f26042de84e7098e359a41ec10712e120e6a3891f517fd209e26a886690371af476e46f58dea192a3cdc5a724b9101616484048f2b0d4c10741df851e1ee40ef88a08f1345640a5827f063d1e1610d80668efb123c12746e58032002ca0788968cf324e476d454982b6463422c44979afa57346dc43e587ca125c0f78d8f0a0e366a24bcd850a0e35e2248c6f50a91118e7e78dc2887f35f421f81f503de3c3221fcf5503e23c1a137d4d31c461b120e2d1c90a81041e08389811ae1041e00a81070cf202ec0e290690b720ed414783f304320a241cc833f06aa1c2412985410306206c5968095104e20f4137900311710716083801513020a3c2de84e709923a82083c679002a0edc0e283991302041c1f09155281e0edc2dc8399067e0d2c40d942b1e360194ab38cb304a6124412841078cf2455408381c50b7a139c8599566838b00541ef86790662125c083828913021a7c8aa9391264610fca1c84631c461b94a388bff0cae3e9436081c488c716f427384628dcb282c0248a1c8cf31f7400a45ff8ae215ec25045fb8bca17b432e45dda37a151a29ed44d0a81125e2de84e91302118e2648d6687af48341274331a19e005216ac6d3199d0a662c58a7083530ed41cc847f0f720a648019001223e06a214cc3b504324ec423f80130f35048622d845503461082083c121002a041c1a585fa82af1c1c22c41079f4226042de84c909ce3b4c00a812128fe0f5c14c810700fe206a083c01507e63274a1c80150bb2041c1cc81770ae2) (ReplayFast.packedGroup 6 0x1e6265bc4b901b132d625c92f89963285c42892ae98f70e549674c47872a19cc03988db20424a725ddcbbb1832072c59b4c3989e62efa45bc3bd116d30c60a1850e8e631c8c7d987a10f7e392c398484d81720a540ea8ed51b1a2394110884c97f343b495b84a09737137406c4b5f82b228fe21c871a9213130c63d48f3868a5062473c4dd080e4c7a1e4ccb1079232da46fc49d093e1054233801a8fe704140cc850f207d1e6e1c68a3e8e6f3aec3f984ba8ce3239c98c466f8162182e1be8150896f1184391859302ba13bc3b888510fe21cdc29684b6877f0d0447941bb8376315a0e6cfc32636168c3cd40718ce219bc03881cc837730dc1df8075037627cc07392ec83770efc396875100ea2d7c04581bb07562bcc5dc838f0d1a56f472a860b11bd06ee14d872d2a3d022e90783a10f6e022c2ba81710202022c47c8909026e06ea5afc3bf0e5a1d4433f80e71bf505ce0868172963b06847764a678e4613bc91a8eba93fb0eacaa54997865656f24a0c0a5188918d63468f44877f01d431a8c39077e2c744a088a517352506347943b191e509c6188bf90b56072c4fe41cd839a00121dfc63500ea25041df8c38928330e44528b5f17360854a138bf9075a323c8bd8941186118d603a89970c69288e182832b103d1d061a8829b0e8127f6131921511b5265e4cb8c6693e708641488c730bde0f0405c8131026e333c03d83e2932f22941df847b97722cd41d4917b222a509c052812d11be305c18287c9213a026c1c78bef26f62bca1dfc8a506b211ea11dc3bf047511ee14d917b222a509c8c880b5016204c423d47418e824dca31acc67114a18d246fcc1706562cd231ac63517711e961be815a8c6b18d403a93dd17020854647917b1282318a31ad42700e911ee64f801a87ff0d447e243e3852a035a1e4c35905450df60818113003501d653e807502d629c41be83c912f24e4c052932314aa118453343c9994a29fa1beca7119a20df43a78c4110b608b42d6872312f229dc5038a4b09de057403683e309250df642d874f188204942da83b729020bf49c9897914ee29fc5038a4b09a6163c83d93810f4a01b407c93cf291a124c702877b02be1fa46db837c82d705ac03a8a7d14e24e4c0529221079105ae0b5807514fa0ffc72d9221272619fc4ee8289147a1a7c25f868f1f0a034c7a043ff851229ca0b5c07514fa396c0b5807514fa1d3c910867f14e22774396869f11bd0f263458c4714750df64ee8cc282d701d453e8e5b00ea29f40b5885b0b6a4e4c17e922101621d3c657921b188229c49158125240619fc53f907b0e864e0431f93491c4e178c050841b0cba0f244ee8d2b00e60df451143c993e628044f8867313fa0ffc3278f7086fb01cc0b28a29084a399a1afc9f30312259a128c0a5248101d65388a6302d629f423d807506be0df412883c114750df68bd9115196a3b6a1afc25701d629fc69c897884a316d48728183196a3b9476e40eb8b6a44541e28961194a18d203ac47b14fa05ac910807514760f2434783a914fe03ac12880a51ca9094693490e521ce44241be8149028a01ec9de84bf252a2164503866d0ec60e3c128909d05363b5a075c5b50d1e29fc1af80a521ca439c884837b14f22954934878101d621547e6875f09c212ec53543c9877a4394052835f8d1e0ea472a8a7e81d704b429487810dc2389c4298859211e1ed43b1880901d60d7c1e490be81d74274525832524fe3b5a03aca7d24421c9c8bd9115078a1d244b080b501464dc43d286ef269203ac03a821d070e0e2451d8a5514960c9c84e87c90f421ec44cb4ee5875612fc34590e5014a491a622c4610d16311276dca07031225e223dca7d02d629c476d8a6313ba25e42698189140e11ec94a8a7e88f7258423d4ecb89a63b2a76ec97b0312282276dca7114c648845168a3b13ba0ea410a8edb25da29fa76dd221147632948bd8a79128302942d58461097e250251fca3f2539346e53189dd25d928fe9a288a0897716ac23084bb1a3523862dc88e0941f29543708a78941b283c1958a0c941f283c1968a3e9db316542904ed794360cac52a4a3186ee087c9f044f1a64628c21e5c3a9064e0abc27883ca90470c9c15788229dab0a549044ecba4ae156c9294ec9886a037275ec9fb14ba03e452043f58d3e42da0b5ca7d07ea05aa751cea300de01b44f94ea392c601cc4b34e5b8e9e4cc272ac46118890fd63a783f4988f118462343f587ea25e4538885b2726310450380a5149601b49b68f9b19d50fd69988a710cfe277476d416b9caa29f44b085b314c629c452a8e5b078a488451d90e50306520405280b1025a12fc3478d1d02d619fc4ee8ed91d46057c766416b874e29c49348a07071e0f443e487cb0f9e0c143bc882f143605ac356829b00d219b41fa8ea1049e13848254e5b94aa0e9c538897911aa281c23dc749014632942cc847a90f30e8443c4e5594fe395453e8e5b14c649a475e4e5b94c629c472d8ebda0a228b272dc979192234e451d4e5594fe298c9fd8a0688f716ec1e2872708f523d61cf8727078a16ec0229115290245ec9e78e27122e23d436491d901463ef49df460f802a314a0d5c60f0355046688a888d22f6050c254811911f1392e36e83629c770b9c710c21f00350f2e1c683a90795226e1cb924c8637223444d80b10636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d2c0838cf115a62b0491688550ebe21bc7e88ace90df33c4560922d10aa1d7c34980a90a9631fc568886f15993d2e9318a96937b043c9ca8571073e0d440488f4b285d19e62a5854f183919be3378679137929b61d88ede937b19bc09f8a6d13f629944b789bd12de3e849318a2094db0e5c53f8a071f2225e49d1822d1f7234e42a58a6c9f734e8c7d092630a96289a7d6c4a10af250aa7c8c01507db167c74383ed02ed2f3e230932d0a5714ac256466f827e19bc53183b7072e0d2c34f83e1053a29fc92188510ff22f3c5388c7b14592f3e9218855105e1e9c34983b1072e0edc1a583e1053a24cc50d8a2d24e2131c35781f30c9e3d6426e8a6a8447160c1114a4da45a2932337c9790316233453f42778ce649ea09fc277027e2e1213bcbcf027e19bc13b8a2f1f2245ec5f08fad1692022c55e4fad814a3e6e1d4821519393e465e7866f027e28bc4328abc95672ae42a78ab284ef2f3c337813f04ee1a7c5f98693145e0f1c2de8751157a022c33f87751f213e163ba927a84ef2f3c3378865027e0f1c2de8751157a1a7c0c682769ee303cc0a94edf8b521a3433992c28cdf292c09fc13f179e19bc7b88a3b0ee60ffc6448edf1556152c5544f719cb60052337c13f179e19bc72d8f71003e2aac2a583ff15513dc67b88c89878a16ec6444f719cb63b7e34f818d078e16f43a88edf11320ffc2a5818d0b1a244c5d94f63831a16344898bbc8cdf04fc51d444da6360cdc09c888d0cdd04fe5e7813f0b760f142268c89a2f6520447ac0b1068f0df41a3444d91ea3dc400a844d023200545388a0714f2133c0c6838f1ec523d67b88015023232245034119823223d2644c18d14e232245164f71803e28bc5034e9789ba02d447c850f1d2d3dae0a191728fb706341c787da9ed30634acc486d871e21b27b1c5a5127528be1c7818d145d04fe09f8bcf1ec606347b483c70b7a1d443b9839d1cb620847834f699ec6063433c8bce9ec70f1c2de87510d3e09da10dc21b207d3c3636b869789ee042c89d413f979e04fc34b818d0ee6396c1ff8f0795de366e2a58aea8d2f063433cca070cf2341a09fcbcf027e1a5c3b9cfd3258a021403c87728d2f366c5c183c70b7a1a5a72dce5b022631b26cdc13f0752253457a8cfd01e60d1a636c13b02a504fe5e78c6d073e538409f894d14fd31b66368a9f129a2bd2636d183145f1634636413f944a04fc5174c6d8b4e3c325e7cbcf031e366c63689c3031a063c1a88091132139ce19589fc98db2f3c0c78f0713851ba688a813122f6323c2dd87270b3e22b463680650b0a13f42f685f30dd239ca783cd9b179e3c1c7e98571073e4b14087835128563d2e1bd8cc523d93c1e0c7818d13212f8e26786e12b292f3e6cd8be31386366c5e78be397c626cc1a880910b4a3c1c4dc899129960e3c786c4c712753c1e67885a51c1e2ab45c783a71e0316341c7853e97c722cc5f189b9167e4c445564be3875222cc8c183d10fa220147078be29dfb2bd45c1931d13dd33c61ce8351077a0ad4678943f2822089a410c3510dae208492c871f0e320ae4a774091821e4b14048807f0c52054277ac18f12f13bae7d38a3c9b3725e47078a3a97f30eac93d4bcf9c1e2e124b5c3d5139922862f388a09223063c4b54869a1e600c406b47d798e602e498183e30262143c271865b0a921c6a37dc1d506861bcc37d87d70bfa196410747958e4e0f14051937122f6244488a451f86a61e541048659179d128e15783ad2a26128a159c13902a2040408688fa8563056c434871e83eb0edc2f781f524cd08be2cd851e83eb0ddc667413d827a30c4287416b8736414a038cbef1b3607d414f829702d64a9c14e951700e22e02055d0f717f101c61c8895315e62ee459a8c6702ba08540d083b10b5e490c43587c510a2215405580ad05660ac43fc87a7045e52f403892709b3707d414f829702d60a7477b8eeb22f62cd43a580a3109e275c725832e93af44842f0900883eb07d461b41338266544223dc40713ae42120facbef03ea0c9c60b88f314f907d61c581f505222ee484e87c91f663c04148829b08f629f20facd9b071622940fa4d9b97020e2c5dc83a9213a1f247d987a124d62b1ca1d8c6693af119424e94df13ad06ee6cd8d8482d705ac0dd829f166905ae0b581bb053a2e020fad5bd18cd05ae0fa82250cfe039c0dd82971e0e2fbc11280e70cfe068477e8ef507be0ca40b59419182d3c1e0f681c121ba545c6fa4ef59dfa0f7c77a4f01a486319a77cc37522dd03c61ba80f083eb07d414f81ba9bc71b1446041f59bc644540dd829d114a19fc073917b166a07d490391292ba507d66de81f5285217840e04de39bc63bac0dd4ef781a645ea776c3a3070d3bae88a83c50e4e0f7c1ec917b26e2028c488d1d91221378e14e81ba9b3737bc0f88d9a9b7b36f46f581f31b2d07d66c08dbd03ea37aa01fceeb007e378a775c44508923722772cde30886375276ec03908393b6e89a912b0db53b5e06c81e71ae53aee067917a9ccf389c8794e5ba63246b447c47738c5215cc2b8818303020dec05a88f90ee603c272acfbb18e936561a28d949c9743b48b04db781664ca2618c2bb020a49b241ec5b91079237e28788de81b70ef4446817f1862036a6c6d0f701ad340e681816c996b02943ee4799842a21ac0529257196a) (ReplayFast.packedGroup 6 0x386e16180490b7a42ac3a84dbb89d2131c75041b7869e06da60fc7691c7929365268a6496071a2c61748bf8a5255b20b3ca8f13424c445814147828e059a19ace212761075645f8f4882cf0cd40b3414783aa3b540a383350286087c908801a850b409c60f82849ac30a6453f891314c50cc62678330922f245c71e4ce78702339a691c5fd277d33a613f945927c532262338896987b02e41e0902711ca307e1409003200219041c24b0d81720f041488219073a17d404793db033d081610294de9603014c0ed49c1843e40fa4dec4f329e124b61e0892d261210a4a748896936f1b240b848df8bca178437f48458b1a281a3f1d55b05e51996332867c8f7713644e547758cb608420f2c1e51e0914ae1d88e55116111a64698158860355d438d41b9a0a22cf209fc589176101260248301027e2e1472d83ff2b3504fe09f804906022e142348b9d272208b4a5b89bd0a5633c43ba89b9037216940c584d90b86203c7d98bbd245a2e3a3bac9bd155914ae2958aac88d32e749c8822d1f7211a42a589b688d311a40c5852b1f7233c42c694b7272208b42d284d90b86203c7d9854b176648b45c4452b93724e4411684c90b4a4c3c59f4469a32a2ab2180c0491475045e8ea940a809304fc2de8117009214ac1808c8f22f602c42348bd10b43445409885bb078a52048bd8727037a1d2c841835720f21e2c80885a128e91dce77b829f231111a629585bb078a01241809481222a04c4287917b022e11a43a5835704ce486c83c933124aa275c77b8e971c963c7476b8b0e8a57045c5f984690602012408b852b003a0ec47c2452b88d20c04024801d022e01242348301248621543d384c7169216a49c883b710fe495c5f580a50cda152c2a79133030a2f9c5ec8131026e15c426e88de88d3045c09f8bd087a7214442a932d0ebe14aa065cb012631012608b89c307a60c0408b813f009211a44d980cb0732509c88a8131078a16eca40917b0e4e36e48aa838710363a4a34ec74b2569032e55885a50b1a062c26c80a9019511a62dd83c50e4e118e3db83a1040e3f0ca4094cd1e36206c0b88387277e44d48ff4049822e2fcc1e98107060204fc08b8463045a16941ab84690b7a132492b866d0d3a1dcc4e7804903162af23b9c3b7282a543c04a80830c52056234ed5570092152c0c58ab688d30c041e9813f022e041c2318e9f0b7a3e84818822d0366029434f84e706ae2fcc264868d115e3d6442a87a7105e098c35781f30a962c32231cbd326421364457846310ae2ac4402858d0316170a0d9ce6d036618a489944639f4234e45e443d3822e0f4c4e143f78b1a062c42243d387ee0c0409f81170ee61dd49c8822d0b760f142de874b04ce028c31f942b27aa1a744eb846907a6543c23143d38a960f4a3bacb41156216340c584d91d6d1dce1fb8301022e04fc69b8bd08d7f1afc16043f786020fdc9c88117045a16943b9877503162a4c9318abe8eeb132455e858d261e01245a547738a0619fc3ba85bd0992139c6f2450386ae39bc3dd82a488c72af40c58e1b00da01ac5a143f7822e04fc5e99263168108761cc85bb2702420c3a582670b760f1439393c5043a348a1e9cab7168a1f8c4e04301822e292a0f3c32f240e118a08bc3010a06322408b41db877245fc9df41178a060c04a5b81e7027e0c0428189d3073a076c1fb83d3191e08b42d284c915aa16340c585c3101e1e8408b86d7187a2fec75a8b1e87ef323c116854b1859079e1808503296e140c180813f0ee5076e15a833702720fdc6dd936f1742018c0f381db017d1dce2dd83c5285e1dcc4e9484589b221124adc95b1d212cbe05193712a56384a437c64f0d5d140e2818d19060112ce26480a909651f0695f856b23f51dce56a87e316c119be1d690ef04c6072c57d4503827e298a180c13f0cde21bc281830127220ffc632854b18c10c061d885a9076e1134499939107fe0c04399877310aa1e9c2a587c1181d24ae1a49133016202d430547c1876e3eac14e89330a962de43498c75165d1dce2d483b10e6621543d3889918262ccc0e5826104c60dac0528ce925790c061ff844d06021b842a58c0e86030edc34f844d1266336c9c888991826131c1a483b7076216a439a88550f4e3eac14e83ff12664e443b9867f1b320c040e5892b1ebd1dce1a487731eb20c047874773876e3eac49983492722137406a80d3164644cc0ad81cb026e0df41308213207d140e2818e5b186a0ffc2a58c2e8a0716f43a885028cf30ec454b8edf159d140e34f84c71cb60ffc3b98f4b0b1a1a4c0ae932106a219e428188af10a221543af8d608a071a4c3919321184a30ac921846110ae1f040ad85030a02044c7c995a51ee519e63498c1f1f16137433c4c1f98563e2c26e8551183d3d2e569854b15a135862a58c23097a2f3a437c13f0cde21bc7a58d6113de35849c8822d1f9e3a7c67883ff0b4a062c2c684d90b86203c3d0854b18222cc475ac0a90d1e3ad27e7cd61272208b42d284d9261e2e0a6b0cd61272208b41a88fc51f77152c4f34f4b8cde04fc61d886f13a635860c588cc90df21bc4de8af5137a3d2c9c88cf11d3e08b47dc8d610a9626326b0c8af10aa1e9c6b04fb986923f126b0c54b1ac22b0c0e58a8a9e9726f49c8822d069226447e2854b24c62a6a4dec3492b2121be4de8ad7130e)) (q (ReplayFast.packedGroup 6 0x7645648059253e4e4411682218b4a272c3dd930f16a9080602c929f1f72555c9c8822d0b4a131c2e188110ef23bf20ecc22d02931b841d784c72b29047e2c48a768167087c059846700fa019a05bc4dd01ba037c05b850e8217167c341878e80b3042c161804900b2052408f8291066216f42738d66823f00541e082190b7a047c05c89150bea0a0432193c307b60f041ce821927b61a241f986d70a11047e00a83db073a086436b83c103b202ec05e820105be092c08f938505e9047e859811f1c4e00d40c185791a29080605e80bb04024e144914201873a0864a52933f044107661ed81d9069e1b020ecc01507b61b5c0ec41498586012408583db00b21b5c1e0814904da0804786842884032c3436b83c10b7a45ec0c282010af250f436c426d858601240858b0d00b2041c1e086d707b6052410c8221069e102434b842884430e7410c83c103b202ec05e842911fe45cc014903283b308641e0817f0812339c39241498b36105408f88410a4a389ca3e410b8586012408580b9028e05240ec8220836f16342c589fe82930b0c024810b00b21b5c1e08221036e05243938ef71d76521413682e10a46565c86d905a829306dc0a487131ae1052608581b70586012402c814907821b5c19c827f0b7a051c3a887152496460405c84aa836f042c1618049114a0b0c02480590dae042c11081b7052a05240a383c10b7a09fc3a881a484ff166c20395d12bb215e42c08e12836f166c0db8415023e14942bc8e248443042c1618049114a0882101cc9b04061b9a12dc40709ba114a110c2c30092042c2de8147296506de05c82b51ed64a34175801a829326f40a4414786962852085c10b002a0cc411685a5028e4e8c02c410b80b24e8c02c86d7058601242de810b036e0aac1a782f707e106de0858059058601241cb834b05260adc13f842922f60b0c02480590b7a0d2c13f82f10dae042c1498397056e10a412d83c1295222a42bd93cf029a0264028950f29860e04725410b80b21b5c1618049078216f40db810b06720d3c34b880d115210a417893cf030a102404c85790af60884318867d2a1d042e02c86d7058601241e085bd04fe042c15a8f6b251a22a4214887d00361d4410f8385050240ec38c410b8b7a016413f859b0dae0b0c024828706ee042c1f8c3850ea21a5c43e410b881210a427b810b0fc50a1e161804900b216f413f82f1050e0e143a88f0d10f90e1636c865b1c310a1e36b83c1056e22a4214887d19ce0a1c3a89401036a1c5a178c6d7078216e44008697005a10a46448d5c84ff1b5c406425b872e0f0415a928d11060bbc3b48e3a836f0b0c1f8804882330d945144059823201641618049036e02e4148829703b300542d384c70532170c409882f0cfe358488a8ef714e227743568b011c923dda0cfc6d50edd051e14c85c310221f9c4b68ea313ba4c9208cc2c3009206dc02c8119078208641ce93db017217d40cf808707b6005448a82810c861a643959411286a255c4544119858601240db811900b2096c26385a70d0a0a642e18813105e29c44ee86ac82330b0c0248377070206dc05c8059002a16f443d834f028e09fc17881d90232423c5d041d9858601241a78838828f0d3c50a80b9028e1b54368838503b219541fd88e50ea2460438e487b858601240db88a5036e21ec1a585bd296521ee02c888706ee0e0416180490172005443d8119183e2e82443c2c300921b54368838507f621ec1a58d6087f70fec377937090f70b0c0248839942a35823b7c3fb0bfa028a390c1d90caa083a360c21908111a568229140836f016400a81b6892b15cc93c4147852a051a02cc0591ae110261e094cf02fd0ece05c83c111ca0a0431b8ca0829302e41e090870292051444b82eb8a1e2702143c8df28020e0415c8689050d09fe1c083770ed10786323871c836b55d4a004059858601242de8059056a0ce494685e9036a1d442dd917b12ee09fc11d41b586720ad41e08397223e0784441876905de423c01483b302fd0166161804900b21c9c2dd8d19114a44544038409036a0d3c44341b58586012402c85bb092a45ec45285bd0d2a07b40da87070cb61f1c6b787e509d2131c13f8eaf1d2a1c8476241b580b20b0c02485bb092a1a54452917b036a09e444a81b7917e08b20dac2c3009244540db88a522f6084410781b504fe3c649df8b0105d636ec9d746958586012439388a5222a16ec403840922f634641e08ce90556059caa087c728ee1a545ff883923563e943608e2688130f040838d8287f71b5436887011a45016616180490b7a0164634875080b30b0c02485bd00b2388450a875080b30b0c02485bd1c360804155834b00b10806147875080b31024383870d058601241e08e1b05560e5c2de8059045a0fec0bf876f04010fee71393cf2356245c0288bff07f501661618049055624b478c87dd014a09c443d840b02ce2ffc01b8059098e28045138d0f12e9102616180490782386c204817f017a09c42f48e3c9c97402c14544099c360aac1cb82c3009239547258e27279e21ec48b80bd00a6102248bc5e9122d1026736840908b139b6161804907820e5ca0083810572255c14586890e3539562de86d51c96389c0e190fb07f5392e1618049055624b43ee82711c7b51c40b34e1b8b7a386c710c34b0ea136ee2de94051b75) (ReplayFast.packedGroup 6 0x1b5e5fa8b5919622e52280c01f0d2e05743488c2516ba01cc91284610eee1dec3e187e90a02205234bc0490d222f3223bc54b02ba007c61a8b6317a64c8c98c93170d220e5405283a508ee2e7a169c229003e0b4c9c886c10dae4c6c052854b0d2d1b5e00f822905a61b049c8854b158a2bc456f8a9d15560ebc76f46c1876e19be7128c7301720a5c2be81370262035c17f8c8086e34e4457742d3803e17d4337837105a51a5e5788adf1dc62aaa169c66f05a519d654c80cb153919be11486910a962bc45698adf153a190e25e92f08beb0124348854b157108a611485f50316279c11485f50316190c647854b13d5190e2fa818b0452279c318c18d0316057400f854b13d64c8c9c88691138e0fec4d389bf196226c22facaeb045217d49c8860b8a9608b2056d323015917d611484aa8b7f260c0c78ab0895726440c78ad4845308a4255852584aa007c02483570e960fa40518ef70ee63b6c2638f8c895708a425585098a121494630943102ba4e4400f8c5b04aa01242a785bf1c1a303a2dfd39116ce0d5c0ad84dd28f205641f7813102511496284825500924e44a1885a702ba14941d8854b11321cd44288c13142e2dfa292c54b18c9142612a8bb104aa4e44abc44ab84520ff69c88f068693152c577425598e602e414b81370262143c06b4229869208a4647818d278108a612a8349031a08a45ce43e787fa0f9a178c15d05e20122249cc2b1c1a2fda178d24310a2285c5fd42298b4e08a498d9323014a0bc461d434995aa0954024849326364c8ca1383488927095400f83a300920474169872722f644541e2812d02622ab41d48ac9055e0c9c1e687c90f620c2436e93bf07b744d466c42f187621a4c39a88550f4e0bc2114c5a700920e4c0ae822907b64c6498b813b014a0e9423b86930e6a21543d3869310d608545a68d130cdd11de2d38bfd16c6131c157868f042a1f021edc3db04520574457885110aa1de43d383fd092601a423b80a505e321fc178447797360a2a1fecb5b142e2fda1edcc2f0a9630d2114c39302ba2e7c5c38b3b172e1c8c7d882af098e1a2c957885110aa1de43ab882f092608a43564371a6364c8c1a4c139014a3d2c1b8834910aa21643d387631f8e0eac1c583cd065a2a0c43f8a8086e32bb42a58af085a701240568a9b15a22bb45618aa924860e34ad683270fa502b62d380ad152e2b5c55282150d16152c435836f15a502b62d380492b5a0b4c0f683710692215442c87a7105e1d8c1c583cd064e2a8c54a868d158e131c92b821504c21abc05685511c110dc6024838b2b5a2a845658aaf064e0f343e487a1158e02942a5931915e10b4e1c595ad05460b4c1a488590ec60f34196832715090d26921893885a71a7c5508a9115962abc347821519de33b41b84255803e1a444528c73017217bc059812d026e04c4314850f01120f8c12a818d05162f2c58c8c2f18562fdc1578329217d0a2e2a895a084ab007c12a8ab316462b441698aec8207203c0818fb3149d09562a8854b15b1040e40788191f661d8c9de8a9115962afc1d3809a803f040c2df834904aa040c75f801f04aa25e200fc255003e0b0c024834902062294263828b0dda22f44fd8a5b14ca2884039868b05af19cc67c8cc285170b0c12a80491c4a15c42bc801f098e229400a83490516297c52d8a21149a118433988510a961f9c52e847707fa461a145c103058609540248c73003e00549e78e271c4a15c445283490b7a22f41cf93a30f1e05dc029875105160f6c06a82d687b7014c0288121076640047f6428b9a6a138c33a8a6a811302245cd401f82060b0c12a8049069238942b885790472007c45e956f230e0a2c2038a588517153c52f426d90ee2d8a12ac5bd04da0b0c024835118e604c409b8e250afa17bc05c88a507824c5c1a4875102b6044c1be821f04aa1c648c0860926524d84145426d84da3f4c2b88351058601241e08211030909b6161804907b61b5c672945b04d911e6089815a87b7040c161804907824c5c1ed43fb87f6264c0c689d487f7062c0c78ad686930b0c024814706920e5c1fd8f911a0d114e4078fb3245a29521fdc3491336040a1f9c3af0d1622c21f8ca9b031626a21a4c3492b220e5c08182c3076e012498b9007028e33941edc22d1b36062c7dd4385953e062c4d541038586040c0244339875e311218ac9cd143a2b2a17bc38d0a7e279a17ad38f16d90bc65ad854b16b90bae2d482e987563c0215bd3111581076680e81e90c7a116a090c04b29b9040e02c85bd0782040c98b88a50bde31cc09b835102420a54390902902b60df46db91810fad048602c810307fe0d446398137026238942be857b0bde22941e080b903b216f40ad811306fa0cd410f80b300ce095406a8751034a1c6421c8120820701641a88103042245ea143c2ab2761067e368819e842302ec05e87a48207016408182b502720cdca48931b0176182a081c059078207641a885bd0422056c0ac8103022618a4214821f030a15f412a875127361b6212ac2e904a9084602c83c103b20d440ad81590206044c09b842905560cd20f0c185043e3cd2020c211041a01040f0427f981e48b4630426d8782512c93a84788497196c0ac8a3f2809080618a89d083b30f0402c83491f5633d402c94b700b20d24ac88059253e4e447dc95570402))) (q (q (ReplayFast.packedGroup 6 0x5a45a780f302720cf40aa4349a6222d6a1a0c241015a279a12ac0ad04aa08b2174c8cd167909562d280cb04820954174828ba6222dea12ac241015a08a44d4905113d1032e12080ad04522a6c576898d01964e4456883ab28be1f243e88fb30fde201444786dd0dae04ec4c683c12112029426483d50aba3d4448e40cb84822bb4056898d15362b9c12a8ad10dae02b44c682290196555c1ea40cb876e203c7d9922d158604e498d92b1019509561208ae715da02b44c68a9b003e2adc11483ab0516517c56187c9068a3ecc44786d702721b7418f8ae704aa409c545832d11d9090605682290b120d041208cf70c16007c9c889bf26222d02120c341015a08a4120804929ee1de440880f90b120f542288cfc84830d042c480ad04520f9c1fe8589003e0d241e987790f9620441ea854b045a2e9412089a287cf16241f383fd8b520ff4a7b84778ef223721fec3ab0b523c0400f905113490fc61d588c710310f9e2c4801f06921de43e5881107a623144b543d3803e27149888b4a869353dc4e2937f16950d060e680ad05ff2bd43908a9e85b31c9456b425f87520eac557425586824bda0e6c691020702b430540cb867a1a8418f40ad815a323c08181cd0196316c1e3917b0162323c45285250e29032e05688a5039a040c64780cb175e28bc61540cb839a040c0568229185a1694452804907261634a138a2f01962e220e6caeb020702b41148103114a01240dcd4f70ef220442c48f98820702b4647834881970e9c34d40ad84aa50c412a8103019602b411482d903722e5c5ad82150d2607320dcc049072605740dc931b014a3f0c2d1813904be1a4c07f832d1f8e2bfa12fc72312e21f243e587a1068a097a178cfc30af615c409c888d11f6143c886849a85b3095408180cb015a2ecc61783a919fa03cc1a2815a84ab040c0ae80cb009202b411482552722318416c8c0d16ea32c45d742d9815a032c0818c6105b2313c25e83d285b308a405680cb02060954284810285a70eb4421425582ba012412a82d3185e0f9c5cb42d3a62e0e9409d82d2802f04ec2c68f71002d0b4e7b88cfc84ab01240ae8255185e2e5c2498b5a84ab057412a8c5d181a2dd44118bae84ab09541458b4f129a2e22145d22d1f46231212aca2f1765040e05680cb15522bb454d8229129a0ff456840cb815a08a400f83c10d22389463980b90bde169c2be812d026e04c4065858d0206095414b828b01ba035c25c80690b86406c59441038b1a169c00f810305160b4c6068c4d16ea30ac16c8d0085a716341698c2f0dce308a169c58d003e0b4c1d582f10b8612e406c806905fe25448a542f1901e20447d98779245a55f45a7807318090b4e5bd8c1118a20e9c680428b97822fa45f28bdd075e2f8a081c58d0b4e143c06c84b90b86203c40c8fb30ec60a2c1c7958f02062fa2145cc2f07e62fda081c8c5113e3042065cab715da2b0c57382af0dc242fc93b8327065207245688a8b052e147a056c2290b12040c02480ad29ee0e4c3bc87cb0a960b4c14580cb27221404337856e8517152c02483f105150b4e1148103015a142402494f70ef21f2c1c982d326460fc45ce8b6105e230ea1f8d317074a04eca9f83ce85a70124a7b87790a961f2c1c98c33051739041e7828b064a5062145c8c5171625c45a840ad87fa040c114854b015a2b4c5558af1129a2a72081c589045202e42d3810305160a5c23b80dd29ee12e4985428b820631cc09881370d22169c2f780b90b1208a400f828b01960b4c2a583f119e653da1f8c01f08da2d1a169c5890a9631545ef8c0701f22f6a145c5a70b12007c2878b9b01b212e42e1828b10223da43bc83ab074e53dc5e34103803e1b046398131026e1a442d385ef01721624114801f020617d42a58ad3158a232c56f41038b4e007c28780d907c612e408185c284530b4c31883f10452027c2de86ed0316277c7fd807309ce19fc2eb8e2e8ddb2bac318c631191e1bb2318c2d30c622bac0c589e68daf498c554463185a618c416986d70e2e152c1b883fb130e1c9654b926315491c864c8926315591c5e34886ed85a6182a36bc2d3078e0fec169818f12fe08a4321898a85a708a416988a522f6323c05886ed0dae063462d87158e2a16f42d285a122f602945ad8c47172d1c562de85a118451b5e37682d3114a509c1148add15362aa436b8ac28ddb0b4c8bd80b1014a229464782290b7a1bb40c6854b0e2a16845ae8b990b4e311a38ac5a118491bb616988a5191e509c114854b15562b1456f8a9d0daf0eb410a917b014a3272169c229003e0b4c36b818d0dda1c5438b9391189a2dd43608a6d175d1c5e6118c2b26321a440528ee3172d1c56617939118b91bb636b818d05a608a4ab5801f18c2313c37385c10d820f4e2d284611762490c34983d28dcf057400f8bcb16b601cc3738b971dc63834052931b17ed1b9e1c98c730bde04b45fb82af245a42fc42883250ef2340a36bc2d315d51a5e19389fc85a708a4ab5801f05a6063406593910a9614042b786c10cdf2ed45368b7e8adf4e446294501a722319223bc3b7003e19bc02441d1803e2fca065c54b08ee1c8c2d4850101964c6c99180a5184a3b8c5cc40cb803e1a5c0ae86d703a22d740658b3a83a33ec42d4815d244a1ddc3bf8fb30e6622c436e85a90e4607442b784ed2205) (ReplayFast.packedGroup 6 0x42fc1fd8eae839b0c9c2a78acc8207045420a85228197007c55e40ab9952059464b4017802e45ec05888a5015a01f448d801f0b7a02ac88a8131078a16eca40942722f61c9c2d0878b07460f6ca4240ab802e44548bd80b10c520f142dd9481015a0664098850f082a00f40cc878b0a460d648b8407da63202d4058819918d9005e03e80ad0b7a005c47980ab020607340658c0b03a229b413241d1847207d2065c017039a01f40e880ca839b23cc5aa40cb815a005c065410391e6246c60a939104722ff40e68b90815723cc00b8b5500fa005c05581030a5223cc2de81d103ea302c5368b8e83eb23cc0fa8bfa83a3063447983651815040e05680cb91e6246c56440ab802e23cc60d401780fa032c05581d104ee07fc2d48103031a0c9c0b980170fa2201417a41ff815a246c54e82390cea07fa0e8c07d019602ac2d48103055e0e440e8815d048209543e28265976a4e445ce425585f201f42de823903ea30941f980730ce61faa120c58d02ba0ebc2d4818d064e005c411914b27120fc40348ba90b8602e465b41d1819602b448d826500fa032c0558103015a0c9c0e888a103fd074648d81d083ff246c55641d18472190c56f4103803e012411c8bea81572e0c05681d104aa02ac00f80cb03fe090411c810284ab02b406581d1003e07fc03e818d074e0c9c9c48c55047209545d641ff809208e45f640cb80fa02b448d80cb03fe48b442888550ebe09fc54f8b710d2612f4142c5a5179d09fe056891b01960eb412b8049055e07fc91688510e46544c0ae83910d2e01f433c869f051507fe5c180ad1236032c0e880ab80fa31640ff80ab105909560ae8257078e063419383c90795074648d8af4819707440658b3f03a2032c55681d1245a032c42887e700fa0a145d540cb84aa0abc91688530f6a21443bc86e1075e0be405685a50a5201f42de83c11c4a31cc05c80cb0af604b409b8809061249dc1928329039207d40ad878b01e6087c033828100d20a5458b8a870b160e4c0b64255a45a21643b18857100a21443f383af05f21694294807d003e16f402480cb03ea09545498b41168606349c7425584aa09fc5e4828580e64a8213fc18d28bd095655a86431561074629481d1048209544798b9084ab17bc60d4241977a0be403e85bd019607d41208b6316e62a840c68dc302e509060658af505f216f40fa80ab18761f2c0b941f598e604dc05c83c1052e0d5c93381f5050a037406b83770fae46049714173831a2312055c58d0fce31640398673198501f600f80ad015601f209ec329060d02ae2cd8fc32636223409c83bf0af602c409e8c310156006c0cc862682072e7c9c88bb680fb02b412a81030092219403e81730482490c428826502ba09dc50b8c1327222fea13bcb7f27222d82132c37115a909061328c6482e7007c87e95ad04ee490c42c8763213a0f44193818d159101f605681030d3e0954024886504fe01f40b992430d26131c42a854f105e300c357840709ba193422e41738dc248b442881730516057450b8693098e153c1208b6885172a7c3498e0d0a5633b414f8a8e82e72d840b98ad480fb219405681030092095413f8c3b06ae153c62584dd08f6200c0ac807d0c5109fe00f90fd04ee1a5c5178ac884ef28bc57a425582062e3c4328103155a2ef434f8f63098e1a2c5ce9391176a1b842a78ba30483101c26e845d07d61c1c7c4422995562edc4368b98839b28bc565417382ba383209fc38b0d2d040e7128c73016615e409b8131045d02b6056813f191e07340a88173284e08b42d294c9037a2de46168103181d0736056813f078a16eca409115026245ec47c810d095217640b98151039a45ec0528b79189e3e6c61641cd815a032c5d88173815a04fc647815102e606f42a58bb522f602946198c531f362dfa0b9c13f191e2294305415190ca03c4374413f827e05440e6822918c22ec469c926316d504fe12a8229015a05440e681730a060904264818f05d2233409f88ee84ab07346304241972e498c5ad4151845205cc0e680ad0d2208b45bc80f1189e01bc23084c92992054413f88510fce11f2114c17313ce07360b98241045207342a5822d015a4c6498b837327be15cc052932327223ec42d4858922061b743998857100a09544788eb884ab26e477189e2839b05cc348860a82a304e41a281cd021a0542103c69f054e1d4486a40f1aa7a03c40988e110c5103c61e088a903060404103857901e10906120825504cb4e4461d425582e6182a129c80f13de26bc62c4241845205cc00f872f0a9608b498c9317014a0e944f7818f07a21f3c3b683d701922e0c0378c58845305cc056859f0c164e4498c813b262e1a44a07837302ee2224979804f06b24a641508db2839b3f0c09c8e9882e707345bc80ad039a05cc4328c6107623b7c627417382e6032c4328bb3167a2e9c5c483af04ed073605680cb119221942a58c650cde314a0b9c3450565032e7128c73017215c42bd8137026212a42378173003502b606580ad16f105a63a58264815b02b406589e726222baa081c3a705ed032e08180cb22f6007c0e6813b27220f1437888950bbe0e8c88191d91db6094c4609280819705a49c880cb04820d0414582eb069105a612a80cb048208a41a083490516163400f931107aa2dd45a2880f10220e4c7d98779245a)) (q (ReplayFast.packedGroup 6 0xc00b822d0b7204ec885893d02ce011c0be80cb0992273c36e86f90349032e0be80ad0006005c116893d0316063c34880ca834b135caca83af056e2d320bec167002e3e740b380ad0006005c11685b90276442c36e84f30a86108c02385a92632029498b8691074a1ccc42a875f096a1a4c25789b480bf4e441164047802e059c001822d015a0f5c49e805f0b4e011c550405f802e000c11680ad127a017c9888af482cf02b40018017045a166c2dc813b09e6150c885906b0e56119429c405f802e27ba023c58d003e26b45b98b4b0316010649085c28007005c05685bd000601049b3867f0ea2011c27384d91da6063c5b084d91f0e19cc26c8ed3031e309a023c041015a4d9c2de87510006011c00b80ad0bae19fc9b385bd00be133c69d405f97f22742023c017015a175c9b385bd0ea219fc7738d3a8083000c00b84c70b7a139c04f85a50082011c0c5930f1c2a01b45b84047802e000c26385bd09ce19fc04f85d71c5e3b34020838500e6278a020c003139e005c26385a5132201042e18811008e2a7a020c0030082005c4e7899106ae052457a922d10a20e14023c7e7057a2b8a020c003002e131c2de84e7013e16940d2804103164c3c70a806d12e6059c5ac4041834a16340568003002e131c2de84e70b4a0734020817d0b8604e41a28811100639c43bc80470a62080426b805e839b131c2de84e7013e06341fd89d1134e01cc33981d0834b000c00b84c70b7a139c04f81a5039a07840c7905e83c32b3c54b867300de07463458e2f0d0238c20e6c09f07f62a846c78ae4834b264c4bf898725e2262a001c0ad115a000a0b3c4d91a09017e4ea8a2f1375000e0b3805f0b4a0694001833d02721634056880302aa011c079804908ee56ca0d2c0032636059c7e1857b067a04e402f818b015a005c2de8803008e43a4a87866d098e27bc2d292571371000e02f8003002e08820b3c05f0006169400b8167034a05f62c6817d039a163450e89131699073648989c682fb0c545ab41678006005c02f818d0316271c09c83fb015a16f41a28803008e081a02fc16700be000c0be81a58272005c05685bd068a200c02394b482fb2b2c54a90511581017e02f816786ae000c0a4d4191591017e00180ad002e0fec02f818f15820b64082c139068a200c023405f8b7a261c4c284c71f864c6c1a292950af6200c33688c280831694020805f0992163417c930f0b86203c40c8fb30ec605cc136405f808216342d2890b101e20647d98763245a05cc4ea40418b1a05241e9400ba8ae0b74815400385f2005c056801f00060d5c4018041039a4bfc005840700be0a9466d95d70e1a0fe40b3405f8cb6083481284588017073400b8003076e0104a0a80490b7a02b41ab88030016163417c859b003e13a426381a500be44cc0aa90e90a35017e1ab880325fe13a46be802d0da60e4c1db8529026218a490186b9020a01a402f816d24aa0b1c3808f5b0a5a3d4a082c59b020a126c0be906080bf0e4c034805f02da0e1c16383dd1eb90736001835702b20104024801700060edca0a85bd015a0d5c401800b0b3614a400f812d026e18a40e8926724aa0de40e684070a3a15e498f942b0972543c0d28abb03c2055e21c815683c30abc77e86e1217e3bbc1648f46839b0e4c2c6859b003e16f427484c7151a35f40d281cd02fa01747e584051cd63b440b28e3283a302b400b800306ae200c31483b700825054024800b0b360a940e8840704963eb428e41d187260edc2c682f90b36007c2de802d09d2131c5468f8d07ba06940e6817d1d5907360c2857922765744079841302da01a408241a58b1a16943bc95a303161ddc7d9922d13dd01062de80ad00060d5c40183b705f214a400f8047026e04c43148429043e27040c280690af215f40d286cf25fe07840e681d124aa0cd4386804083a302b400b83571006011c09b82f9003e0a4c1ee871d03ea194c0f481e702cd073630486fe834b0d5c1db80ad0016163417c85a5002e007c89d95d101e6101c26381a524ce0e240b687791022170c0c5854f13b5069614981a507ba0732001c00b002e16f43a88003054e0742001c0ad0782000c0bf80bd017606640a94003803e02b400183a30b7a1d4417c801703c2200c1ac82ab1b65000e00580170b7a000c153875103a31a7c7558f45031a0fec0c586931361000e056810305f2005c2de83c103a204dc09886290852087c3a8828727360d6436c8003131107d629485bd09d2131c9018f7d0a5a3e3a0e6c3871d064f1a005c01700160bfa082d50f0cca40fa065c2d9130d002e0058a9e808f22a40828154801716f4056801700160d5c40183c101960be42cd8529003e05640ad8137026218a4214821f1382119c0c28579039a1b3c36992ff03c2011c0fa849909d207fc2048a8f07ba335a0ffc65b008107d6a6f8205201217ac149941a839b007cae890ed091e131c918400b815a0be400f85bd039a1d441d1800b03a207861e081310c5210a435c81e08017007c05683a30da61b3c1e0859b002e16f4004800b000e045420a822f0d7252842bc857f223e0e1c0c2867d04f61264a2684e9006633147d29377151d07360568103039a0746454810502a5073605681030782005c06582af05f204b409b81310c5210a410f89c1050e06141ac84c70af25744203848f039a) (q (ReplayFast.packedGroup 6 0x81e08885bd0ea21a7c53f8635147507fe52a8a7f14c6337453c40ab945a2954503815d0156128a0e7ca2d14aa298c1c686968373005453c41738d260a12088c017003a018a047cc2d03722f42043c57f0aea0b54acb4063802e018c047808705220a6c0ff82c3022205cc0e7917b222a323c1e28ef7016202d4314800b07de081a0b9c345077a4c6c6ca80d305760bc2088c063002e07fc161808f053245ec88a83c5284e02c4314800b02e6044214cc111031a021c00b81ff05220a6c2c688f32b5a0a647cc4063810e0acc03182bd22f6445464780b1016a2c041638628857b16f400b80870ea20acc148869f173a30ec3498dfc80c7005c26382910b7a138c03182bd191e4f0215ec5bd0579018e2de801709c600b40ff82c3098e0a4408888f3059245ec88a85bb078a3aec05880b5026218a40cc878b290a44d480882c1046e35f401e906100c6359c0b28d42859316f427184c7057b1a7c5ce87510d1e3e2a159c0870222063400b81ff057a0acc164917b222a323c77b80b1016a18a4580931f08b6477c01c815b0e221c4c77042c991e6005c08882910b1a56b43ed42b38566169c16442b391e6005c0ff829107520aca164c07d0222163400b8f6919fa12e40798153026e04c498f807b081e23e406c42bd8b7a138c2638111031a359a043c01713e6021c00b81ff22f6445464783c5284e0b0c05880b5026218a403d80df057a0b240058835040f0b64088820703710b6660e854f18550b2688a8629160216f427182c7a7820afe0cc878b081e465c82c4173831a16340b98f98857b044400b81ff145e0ace088818d0b1a3e64088839305660e9c5c74285850a1e02043c087173a16f415bc75107e90a1642888550ebe0a12043c8f30222005c0ff83932b5a021c159c111031a204440c87790ec63e5c1e780f312a10a967d88b9f075a2ff2043c5a7022206342c680170b8612e406e80df016201a404386292a7e452a0b9c18d102220643bc876329ee05cc6074299871e063440c876302e60f3c1968b14847b45ec88a87e5016a02c4098862900f6080c01d824e845331846278ee3176108161c592888223005c00e801701162b540888017047a08a44e78aad040a131c8bd868f014a3472114c11104520e2c11e85a7098e24ec556423d93e6005a114c1ff002d04f6157813c8223005c0458ad5002e022c11485a722f60294a1389f303fe04445568ac90f5a236a088c01701160442114c017011604444f981ff047a01f4479822915ea097e09f8ac8847b005c4f9808b04be169c0ff838b047a23cc114813b263205640528325053242746bc87c885333114557422984522b146638af0847b005c04581ff11e6152c576813f1585002e08a8415020600f40be800b04790a5619b8cf48517169c25942878b562422022c08b008908be1de822e82174e8c085427f852a1bea13ec39b1f2108de014823684f70cc403a4277898e01d2136c39b07d9099614c807484ab03bc35f421b8106086a125c2c3009106a614781a8848307b441f42338916249a117c33719bd088e34588e2835700ac0d542218d1e2aba088c111031a309c103c18d039e323c8bd9115016202d458086292782239c08184150f1630843878076839f005c4f985bd18761d4434f83eb09ba30842a8854f185a01f4619411195c6005c0ff811d15aa27cc55685a7098e1a3c1028c8f284e45ec88a8aef1592029409681110f921e843f787b104c612d448488090a96073c3aa4205955a1a3c26385bd0ea22bd434f83eb248618d426e885505362b6c417886f151d08061c5811083ff27cc02441f58e963e1a0f0c0dd0fe6138a0eec4d126150676234815a82d31a343cc4141831e08ca088c3a72b7501062688040819748943ce8c7a815b43ac09440639c0a0b3471940178006018c00b80cb0b7a139c263874b1bd1018e00183c50b76005c05681111a3e044400183c50b761c9c00b80ad003e05a48bd813b028213cc2a186e52a46013c35e80bf00c63bb20b4c4c7002e08b400f83a30196005c0888003078a1c9c2de84e70cfe0a9c79c917b281e05a439c83db1e6e04e42988e7882d31f1c7984111800602b40b4811110564bec01a81dc82d302b400189290196005c26385bd09ce05a4056801f0746000c116819d017a02ec0cc83c50e4e056c98f9485081e103413e801b057e17f20eec52303a307442fb93be833b02f405680bb0332032c001801702b65214a55867f013e559c2eb854f13123b320b4d17b0005032e00180cb015a005c2de87270b760f14a4091150262011c27a857f06ae1d2c13381691c720674a15950e819702b400b80030b760f140ee89290195077697d80f1285507462fb87528197131c065417da89a40aa065c17d0006032c00f83a3002e44541e2872705c650920bec00301960ee40be41a58b36148429184f7082a24d20bec01f0746005c00183c50b761c9c05685bd222a166c09b813105c6011c88f83870afe087c0cc8629082a148c38194df29aa1262065c017000608b4056801f0b7a05f49df83a3078a1c9c4eb82a7226a06940e68ba10196503c8aa82c121d24a041a2831f2a1e07742328de2839b04e4a7a41a5870e088c8c5950e82fb000c9df80ad0bee059e081882a819740542748f271e6e14d473c40478b361614233822e8007005c001805f015a) (ReplayFast.packedGroup 6 0x203c40888130fde1de43b6882f2b6633ac0798c2702122e7408fc1d1034a040c09b813108523d9a084c59b099216ec0de872701521a3c10e8287080e308206dc11100022114503907d01b5025e2d289b2800307ec0008111010e02342cf8c8d1f4216ec712816b22f625740528039098e28ec5168a790b4e0ea410a868f112a4afc4eb94e2800307ec16e8ef505c6025c16e85bb03f61c9c516814114e2047c00082e305ba025c0fd811f145a0504538859f09b20f142dd87270a5207e451d81d10212153c5358407040904260e885bd0de6051c85886850bfa104c084866d0c261ab44198763274a1c6a0fcc2e31c1e07ea08fc2dd03f6047c0fc822d0de222547078a3b121a0c94193878914a907e616e88be800308b43788d5d112a13042328467215a1904000409785c60ba44d985a505ba07ec16181f91c1e28ec0e8809683f313641c58265127614fc2e18a3b074e206452a8763048a07e2174c10705ba55b2171c2dd12f10956818801683f70b0c12a8111010e02342cf81fb0b6e1bc41718e25222a45ec44a8fa1191a05144eb90571d2e12843f290ac85c71bc42db872709e635742a0846508ce130400081970c82555464c41fb84aa021c08881bd0b7a173c0fd4207837a298a084c1d1040e024c171810910f90b8e67f939d0afe13a4ab14255837a0b7453140978b761c9c9e58879270a0424214879f04aa025c24395d085bb0f142dd82c30e4e005c11f846285b33e8400b4015802a041c00b42d594c625e4516876114750b4e00b801f14950b2600f8abd26222d220dec1bd0e9623f2145c017262228b210ec68f19f60a2c356806908be19b4a268584837b06f435981bd00920b0c10e42c7a84e0b02162cac919d6302a160d115026216eca40917b0e4e36e48aa8387103639f40e641bd837a0b048bd80a5038f012400b8a2d1476266c1c8821502d629e499185a7098e1a3c0e38a54858306f400b8845009228b451d8a07058225e40b5911522f629e40a580a51f322954169880e8583057410a839107ee287498e80a50aca16943bb8ba114f248a40a58a54857b005c51d42bba54e021a159d43310550a661498cac850b22240bb427f8b4a16a453d42778a6235320bcd0f7037e05e2133cc1b1d1e2ce211dc345044e1c72103d5d92a1d0816aec8e1283ff02a456341c7855e0eb495f856b038d073e0548215038f15b42b341c18866480c027817e836f18a40c041738ad212b20b5c1110156012452580b3810e2c3400f40ab8a52021c08880ab0166173cab640b3815602cc0888845140e0f142dd87270a52021c7cc881110321de43b194f714ee166c06d8a630e962294a5d8b2e81b704444628a2f14aa28ec13f81f881670b0c08888d9114a1d2ca5d93c52662486c3ca8a550bc628b450d81c11de20f6466b40ab8a52021c08880ab254e298c53f813f14aa0c6cab640ab822229fc06d80ab0586021c0888a07108a131c3458f9910ce38ac4088a3b14aa1de405980b91c4a0a5c63994f70af221a43288a77082a40aa06dc0ab0222298c53f8845122502ae0888a7f01560b0c2948087022217042a78a072ada29ac0ae84dd02d6389463980db0af2399ca72416b810e101c26e81110d161c8c2948a3b0d3e0ec492183eb10a205ac5078f890e0e11720b5c7f909ba282c19f8a2d08f63d64a8980690589036e05c829701b5048626e935a8233179c10240a187162982043c119010e0a5c050816a810f046409081bd022209dc2d3808704ca28ec2e1880f1f66490c53f41218232021c0b982850e963aaa08cc119024238942b8920f114a071a090c11114c604440248087071609942d38277127628ea08cc111010e01640e78a4b0222298c0888015024206dc50181190c1d06de090811114e2044450385a508da28b2090c0b9078204440db821905220a040e481211742169c13b812d0b861f3440c876314aa24140fccba51435048608884730d0a04820e7c0870092073c0fac11114c5073e08881b70b4e09dc8098a3a824306dc09084bd14e10486ac38a7e810f021c09081cf037a04445388111053a09dc2d3829704ce28ea0e7c087024205ce14e811102e63bdc538867f04ee27740fa4173853a0a5c0888015039e28d4537817314e5073e08882770b4e099c10341218242229404381210522071e0888a711a3629fa090c16b024202ac043917b1d7602c405a8874824305ac02480ab022252c418d81210371021e043816b82220054ab641478b7608ea090c1cf14fd021e043816b014304444528c73014252c49d195db18520214090805120020ecc0e3820b291e286a050c1110142051c52540a198e602e4088801503f207fc71393cf0142035a0ffc111114a0b0c0fc867f017221346c68a2d14e227746708a1a83f3229450581f882d7021c08888a518e604b405593a30636292c00a81fe8157044446c4087822201241258087076e09dc2d380ab2962241c42f85bb0d3e0d540b58a3b04ce29cc3498a25163a284a133ca2d1cca29fa055c087050a081c88a812d22f602c42dd811104960054a5d874b04ce389c733933107d21b74050832501550a160888015040e29fc53c811102e709dc503817314e1081e0888a3a810f044400a82070e4e45ec88a85bb078a02c405a8b0111b252c42ce831b10ea065c7138e13128a47743e3845b010d))))) (q (q (q (ReplayFast.packedGroup 6 0xa2a0eec9790b1a16a40018a1d05d613645168a630b860a3c1cc880f1f6648b49288a54833f023c0dc417d811e04160008a7e811f005c04781fb02fa005c083819f05d6163406d85a500064f0426c85c3101e3ecc916810517f5067e00b80031d161634489814682fb07740fd858d01b6153c2a585a50006005c0008c61189627bc20384d90b86204440c87790ec62ca4ad9806901e64e740be86d30d9e19dc7d28e8b000216f43a8823b033d07760fd83930b1a036c2d28015000231644f781dd1c8507ee031801700063a2c00a811d1f4e2b520e8c3af0dc23eda055c111015608e452841b9802a281a0cfc0011876231460d4179802e023e1cc8e890005018e00a808e808300045f9401580c6010410282d300c6074400a819f09b206e41028a63018228b452a8391055e05e40e8801500c629541d785a914c60e6c00183b50e46016422986e1245a152c2a785c310a229dc53585610eae217c28a8d6f042615f486841b983f606e2102c015033e03044d981d100c613647d081fb8b52099422985c2802b018c00a8041808254a40e8404180b2292a00ac06314c60054001804103f30e6c6984041833e018c53180c1008205e6084822c8083018c45f401583a2018c02c819f04ca01040318a63067e0e6c0fd81f90b3a018c13281d10b52067c060827b0b86204440787ef1f6600541168003077601642de885f09ce1bf451893df02fe15f41b38eaf02f20c44a398a1283f7000c0318a63051e11fa0fcc06304ca07440cf805903f2298c020c041149507e603181d10b52067c19f81f905a60cfc13280c104f6170c40887f9000629c453b8a2d13ba01bc2a8823114d60a6450d41f980060a3c73741d18002018c53f41a59d16005a0cfc1d1034a0eac2d4819f0222016400181f90aba292c1c584c71a5a414434580a5145a03fc1348f4e83f3069448981d0834b06940cf82bb0222000c11c8a5e83a3067c08880030002069411c8a7a834b05ac0cfc97900c7000c11f80168007000c03180db146e067c08489f50b1a000451e868b098e38ac278419f8092000c03180db14660e2c0008eea81b7005c08889b280c7000c51d819f00c605ac2d280030092036c0d284c906ae07442c685c3101e20447d98779245a56cc079815502722e3a0e8c0031559069600189b8833f05ac00180010b7a1a7c0cf868b098e3b3c2738fa10579067e0318003000228f49b3819e80c70694001800100c63d8c55641a58006012400081a504aa07e451e41a5800601240d281d105b207e6a948a3283a306940b584c70b7a139c0008532834b000c000819f8a962eca06dc00301b50286194873c80c7000c5ce40418b520eac0314003808223340208003014206940cf85a92486215c402890b009202ac1d8855d0b1a280c3ee868d098e09420deca0729ee29da0d2c1110082000c0cfd4cb1091028602088cd00920104001819f009201042d480a0833f0ec4161814712de27ec3499243010e16348368851104e12e43bc8a592b662ca40798c6b1d79059e09c9148828f04444e94003808223340014109a72209f2001c0030576042416c89788213000c15d81468007010408480030222021c7d08a63129a28b2001c9b3000504260b58108800700040018967129a25ba084c0410b520124084814780021a7c02085bd09ce131c51c410985b202844b7408f80022bd2020c1090002010453f80490002005c08889b30b4a059c1d4838b011e381c3e587790a9e2bd4625858d1ed233f459484b918e1023e1d489b30b4a023c031814682cf005c0a68e9f2862000459c804919b6306c13381cb12b505360008c3a828f000408fc54b13d101060248109028e047c0008087002a2824539897b04fe01020a3c11f0002021c0248017136616941eb85c310221de40a08af50726390a0a0c00113dd047e000858d0b162b92084c0010212095453f4109821200047d0800314fd04260008eff010e005411685a507ae094c2e140db80022ef2047c0010b1a16245764063871614fa000c0010e4e018c047801f0b760f14024911522f6201c45294351fb210a4083814d06a2067ca19408f8002023c4528048811f00040de808f01b6005c4888001037a023c06d80171481036e0008049078a16ec08383a1047e08b442e854b1489023e2df818d031626fa031c063011e007c02c8351033e0aca04bc3750509023e04781110002292a047c001012e023c16489c2811f000404b89b30b4a018c0478a4b13862af478083a710c62f1204bc00105a6018c000823f1495023e00081bd17a1018e0248001800206f404788d9011e06f40318001095606340c589d2811f042406d809702120e2c047800122f6131c4228a0712f2169c1ea9081102220641d387790ec62954a7b95b306ba051c53b82cb0bee09e47534097812e036c0844097823e16340de808f021225e451d82d509b2025c809411f8212023c00089631c1e27d2084c207011f023c0a0810910c616340de8063002e26cc2d285bb0002131c2e1881110321de43b194f72b66231407989cb181e047c16241418212163400b81bd00c60e2c4d985a5098e24ec4dc8f01074e509c5c74109837a018c00b89b3037a018c1c585a5000226447078aad10c62b241d3853f2aae273c0e88166811f00040de82c3002e018c84889b30b762b544e983d5011e) (ReplayFast.packedGroup 6 0x47e5a4889d244223cc2d6838f02ba2f845c28bc50b2611843468e7314ce2c3c5f38111919e331414d8d1301ca045403d8e1c82132bbc4798af504be2af2083c00101f627b2082c015045a16c42cf85cd263204ec98b8691281e0dcc0829204802f00541169319002e4c5a07dc015045a03ec2d885990b9a017c98c813b262e1a44a078373240a4f7c082c889009e4a6497940fb802a08b464780f1800221ca071c0011701036e0008c66819b123c8f040ab8b621e0a02fc063002a017a050c0011772319c7f3946a80c7005411680630de21edc7d080870b3244140718011002616c42e680fb09c9021e000808680c70054761822c806b000418940159166018c00a92db00c616649c5801501e2018c05587130b3200540508a3106b20aac00a85290b6a0f0464381830166290c34a814f08b200d477440b38b6a3332055c01500c6056c08681010852321a050c0631922005204bcc210a9a30b2031c05900c600541cd90070142414c0788096814300547458062812f00045c08b35034219fc0738d808123000406640638002018c396808790e627b2031c001002a01044f68c67047e03c4431882b22f62e0433f80e718ae139c60b800700de134c1938e2f1e663d5c3d994848083000461b401580c64ba400a8b85010e018c12492e9002a01045f992631691021e03192e9002a270a031c0011772018c1a88091288e00048ca89ed18ae2e04a9a8c6680c7005402cc00117dd01268848183002f0dcc9ef4015802a005c927885b04922e3c5ce813f1779005e0008bb9002b00541618017249e216c12490e1097201241c583a900820a9c34f8059027e498c5aa40599706306c34782af19de073a020d0e10b324e2c42d85b50742038c81a90310f6e01fc0208013026e06dc78d804f02b20d6438982a9049901261528c3b17f648b442a87a70ebe3f446138fa103fe2d82020cfa109c9007e339879a802f000400a801718ce007c5c082150082167c0548d5b0dba1b8460b83bd02720d140b3831d0266507404b40418002005400b8c67003e2e04a9a8c56803f00042d687231f4240c462b8c5f09de163c7e894c708c21fc41b68770802f000400a801702a2315c0009427182e0c9c88a812d078a0ea41c582c309a60f343e487cf0f6220bc40486dd277e1a147058b8107420b0200bc001002e30dc63385ad0f021a3442a875f1d5200047d081b312be315a00bc0011a6e30da00ac0150006493c12489cb027e27ba00ac00310b6274a001c9ed0003000c00a818d0002005c00f804900b2280c11c89f50bce000c00a818d00b2000400b801f140601044fb9323040227e202cc017010e167c7d0808d009216a400f800114f228b411c85b91476016450c40498002041200fc16b002f00040018ef5002900060018015031e06340888991002e08fc0248003002a063c0888017020e27ac0c68063000204fc47989848003005400083c70b7a1d4400f4063800600540c78111002e041c4f5818d0002264c818811e803f044400b80010b7a3e84263869f09ce04aa00ac015003e018c050823902d629e2050c015003e018c001816302d6028405581c7196a29e2055c3b702d6000414e8a0b07320f8452a8a7f147629e41aa87dd1436029473040a1803e298a031caa70005007e00b8063003e0122031c01700c6007e745801e80c7005400f80171d3e0e64001818b0222041c4f5800106ae522c4f789b913420ec434688af027a21544e587a7105e04e498d8fc3014a1cec263883104c61abc29781f31cfd007e00180150316051a00ac00300c6030400a801f13362b5400b8e8b0182000c4cd9391045a005c74f8a8f155a01243468357027a052200fc0c10166298c1cd8109045a036c51d80ab1f42202c00f8a4b0dfa286cab690bb03f222a40508a548157036c51d868b021213641cd800114e255b42ce93a32bb642ec42f86fd1d0e01a42be811b085202ac51681df0351036e7638fa124c628b2059c0c1002e40c47d08107045a02cc0d281b3014a152c00082288167030400b810720624f02055c58b05ad023e1b9818280c7018c4c88111140d018e03182bb12f20aec00b9367020e182c4f3406383ea274a02cc0a519a9005600a80c1000216f461d8af514fe069426c82d926ce04245de869f1ec2316463084e70b4e08b4347891909de34342308d0b23e50056000801502810106059824a802b30ec15d8af48007018c0478a570082007c02c8111020e036c0018369073a005400085bd0a961d444108aea811f018c020801f00b2000c67880db06d2023c2c680ab03a22fea055c041003e0164001811106d2274a047c041003e01640018369002a2b52031c04100b2036c2d281110002018c2c6808f071e04841d380aa8243010400f805919e2000460d40ab8a7e27ba047c041003e01640018369029901060208111011e000c0b58239148d01060478a4b02f202ac0478041024216340478913137d04861758bd08157023c00a8abc811f067c047858d0222000c0008a7f0b520484535854f09aa29e42e1880f1f664abc72380aa8243021c2c681110372166c27f800114fe10ec26e8407024205ac53c855529ce534c0be87fb098e478c362901f0d1635f47ca866126ca3db20dcc111002a514c0de419f811e04440dc417d885656d2047c08f02fa067c4bc81dd1366)) (q (ReplayFast.packedGroup 6 0x6fe0d0924f244222740df859500fa246c6688687192a007c5c38b95173e1a2c5c98737173106fe9108bb0834306849108bd51745068691081a1194e2ec20d0cc8f244215345da416da4422eaa0aac15504e24e4a0aac28f0e9e079a019c231051e09a40b2821f01c602440df8033052e0a3c0aa816d001e016410e81dd03420e4403583291c3e027c2658d7d091e3bcc157874b01b60ebc9578223047e0b3a0b6c1a5037e50620aac1bf0066003c04883dd052e1d2c0d28b77043a036c0e3806b072a16443488295045a077426586e1245a0ebc7ff885110a61de43da816d01e60554176812d055a0c2a10fc26901ad05960b28230837f0a5c0df4033852e00cc0dfc3df02f302440014033851e00cc0b2809107ba414c0bc80e3037e43dc02c80e7043a1eac03581c701f234820bcc165051e00cc87b92b7240e035c6de827104c9059614b800280670a5c001826d072e0a3c8ce8297076a003c128803302ca035a019c0292b3e00cc8cd93e7013217842f1917b043e1ee434c941a82cb00a424e84e90bfe0614135827927b60b9c1c3866b05b61dac7d281651a5209ec693416584e200a46de826b070e0b6c173827903ae059413d86a51b7d05966a28dc91bde0594286817884f709c432681f31b7a09c413c86a51b310946073825084db4b040ad81a484d30a4c1188293053e003c1db939305fa28ec0988cd106a6056c3a791550bb502ae00a80ab0459099e2cb938a84cb33046b5425f8bc2419a129cb830ce63162007c00f272209b403a42518182139c2658de482e302a40c640b59f4201d2007c00f045a005442d81a4801f0e6c007825104a605dc2b894a901a64942007c00f04be44cc3fb80b5121e05c212fc00f00f20214314817084ab037414b869f0002039c33f84a682e34a9c03a400f876e0e6c0b881770ae252a40c180b1001e0434713425390b60e6c446825102e205dc2b894a901621b2403880de84a30e6c0428079110a22da102c03506b506b628581ad20920812000c0012a2d09360008bba80e300040384075800201d2073c00101cd075e00081d6849700047f3424580024f7211fc0010fa908f60008a2a847700044a9423180022ee2114c00118ad08760008af2840f00044f042058002154a0ffc0010aad07ee000855883f300045c641f580022f0a0f2c0011811077e0008c0083bb000460b41d1800230620e7c00114e9071e0008c5e837b00046314191800206420dcc001149106de0008bf08367000452941a9800228120d2c00114f9067e0008a68831f00045b7418d80022c1a0c5c001162505f60008ae082f30004574416b8002263a0b3c001166d05460008c48829b00044ec414980022f5a095c2cb148903ae21284c31ef1025e0a4812b186603ac04b4149800230dc2da9285184e48845ce812b186603ac61085950d1e12ec3af88550f024a6c61d412b94c6000461b85b1025617342b980eb0ce104ae09584ed01d619c4531412b800230dc2d89285184e11840a48ad50b2605740958001186e1c8c2d7877110a2490c0a64149800230dc2d89285184e166493485cb16c212e43398149187616bc92b814da4422e720a4c001186e16c42cc87ae828f16c44aa40eb94c6000461b84e10ba203ac2b98cb91866493c5fd9221173a166456a815d0b2a30b42cb8c270b0e118434785ab14ce2f5461d41418b6a439499988aa82571d2461d40eb80021a1c61b40a38cb61d2432b811f26e21c2c5ea95d70552028c8c293c50cd21e4c0958e450b66487c8bd80eb22aa503c0ad8129285a04fe2eb8daa825704ac06089610cb6195c08f87491c8a04fc9b883c5194a028c385822d0d0a575c1548b9d02822c5c0e581e4828302a42d58d090fea1ea413181cb163d04fe09586570cb6030408f89610e924dc438595d717f504ce0998a8100de2a22099c06b00da2bf2095c65b0cae047c3a480c1078e0aa46d9411f8e92047c090c3c323f1047e3f692ea82230dcc8d0410980023a7c08481d70002488a084c0c100bd035e0008b348137000461b80358002026c00f8071114a509c88a917b27ba464409680a5016218a45f78bb9006a305c1c5868f103e00043d0830521de2cd45c08359193d03460008b530dc22df204dc01f0ea20004038809b000227cc63980b9026204dc06b850f01ce19fc7a1409b8002545ca8e401f8136007c3a485d109c24a6c2ca85b312c21c9c4679221078a44548bd937101463bdc41493c5026223e406886ef0d7a44843348387074604441278f1d006e08f46218ba317b2300c59381cb01f2397204dc01f0e92174427089610e4e48841e2911526e2028c77b93c502621bbc35e91210cd20e1c1d181111e3a08f456d401f8136042408f8bf311e6488444e8c1b177a007c62c411f8136042408f8beb11e6488444e8c13176a314c00fc32700e6007a08fc11f027e227447992ef1815047e44e92ef17c1026e08f8c6516fe488444c8beb0b5e04441d5873510b21d8c04d8b32823f047c5c1811f11e6233c910889d0d3e04440f18b39177a306c62c81cb0d1e12fc7818f0f01a613848849203189610947854111a442233c4798cc50536344c1ac8111026204a464f94b92a41047e084811f11e6048409f8b5482430eac93588590ec6026c42885ad0e4604fc44e88f302ba302c58a859308c204443b884ef181d) (q (ReplayFast.packedGroup 6 0x4bbc114823918e602dc0a1808880fb27cc0d2407780ce1d440388f44808b01c40338231056e01f42dd83c500ce08c402081dd034a323c03b8185222a011466280a5025a288c06b4045871e0e3410e804501c502260ee872d037a1a243708f4880e3022403888a501b50226033807101b600d415181a500ee331203ed427034901c6033872d0ea200d4038807d069e02240d2801f1cb6196c35a871d0562191c1064089811201c203ec07100fa0774044c44d034901f601a806701ae0104071838d132d019e060807d01b61a2c04481dd00ce00d414f816501c6035c63a87a710aa4aba033c07d0086034404481dd01b60edc0338059055e003c10e83930b5e05741aa865b03c21dd407190ed0f8a08c411c8c3d08b1034603e80db0e4602240ee83af001e08740ae83b700ce01641578393255e21443ab821310aa1e9c2d7868b01ae333c125869f0462336c93880d081130edc03e808900ce003c10e8a0b01c60e5499180db0b5e010c091833b29d61dd4659865b204e43b4118845702d213740734123876e01f4044806700b2282c07180db0b5e1a2c06b8123046217bc0d2412384ae252c34f80a51b1a2c72044c00f043a01f450580e3072a036c2d7868b02ba010c1db80c1052e0a7c0388165072e0ccc15a889b045e08541d8931524d61cc43e280a510aa1e5c0bf87a718f6050c1b182290e0e10e47de808904b6048a0f0c0351fed01f63a5807c834340ec427874680fb34640389331061e01f411e88a504623464007821d22f602940ee83ad158e1e8c0ae807100b20abc63b951281a30edc0e58f0304c2098c01a836b014a1f740bf80d1025a4af20c8c4e101bd04ae6c286c301e60bcc6bb850b0255045e6be90231b25044e77284490882375a01ac113006a069206cc64f01b1044e01a8160821b283487a8a4081b3130c7ba407b86e6515201ac0d9003e13842e880b924d20a7446786870ae601ec65c8035012d01ee1a8815b08f20564072837d11f201ec3c240d980e20a6c148829d089a0d440ad815900ee4ae43a880010d3e092c78840d582a60d4409440d38d161a3c5d640cf8d161a3c5cf40b98aea453a058cfef2209026e1088c8681171944a88801a80cf0e5c4454043834a007e00f80cb00861f94033874b00fb0f1496980711615019e03b815b00ce0d449b880710e1654da03bd17b0162229c6478113021a026a033c15b0e260d4403895368087007c02193910d221d44000869f1bf9010e065801f00860edc0e0807700fa24ac0988137076e3eac14e8933072e0d5c0ad811306fa23e40c285710af6022c06c806709c60e0405c82ef2986531205cc70d2116080a045c29d0a1e035412a407d803e010c1db88f306ae032c0e0800f00e2499c1bb807d198a344c0728137011602e409488f903c102e601c80370406082432a9038811702e41f193030a1e138a03ec071076e333c000869f19b6092c7814077a5a601c492a40438196007c3a880430136022c43280e70cfe138c2618f868087007c3a880cb06a2010c0ad8fc502b203940898137240618a447c850f00ee40fc84581168087007c3a883510196138c716920302b1007e06580af0342010c0c892210d3e2274467807d019e078c21980d321ce079c06a9205003e0d44abb820320ba087c3478dcc843f10f46ed8d9104ba34ca0f3c1e301a6439444e807d0ba2438400f83512aee036401f86c70e1a564a069c8cf0162034c8708347003d078e98c867101a606fe2b990b4819f02bc0d0889d00fa233c06580cf0eb64194aa3407d923601f464a801e819f032c0c880cf1b51064691d917b016244549108629249e46443f283c50b6a06443a4874526e24f142e885e31dee1064101913915f200dc66241a1815e025a065c151015e30840a8816102a20684647813b1a26032a0d0c151119e02bc0df80cb198a344c0728119003e0df405881a0837f233c124917b11ea007a0d0d0e522f60e941de889d015e30846258c3f0086490c42c876325de4bb46018b690cda08049348bd91fae0f3419580750e822c9a08cc8cf0b6a1664487810d11f22862067c0cf0c9a233c927922106b23314492889d0866080c825820d231a432c38d40cf8196193c0678b39113a010c59593bd10aa1d7c34783a9097631141b78b32819f493c057804324421a3c1528b211622227458b8737188a0dbc58d40cb815e30849108871249e233c0f1869f00862c9c9278c0318960cac0e58f0902320d445ec40af819602bc065939100e9032e91085b501961d3483d8743278a322c31f85e317aa310490d81911db6197403a83570e3d032e65792210d3e4e4c052800f00861d3c6208cd119164cc406581a1037e033c0f38b650a9a2daa0f3c68d0b5a252a0dfc68d0b5a252c54f40cf87621a342d6867f014a033c25b8b78819f19cc06741a18cfe094c3478df4819f01cc7a080cf1c69032e62d8aef18a62dfc0658bea83231d2490f416d875634b2021c04302c3227403a40af8b2e137c8824043834248845de889d02da4884021924f171d010e0d092210d3e0ebc02181e712824e4a021c4610b5e1a2c25f83af037e163c06093bd188a2154052875f263212b4021821f14ce05740b08cbd03221d9c057421fa4422ed20f3c68b097e0ebc0df922103ce2e644a0931883cf11842d7858f0e6e299c5c984e11a15) (ReplayFast.packedGroup 6 0x80e2ca952484033c8c0a08f2883ff05f478f411d823a56f20fdc43b03fd07e621d840283e710ec0fd40cb8c9e032a0f4c4470195078626180ca832b1534065417d8886032a0a8c4410195050621e80ca82371124065401980260062045c3bd0115026e1a6809a8233046c0a04073995e01ca080c1010231043e1ac9460821b025c4e940af815e010a06cc5ad14cd035e506810d1421031630b8edc803b329400e4089888a032a00ec043000603642db86f109e6150404884c1125222543fe801d0e1e534c03a401d803a036449480c5126205442db86f109e6150426088950ffa190436683c50086000c048910b0e4e035c0f094e50bee1b1438686b90996139c04493d70cce3d5478b8e631eb608dc21f90610c561e447a640d789e6150432084c101ae1b1428c933481af1ff4001871b0cb623ac3c684cb209e125c06b40eb896a158c25840d9818a010c68883c5112a0074144931722f6445402580eb01b201d2075c01d078a4c5c062932302a24454021889522f64da405280031a220a2437885290e5a05f409280eb1ade0d747268e511c9e1f240ca86330e261c3c13c87a11cae396412282310c061ac410b8db481b30514991815126d21a0c7d08889033652ac8b180371b421c4c06c40c58512010200ecca50512043c0f4801d272a167c0628074821f3294144810f008607ca0fac6d5060107ce2db801d078a52042f4410f821e01d20e2d10b09e60712087c289194a043c0f4801d800605f400e41e9994a010a01ac2a3006a0aa20f3c4f30982442c09a80468287082c127948f028636aa0f1c34506b207a20efc4e102b2056c08981d388ba463451f41cf8dd63e7a0aac52f0a5a39ea07dce770a623cb2055c597049e1d9424f407380e602ac07d813988b2044c26d918c81f71d3c21c871d06ae0d2c0078cd1024902ae3a7871f06ae0cfc1a581d280e7196c0518e5f039e078c055874f1f92431c25c870b20761b7432681391882575c451939111d6184407d807303be05540a140738bae34ac0f395d300e625f20f3cfff13c9078e72f8074839f073c1ab833f06961c440e9c00f024a399c2ca8c38839f397c32d80a30cae1d3c38c91e303a60ed430892ab013e16d462093930ba20fa4649867f238646fca988077045a073c0ef832f0285077eae981331a5501ce03989aa83a7196c3a795d680ef16c403b41d18d1608820e7c5d72ba637e44d186e11331072e3458b3083731a2c4f441b3898a032a063cfb5018d059679881b302c906de6d38da90d5236b20d9cf310d521aac7a041a98d161a3c4dd419f82b601d20cec57f0a7214ec191418d833a037a01fc03f08ba032a0c5c4cd019505c6014904b23aa12046ae4167884a032a04cc1850306384c04c88d304b102669e78e27013105460d983270371044e22d811301950536029917e8217080c065410980ca3b02065c0cb0212067c084874f04ce01d2084c109218e042c92a83b70b6a0bec96e938a82130424085c74f02a103ee12f8eb30dfd032e61080cb01f6042c625413d8552324415540fb875603ec56d928f027905262ad8a60827b0e3c1d5813d07a103ee07d8fa1029103ee0a68adb02ce0f1c06580fb00e9059e06589da829b032c1d589db11aa30fa0a4cfe51f4e04f60658151029229ac33881bf09ca041409e414994d608b400a813d95b606244ed410b99960542084c0cb0122053207ccd9d0a62353a075c1a9037203e40e740d984160d6a031d26900c502a620e86cb0835006600c839f021656344db40a1a442010a00ec1d7000500060f3874b07323a2400e80031d3e02a40009391045a059c0c586e101410006054801d00063a7c0b3818d07624e4411685ad05f205c40008e8d09964a4c11192430c0221543af8c7f096a109c0e940a9a8620e6474480d903ce007400180eb03a207e434980a907623a3423883df0d3e088c0f98dbe81d73a7c66d80d9027a0e6419480eb03960d5c00081e281b303641db801d1d3e04240f38399058e0edc88a917b0b7606849c8828f043241a438986951faa523a09ec1e70e9604240fa801d272208b40018399036e1b8474e80eb8066499a06cc13d01d6079c9c883b703821d2c084814903ce00741168425000613140fa81b70dc213a47bd870701b103ae0848149003a4e4411683b71c6e509c34f8001038213a4075413da86200749c8822d00063a7c1cc83570d3a499c83484e90066336c34f800109963d6478781f3049a1a3409e878128ce077a084c01d272208b4a51803302121e0406d874b03cd04261db88550f4e08047d5801d000634641b4820700020074001803302120da41258262840f02a40194201803a000c0848369045d079e04889430005078e34f8f0882d313840b4404ba22a012c8bd406f83122a7a036c0c100da01bc0c741e189e616dc37882d10e36150441d8522837b3c542978e7482fb323c83b416ba08a411a0b4c191033a03720b2cf3b0d4e3cf20a1d5c91655048e021800281a305741d38201064e0abc8a587c90abe1efa062c0150a0a08b205bc0c101f5022633f80e71ead01be037820700e605aa037c06f00d605f203ecdfb0d4a37f203bc7df0b9901c669790f9018a379a036c06d00de2a7a033c72301b501161c781891126381a021c045114a019c02080db0ea2011403880430d1601dc801807d01c6)))) (q (q (ReplayFast.packedGroup 6 0x1b4000805710061ca43958fa50afa15dc2e6874f0b02198c014837f0122023c059942b006a050a048c00102b2015c40187290e563e942be85770b9a1d3c0148b770e3640ec6b98b0f016600d418640578e521cac7d280290aee16040878159011e147438d840d125e015a047c5490c921b12036c00100d215f42c185810aee173409084e11d6200a4395872906fe0e0c3a78fa502b201b402984390e36023c23c81f50cf607dc0878d7301664394a158035218a064c04c8af7153e2bec49f8afc811f1ca41bf86db0bc24c5c814406d82b6056407280590a9200e4177812880d300042c185810afa15dc2e68eb100e9019e296822c80b706cc0c589e280b311640854047a06a0002017c02f08e9010e0fe89011905010668b8000806736cc38980059aea00146d0400f84023692002c1ef1b15000e00f863b1d91000609181a500860014000804701220304007821d02ba000c019874b272201041164003800a02443a5800f043a0164002800101824e44116805b01b6038c00280c10006077491684cb018d016e0608005272208b41ab805b07c20ddc007821d008e02940c2817f0b4604b406d8119014a0e4c0ae82af217e1b8493b81c913020a04118405b876e0012007c00f00090166002800101ce19fc0338047018205740b1806d013e38a40198e1701b63b2c18b868d01e247f40c740418232036c70680e2800b00140204047800a024402c8041008e1d2c06d4047800a01040d28001294600cc93180e2800b024406083c70ea2023c396826d049a08740c481d700b2010c0ee8091078e023c06087510e5a09b4126821d03120e3c1e285bb045a1c9c19383a71f5e23543e487cb0f9e1ec43bc876d105e53dc11d8229038e132c09f812d026e04c440480470dba1b7c371857f0e8e1a1435686af0cda1804a878069042a034406480f701ea016c32f80a7000904fe04883c7110104f682694628233010c0ee41078c3a44fa082c11b1b4d04060a880891b8903ee32d826280d73a042988f828007000c034806b20320872078c04303c903a630381a6810f02ec9f7404381e209a402180e9010d03c6074804302f2509c3a840e9a64650c412b408f803a03c2042c51323ad02069de868b1ff901e66c58d75291e07bc11c8da080c706f4384815501f500660318019034a003c43281068033018c147810500c6167c85a80631f420a3c0428019274617a42cf807902ea202c90280811156049c83784db091e0dec2da85cd011e4424027810b0e261c340da408f8b6a17342c2819b00a613f4085871304c102160318fa1001e0a3c2cf807902ea202c9028081116a0a8445583c5024e33242da835b21c241bc26d848f01d22224042910900a6035c14a4085809e0a74085407980c60a3c7d085b50b3e0dcca40818300f2024c85a40798b6a0dcc0c1839f21ce0de4031828f1f42167c8b180e5055a438426d813d00f21a0c032829b1aba097c7fc81c080f3018c147837306ee439c1cf91630b6a060c07282ad21c2136ca4080bf02320684141802102d5018e0078075027e018c2da8599002e04047748175010a01e4314808e827f01d400780b7024504f6007813c824f16641bf8379115605d204cc67f027d01262cc85b50091024e2cc85b501262224242890301ca051439f809882330a7c77480e5054a0a7c774920506e60ab41bc83770b6a166450c82a3016a07fc0cb829d0232049a0cbc29f016a0a8c0ff82ad0b6a0a740b5c0b503fe065c0b5810a83ff003c1554197853e136c03a4119853e48141b985b50b32286477480b5001e04640cb857f09e602ec15081c1042601d20e0c1c103fd0ab682b851102310a768df807514fe136c010829d0553120401c85172ae10a76345829c854b438414f42a3853e0a3c03a429f8086003c00180b704d203c205acfa1016a01d4021805e816b003c03180b4804318dc32e92171fe6068c01040df803e037a14ecf2b02823c9214dc06500ba128214ccde10282374a14bcdcf0282377214acf1302823c52006c63300190a4e6e381411ba90a4629c924a8243171c430402180420484895428f803e137c04680de850b3b7428b80118bc20a1400890468517460c7d342899bd605f46ec425b8b62407459687e083bf05f412d416183d237aa057cdd90282372a00fc01f01430584021401f803e02bc0508035008616d44aa81de850f010c26f84e1003e01d20efc65b03bd0a162f1841308d509fe0be8d6484fb374c0448de884b309646b441db960224dc0ed4257834a0bf412b80af0459095e12b874f0349095e12b8075015e0c640bc425780ea059c12b80af04ce05e212bc74f015e480c0f084e904da1d2c3458f790d3e095c0198f2684f7120428b426d94fe09a60d2923b00e908060a08da283ff08040f481fe84c74e6c1ac871d02b210e42a4426185721b440da425d9be607a46e9425b9b8a07a46eb425983d2358a12acdf302fa3782129c167045909466b281411ac5093600a822c847b018411e41098b2a13cc92f81090b09092e0b380ea849337842968e02848b377c0a08dd0847b121423542398e2636ca117cda702a23692110c73926c5087e2d88d5c83e7403c0f9400d801a0c0c40e421792b203720efc043003e0d640ef4215871e10b2109c4db2109082e2da800284130e7437b42078b62150c94c85730b99) (ReplayFast.packedGroup 6 0x43c9c88260852b152438f407386ae01ca087c35704ce043c0fec06903f9043e08784e500e7056c039815884ff09fc6b44169803e05a4001429381ea06f2148d5390dea008a018c3790061004601f80110225090e04c80e2839f17b444881ce8373080c9a5800e834702640d1828902d6021e0f684910042062c00e810b003e01a4389803505563e84148825104d20f0410b808711c2025429e824303710a468df91c903010a260f681a303160074016809902d60164034903d006a07dc3488201803e0aac7d080350432042c31183c104a6021c470814b051202541ad82df007907de38d913d194605120d1c1ed003e068c02c825d207a01a43878035055635cc8f1820120860f0411b41a38e221c340d191c9053102e605c81f684cf000c143801f02d21c4c072425384a61a7a046c287014e02340bb826685130b8409242618e3a1c7c925826100b103de07b811b0a623552142c101007e05640298436826704cc4ce42679f8245020e9c3590cb6331408981d302b1099604c812284c7334c6bd425384f2063a10bc271031d08560c08183078245520d5cd4502fa35020cfcd5303d235520b0ca11003206244f84151854e080a09fc46508ce008c217801a825f042c06840c5855623a401a40af84c62bb203bd5050069013602680771bb205446f24077809a0a2403b87131bf501de057826d00ee1a2c6fa40af809a02bc14480c5090232146ec828704ce031e0ff825280ef013414480af23a23214062809902aa1a7c097807702b602a40638dfa80ef013414480af190a37641438167045a042c09f8077015225d46fb850b1a8d04be13282791b550316062819e81530aa4062404d8152058402640a98c7610d48e48144811f0a1c272404d809a372c6f586170c76023c9ae841c811f185c64295b90eb6001c20f81ff0902023a026c64d1b963214001811b1bca02a46fb908b1a8e013404c8481051e40f46fc8d97050a14a408581710b0a17c429d812f1aad0136310891f083a00240038431009a0852054c11b1bca32140d58df9004f009c14786452496085c823800701510a3e04c8481052106ae08d8de50006321432686b103560264240903d1b2e0a14294810b02e216142f8853b001a355a142c22d240614c46ab41ab990a19348258d81161213fc81e85f10356351c218810b042f0a1483a405780ae10d20c6cddf02fa37c207fc483009903de08d8df081bf0e3c07f40a189e65622001c287003e000c06e40899bc205446f4400380060a1c06f8089042e044c072801f0e260634050408981ee02648f04003850e007c044828700060a1c01f400d8d62003210bc287003e036c0858216850703d438980e2850336940be8da884d3376c0a08dcc84c72b9c3708ac2840702446d441a79b8a14b46e84011820610c401684f3021603dc2c28011083a3b7400382028207419420c841b0bc24d74089410182020a4a02dc01f00b6139404c81a70e261c3402d80c7003e098c32a82ab00be00d431b8639277e139431e85ed078202cc3488183020650cc1168267039a08dc0b381c58166040c1288ddb038a06e61f281b880b7007c072871301ea048c08c809904ce016c1494267aae200e40ad426380d2007c12d810e84c3422c0ad41b9960606e40c4868b15d9096e0fe84e4838b04ec0e28195045907160e581030165058e085813b211904fe09f816309e6139424081c480ef1c0c3868076834712440d185dc8443042c2bf8575046a199c2a1822101a108ee3838546840703dc10180091efd08e604c8fea846312fc26589e2840313cc10042298a0e072a10fc19100ba037210ec01f055508560859060811308540a880891e3d085679381411e41068e30a81a30e31024e58c819516350006049800080430084000412182420002109c25b000101260248000840f081c000420384060002100d17d000107fe10f80008213042400041fd84ce0002039c073000104e609c8000828f051c00040ab815600020fbd177000107d676c800083df22ec000407780ee0002054c0a9000105a60b4800083cb3efc00040b1816200020eecca70001075e6558000837f06fc00040b9817200020c8c1910001026e04d80008147028c000411f823e00020e4c89d000102ce0598000838f4bac00041c59d6200020e0ce45000106f64aa8000836b174c00041b391a200020d3d38b000106964b080008343251c0004197964a00020c9c3190001063e643800082df05bc000418ba47a00020bfd5c3000105e63b2800082ef44140004175a40a00020b5d2270001058e959800082ab4a6c0004145a21200020a1cee9000104fe8838000824f44040004123a16a000208ccfcd0001043e8638000821716c400040f78b2a000207ac5b5000103c626d800081cf1d2400040e58ba20002071c5cd0001036e2e5800081a3172400040c98b8e0002063c5c50001029e2cc80008133165c000409183d2368a047c0010b62234438381c480db006c470819b2aa501a63a7800080af178420f4031800215f42bb85cd0b061604758812109c200c402b93df06fe4392018c0010aee015c0ba8177006201fc093405780d2015c000857d0b0616042bb85cd0242138439587291f4a1c243c3814f00da112c6418c7d047e31ba036c5410baa08b202bc00100d215f42c185810aee173409084e11d62)) (q (ReplayFast.packedGroup 6 0xc6ac8e030a6208b408585470a8a442c27c817911ee03340068321000e1ff403e8df2801b380c298825d001a38046c48d4b013a06b2006d075002640f4700800d1b3d010602084230532000c0168d590a5e08b408585471292124438587032ae207b48868e010152352c0b880e1025501060018d590082014414c8039007639a477d806f045a01ac02d8f1c80df35642a3849100b71c0c0f680e11f01014602080070f1901060208de122da55c4240802d03fe56e2020c00309ca0a6404c816b2b7100ce247817502860e7c13d8232805f000c0a84029828a188c027829b017d0086014802101e2044c0628097018200bc30b865301320144019806f010601e47d28e230d3e102c02080f507823dbc045822d0336016a045c1131f4a1cac29484fd01da03bc88880ac8067044c01781ed043a467401940518042025c0608051028e08b2028c1ed00520314063903b00a2087400a4051804207b4078805103b200a40898653207600bc30b80b1081601bc041808a818f00a4062802101e2044c7d28079018e388c34f82730159031e0f6821d015902c63898192812f0724010820b037901e60e0802183da031c0108f1d012e00a413680f701d2037401481ed018e3c7404b80c5004209b407b80e90a8e06840858529005a02c430b8179015255c432e863d00f200d410e8219044a06bc0a586db01ae0d6c6e08d77035a34fa07bc003045a059c3458dda816300a405840e983da02640bb848d034606e206ec0dd005d031e0658029012e0314074811300b2123424780f901ee12040018c83018e375a07cc1ed043a0a0207bc059022605e400181ed0dee0e7409281ab019603dca328dee81ef016408981791afe0b342858a4481d307b400c40dd83424304abf8494818b0264062806902d5031604b8256817302640b540978132025c002405b847604ba002c005005207b405c81ed00b2186432e800f00b6016205ccfdf07fe4752056cda50a5e354200acda50a5a36c2002c265015a007c0148005002a08b407880b18346003a00ac1ed015a03c478e8029000a02c40d3801f002a00849df807305321c4c38688f3026e149c007803502820712058c09905060562002c099050603c40f686170cba18f402d8004815b00a40568113091e0162056c0290087010c08980f103da0a04026c073042e00d2021c11301e20164246804d003e01cc0f6826302fa35fc694822b0502087437b839d02ce007c0f68073022603c4131817d1afe0a0410e805f008601642408099045a042c0ff894f037606b40d580390159027e5318f6512f1021e55b8ad1023a2bb2037c09900463f8c3ec4029852600a202ac035040500a60148013000601549259203045a067c14f853103d2374202ac02900260a240148013040500a6009903d03da56e431d865d0c3200a401986150216026404380e28053004c0f6934b0171004e0f688470006004c037802900aa026424f87fd00a608848b24055805a12248b2810b013206fc2c24029906e12043fe800722ca07fc20f801d2001004e009903d00aa00a404f924b240608b414f80f903e209dc6c3409fa07a07b46b9848f091a120404c810b01ba01ec05880c50dee0dd407e85e106f207fc2c2841f033a35cc0f68039013e31b41ad40dd855602c61ef80e2813f35cc0f6839d06961bda014c0550902004c014817903fe027c0398256813f25640f6903d006a0f040624055802607b402a809f0c4a466c0da409fa07a045c04f8091813205da02ac1ed207a4d340f081168027004c24680548027004c0488164813f492c90180f70459024604881ed207a55048e9809f02f200ec0e182e51c7e04440fa817f0af225649018186813f40f4a474091a07a1894a4740138026178c8b28641003a1a62009c7fd000e004c8b2810b18f2107c09f8d5c80df187445c4055820a36a2017c455020100ae015802f203a0154324902703c6449a017cd8b0c5e0244326802b00de027c6d180dd1b5602c430f861b1aea523c0178dae81bb1a946d68db30c82039c34f8163032e40a2058cd8b0c5e00ac0378091013e368c11f8d3d0c0a193433f8225016235d4a47813d213102c620091e316bd027e326844b1b4e06dc35581071b550246037801f09ca0412037c29301220414246804d00561f9481e848f0c9a31e4692828f00de3f7c25291a880df007c0398d75049e523c115899515f62c1405b918300de3e9a048c64d012203c401f400d8a62003204bc0f1024500ae0158097124a04ec94c40978056569c08585290c9a0a0402c809706a23f7c6ba860703f61ffc412809f291e084c2b980e2813f518c3168f2e812f1934140811301e20a52015c64d022601640158fdf07fe05e2015c01f045a1934015948f1b4a14bc2968d51207636c2015cd75012e08946d2801f0c0e08b432682810a5e354404f80e9102e00ac69e814f027213ac6d0409f8c5a04f204bc01f049a1934140811301e2027c0998d24811b08c425c8264803f01cc00f8287000606440b480dd01ca087c133803f02264fb4027801b033202341ac8351068a1c2404b8205026a02c204bc073012d0666001801f050e099c10f80dd0226013c0df80e502d2066438781f484130824155429f9aaa14c46f8429d8902161413d86ba84c32e7461d8c271a720432087c09901b501ce1ab806900e6) (q (ReplayFast.packedGroup 6 0x16140b0819b08be03fc242820f00360a9c0c780a502da298a00dc0f500260a340d8807b27a9000e00980f50082056400e82150302060c31181eb281e013c1bf8075003606f40018467047200a421a875b03fe13e40fb80a10086178401780551d0a1b6a00ec0f502b2010405380db006200747d081bd0066060431191bf005d007607a8013014e036c047844f089601240c08623008e01fc9f280be802f005c004801301ea029c06d8069011601ac02080b500ea05bc0198d5f04a2096415391c90c45005e00f80170082007461d4017803e005c57a801d808205540f280e7003a06940eb9115009645ec04c8eab00ee057c0478067279d005e07a8009003e02240de808b04da005c75580e7008a063c052808518b1011634f804501a63a9200bc0f5037a0104046803506b2019c0ad80e701e6011400b8bac811b03d400481bd031e029413c8085038e3162044c01104da03d44928029011601ac02f815b04fe094404c80a901b5007e04493fb003d017e07a8075011e249408c81030509007e0208a6301ea0104345872d11e62fec1d792af10a621543ae875f00be06f46138261003e311202fc0130b5e017a044c089140e00244798ac9277a3e9c42a885906c20e2c3d3876325ce2af49ba8aad01362a3a045c013011902260208ad480bf00440ac8925025a022411640458d46002446a8af4802f31645718041184e00241c7814900890026020810d0026002400b89b88013004c00489e308c208c403a809300be27ac4f3818f016602940b6819513de028c0ed8411023d005e009800913c6118403a809300be27ac4f380171322164c0ae809101161a3c06c89ef22f6445407381e5014a04b40478a2300ce2682049c013001201d40ee89ef01220ffc4e18327002e022c4f193bd06721ef4052818f1371017e0098009002e1a4498c813b124a503c8aa80d4802f029c009805f002d024600988f31395002604a80088117004c81b4009802627bc04b809f01ea004c049802d012202940c780090302272c00993bd10aa1d7c429875d011625e204fc0f5024e025a048c01303c20eac04e8091045a117c0ff400381ea07bc0014097812e03d400981bd002224944bc4097802627ac0498293013e11440d480970b5a1cd442988550eba1d7c07a801313d6024c0f0809d014a06544ba81810012022c4e4409f8526027c04bc013012e27aa04fc0f5002627ac049809901b6063c25c80a5013b059c9de868b10aa1d7c0754097832a27a204ac09902a9024e020810c81230784696408b80261a2c2d7812d027627ac044c6e103c2059c0b98536801323cc00981a508a225a453f868d01ea004c9358855037a0ef4991875f03c2061411680a50495001e0038008810b062467140798422063a039c073185901be04c829a80db1adc042406b806232ea034c073016d002e04a800a8013002415f404181ea01a4039804080cf064c07d40579bfe14b46ee404380264554a07810900ad008628b8420802301ac0088113004201bc008806b04da1cb4345869f1bda00ee0be8dda8043004c27281fd031e004c272806b00220a04009802106860d3c1ac801100d60164246832504e209e4135828d0cd600ec20b806d045a042c05d8429033641ca01dc01301ea0a44036822c804300440358059091e1234010803b1fbe18940e185f904ea35b2010c013002201ac02c848f091a022c021802101f217942f980790dee09c40448263044e3be40c6814b00cd022e008806b00b212042468099005a09fc14080f501c61c24009809904e209d413c826b043a192c3358fa1017a02ec7f0801b082a105c0119539045a024c0ca8a8b0312267a044c01304120d6a041c0f5006501be008806b00e60d640374079891a1df2037c035050101b61368a6321fa32fc4fe8a1e80230044014c95924060512008c02900d60044014809080a30b346a14029802601bc1a7835909ca0144384870f005a01e404481250116025c014857f08ce121411a80531f5201b2014c06f06aa0d64014866d0026027c1364029802601bc1ac80510e1200b41a784e50e1e01e404580970132042c25080950106066c014409780261394085848d091e12040bc80ab00f60a34a4080130216411c2f0841f00124f52045c06f01120d641aa8325002609b45318cbf06be0a2a044c01300de0d641a784e500a21c24387802d00f21a0c0448007009e20f2044c01300a200b4272810b00de0d640198fa106860d54823825f011209bc27d88892899022600984e50216026425c853b0242117c2428a19014a09b40b68e531a5901e604c810b09e6548c260823911ae2efa037c06f0e1201e40448351002600b4034810b09ca01f40f3808b0026042c636813b042a1b34094408b802602dc4d04089802601bc03c802d0e1e01a400e806b064a01f481e84e50112062c10082028113004c272802d00d2042c019801304da259450889f10b5e1a2c0b080de80fb004c08581cf0042139203cc10b021e01ac008406f821601ac121801309ca0042035c0130e26096c072405b9c0237f46a5850b0395014605c808e8083090c03a402781ea003c14080a9045d007e052818e8027072400f8074801b141c30681f88007000c044827d001a37cc08d8de8801b56e408581b301a2026483240038082000c12a825d005a009a001c04104ba) (ReplayFast.packedGroup 5 0x1ea002400b80010082000c002807504da06f4396800700161a7c00689f5031228ca006c0090d160ec401d8222801703d41368041000201d404c80db037a022c531801301ea00240c780a5013a0204116864d0196077c0b8828102c2085c106400781ea01d40de802d0132036c136872d0106003c129868b054a023c0418268800b03d40048003124a05644798069002e0004020815b000a001c0de806703a6196c07380310a92016438d803911be4604059862900220184032801c800f03d40ad8925005a017c013809902aa038c06d8253000e03d404c8707053a0162003c01301ea026406d80e302aa00b40ad8159026224940208007016618a4153823904363c6c711806d02f61c6c05486550cb201bc01182472141001e0098009045a23cc0348039022a01643868297034e091428380af031201ca002c0130006056c0208925045a23cc00b8001000e00b402f80270132087401a8155078202cc03c8253001600e402c82690bf600140ca81ca800f004c001815b124a08b40ac813711e6005c0008015004a00e4401803700b219340518527000e094c00c82490e1a069c02b850703e6003200cc01700020164051815902ae1c0c1978dfd1c0208a46e9401580260104492822d000202cc01a802b000d004607a8020800f36cc6d487070029000e07a8013002e0004020832500060d640038623040e00d411680631b65001e0098009002e000c1a8835900d200441928001008204ec0a7822d003200d4026818f016609e400381c70036007c38780570052142c0398189010d00a66a0852d1a91007e00b80010491006e0208035038e004419280010e121d64382824100b500661ac83250056006438487591e7d006600b800103aa1c4c6d4400381ea00440de8074800303d40008011037a000c03a801301ea060c1b98181009e188c05f805d02ea503c10a804102a60d641a88129006a0464015878d1b51000e07a8053000200440de804100ea04ec1ac814f06a2053481390290bda178432981cd0032006c01a8002803703d4004801300d206f4045818f078202cc802823700363a6c01891108037002401e844b081e045c6be86db161e01440384019802601041558003805636a2000c003001203d400980530872006c03480b500320a9403a80010f1a06f40a1871b207a4eb200dc0f50012014c21c8041003601d44928029029a076c81485eb0ca6056c5af871d231a212c01f8031019216147f8823d031e007606181d10312033a00dc0f500260024029808b008202640de80db005a40f4901875b027614ec03e826d0472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34361 : (runProg 6 (evenMask 217) (s34361,get4 s34361 0) p34361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h4 h12 h24 h39 h44 h56 h62 h64 h68 h79 h80 h103 h108 h120 h124 h126
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,(R Z4914 u12 12),Z1026,Z1026⟩,⟨Z1735,Z5667,Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R (R (R Z6882 u4 4) u64 64) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,(R Z4078 u12 12),Z282,Z282⟩,⟨Z1195,Z5073,Z1195,Z1195⟩,⟨Z1951,(R (R Z6000 u4 4) u68 68),Z1951,Z1951⟩,⟨(R Z2785 u126 126),(R Z7369 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z486,Z4494,Z486,Z486⟩,⟨Z1369,Z5321,Z1369,Z1369⟩,⟨(R u44 Z2138 44),Z6584,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3079 124),(R Z7572 u24 24),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4754,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z6801 u4 4) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3472,(R Z7795 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R Z4955 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,(R (R Z5715 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R Z6958 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z4138,Z298,Z298⟩,⟨Z1248,Z5101,Z1248,Z1248⟩,⟨Z1975,Z6192,Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7426 u24 24) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z506,Z4564,Z506,Z506⟩,⟨Z1411,Z5372,Z1411,Z1411⟩,⟨(R Z2185 u108 108),(R (R Z6714 u4 4) u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3105,(R Z7644 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z894,(R (R Z4797 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1534 93),Z5545,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2381 u126 126),(R (R (R Z6818 u4 4) u24 24) u68 68),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R Z4980 u12 12),Z1133,Z1133⟩,⟨(R u44 Z1823 44),Z5768,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),(R Z7077 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z4278,Z353,Z353⟩,⟨Z1304,Z5127,Z1304,Z1304⟩,⟨(R u39 Z2034 39),(R Z6340 u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2942,(R Z7449 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z548,(R (R Z4666 u62 62) u126 126),Z548,Z548⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨(R Z2236 u108 108),(R (R Z6755 u4 4) u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3259,(R Z7678 u24 24),Z3259,Z3259⟩⟩,⟨⟨Z931,Z4831,Z931,Z931⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5591,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u44 Z2453 44),(R (R Z6836 u4 4) u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),(R Z5007 u12 12),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5852 u62 62) u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),Z7224,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4366,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z5160,Z1345,Z1345⟩,⟨Z2074,(R Z6451 u24 24),Z2074,Z2074⟩,⟨Z3018,(R (R Z7487 u64 64) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4732 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z6782 u4 4) u68 68) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,(R Z7726 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z980,Z4871,Z980,Z980⟩,⟨(R Z1653 u80 80),(R (R Z5623 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2506 113),(R (R (R Z6855 u4 4) u64 64) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u68 68),(R Z4920 u12 12),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1750,Z5675,Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R Z6932 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,(R Z4087 u12 12),Z286,Z286⟩,⟨Z1199,Z5079,Z1199,Z1199⟩,⟨Z1957,(R (R Z6020 u4 4) u68 68),Z1957,Z1957⟩,⟨(R u56 Z2791 56),(R Z7407 u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z492,Z4527,Z492,Z492⟩,⟨Z1383,Z5340,Z1383,Z1383⟩,⟨(R u44 Z2151 44),Z6608,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3085 124),Z7584,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z791,Z4758,Z791,Z791⟩,⟨Z1500,Z5525,Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R (R (R Z6805 u4 4) u64 64) u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3493,Z7813,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z4960 u12 12),Z1105,Z1105⟩,⟨Z1789,Z5724,Z1789,Z1789⟩,⟨Z2575,(R Z6977 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R u39 Z310 39),Z4163,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1252 u120 120),Z5108,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z1989 39),(R Z6231 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2846 56),(R (R Z7432 u24 24) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z510,(R (R Z4583 u62 62) u126 126),Z510,Z510⟩,⟨Z1415,Z5384,Z1415,Z1415⟩,⟨Z2189,(R (R Z6725 u4 4) u68 68),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z906,Z4806,Z906,Z906⟩,⟨(R u29 Z1555 29),Z5553,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z6823 u4 4) u24 24) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,(R Z4986 u12 12),Z1139,Z1139⟩,⟨(R u44 Z1835 44),(R (R Z5781 u62 62) u126 126),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2617 113),Z7147,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4306 u62 62) u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1322,(R (R Z5136 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u39 Z2039 39),Z6360,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7460 u64 64) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u79 Z556 79),Z4674,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1451,(R (R Z5441 u62 62) u126 126),Z1451,Z1451⟩,⟨(R Z2240 u108 108),(R (R Z6762 u4 4) u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3296 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z936,Z4842,Z936,Z936⟩,⟨Z1618,Z5599,Z1618,Z1618⟩,⟨(R Z2482 u108 108),(R (R Z6842 u4 4) u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3614⟩⟩,⟨⟨⟨Z247,Z4028,Z247,Z247⟩,⟨Z1175,(R Z5016 u12 12),Z1175,Z1175⟩,⟨(R u109 Z1917 109),(R (R Z5874 u4 4) u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R Z7264 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4416 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z5173,Z1352,Z1352⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6472 u24 24),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3026 124),(R Z7506 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z694,(R Z4737 u12 12),Z694,Z694⟩,⟨(R u29 Z1476 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6787 u4 4) u68 68) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,(R Z7740 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z986,Z4888,Z986,Z986⟩,⟨(R Z1657 u80 80),Z5637,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2510 113),(R (R (R Z6862 u4 4) u64 64) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u68 68),(R Z4941 u12 12),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1754,Z5692,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z6936 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,(R Z4099 u12 12),Z290,Z290⟩,⟨Z1230,Z5087,Z1230,Z1230⟩,⟨Z1964,(R (R (R Z6028 u4 4) u64 64) u68 68),Z1964,Z1964⟩,⟨(R u39 Z2803 39),(R (R Z7411 u24 24) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z498,Z4536,Z498,Z498⟩,⟨Z1400,Z5352,Z1400,Z1400⟩,⟨Z2171,Z6624,Z2171,Z2171⟩,⟨(R u124 Z3093 124),(R Z7629 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z799 u12 12) u15 15),(R (R Z4766 u62 62) u126 126),(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,⟨(R u29 Z1505 29),Z5531,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R (R Z6809 u4 4) u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3503,(R Z7845 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),(R Z4967 u12 12),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1812 u103 103),Z5738,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z7012,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4170,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u29 Z1260 29),Z5116,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2000 39),(R (R Z6303 u24 24) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u49 Z2895 49),(R Z7438 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4599,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5402,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u44 Z2199 44),(R (R (R Z6730 u4 4) u64 64) u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3233 u64 64),(R Z7661 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z921,Z4815,Z921,Z921⟩,⟨(R u29 Z1568 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z6827 u4 4) u24 24) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,(R Z4996 u12 12),Z1145,Z1145⟩,⟨Z1856,Z5801,Z1856,Z1856⟩,⟨(R Z2652 u60 60),(R Z7191 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z383,Z4318,Z383,Z383⟩,⟨Z1329,Z5141,Z1329,Z1329⟩,⟨Z2045,Z6396,Z2045,Z2045⟩,⟨(R u124 Z2976 124),(R Z7465 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4692,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1455 124),Z5448,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2253 44),(R (R (R Z6767 u4 4) u24 24) u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7696 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z959,Z4850,Z959,Z959⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5606 u62 62) u126 126),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6846 u4 4) u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3618⟩⟩,⟨⟨⟨Z264,(R (R Z4044 u62 62) u126 126),Z264,Z264⟩,⟨Z1180,(R (R (R Z5027 u12 12) u62 62) u126 126),Z1180,Z1180⟩,⟨Z1937,(R (R Z5968 u4 4) u68 68),Z1937,Z1937⟩,⟨(R u56 Z2747 56),(R Z7299 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4450,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1356,Z5182,Z1356,Z1356⟩,⟨(R u45 Z2095 45),(R Z6480 u24 24),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3031 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4741 u12 12),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R (R (R (R Z6792 u4 4) u64 64) u68 68) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3410,Z7754,Z3410,Z3410⟩⟩,⟨⟨Z993,(R Z4905 u12 12),Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5646,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6872 u4 4) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z4947 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5701,Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R Z6943 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,(R (R (R Z4116 u12 12) u62 62) u126 126),Z294,Z294⟩,⟨Z1238,Z5093,Z1238,Z1238⟩,⟨Z1971,(R Z6100 u64 64),Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7421 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z502,Z4550,Z502,Z502⟩,⟨Z1407,Z5366,Z1407,Z1407⟩,⟨Z2181,(R Z6688 u64 64),Z2181,Z2181⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7637 u24 24),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4787,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R (R Z6814 u4 4) u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z4974 u12 12),Z1124,Z1124⟩,⟨(R Z1817 u103 103),Z5746,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z7068 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4184 u62 62) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u93 Z1287 93),Z5121,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R Z6308 u80 80),Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z7442 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4616 u62 62) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u124 Z1443 124),(R (R Z5417 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2229,(R (R (R Z6747 u4 4) u64 64) u68 68),Z2229,Z2229⟩,⟨Z3242,(R (R Z7666 u24 24) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z926,(R (R Z4824 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1583 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6831 u4 4) u68 68),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R Z5002 u12 12),Z1160,Z1160⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5816 u62 62) u126 126),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u124 Z2669 124),(R Z7199 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4348,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1341,Z5151,Z1341,Z1341⟩,⟨(R u56 Z2050 56),Z6420,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2992,(R Z7479 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4704 u62 62) u126 126),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1459 124),Z5455,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R (R Z6778 u4 4) u64 64) u68 68),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨Z3326,Z7708,Z3326,Z3326⟩⟩,⟨⟨Z969,Z4863,Z969,Z969⟩,⟨Z1643,(R (R Z5615 u62 62) u126 126),Z1643,Z1643⟩,⟨(R u49 Z2494 49),(R (R Z6851 u4 4) u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3635⟩⟩,⟨⟨⟨Z275,(R Z4058 u12 12),Z275,Z275⟩,⟨Z1184,(R (R (R Z5045 u12 12) u62 62) u126 126),Z1184,Z1184⟩,⟨Z1946,(R (R (R Z5984 u4 4) u24 24) u68 68),Z1946,Z1946⟩,⟨Z2779,(R Z7335 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z478,Z4471,Z478,Z478⟩,⟨Z1360,Z5314,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6520,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R Z7521 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z722 u77 77),(R (R (R Z4749 u12 12) u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1488 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R Z6796 u4 4) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,Z7772,Z3452,Z3452⟩⟩,⟨⟨Z1017,(R Z4909 u12 12),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6876 u4 4) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1028,(R Z4915 u12 12),Z1028,Z1028⟩,⟨Z1736,(R (R Z5670 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R (R (R Z6883 u4 4) u64 64) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,(R Z4080 u12 12),Z283,Z283⟩,⟨Z1196,Z5074,Z1196,Z1196⟩,⟨Z1953,(R (R Z6008 u4 4) u68 68),Z1953,Z1953⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7399 u24 24) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z488,(R (R Z4506 u62 62) u126 126),Z488,Z488⟩,⟨Z1380,(R (R Z5325 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u44 Z2139 44),Z6588,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3080 124),(R Z7574 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4755,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R (R Z6802 u4 4) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,(R Z7796 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R Z4956 u12 12),Z1091,Z1091⟩,⟨Z1765,Z5718,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z6959 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z299,Z4146,Z299,Z299⟩,⟨(R Z1249 u120 120),Z5103,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1976,Z6200,Z1976,Z1976⟩,⟨(R Z2839 u103 103),(R (R Z7429 u24 24) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z507,Z4568,Z507,Z507⟩,⟨Z1412,Z5375,Z1412,Z1412⟩,⟨(R Z2186 u108 108),(R (R (R Z6716 u4 4) u68 68) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7646 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z895,Z4798,Z895,Z895⟩,⟨(R Z1552 u126 126),(R (R Z5549 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2382,(R (R (R Z6819 u4 4) u24 24) u68 68),Z2382,Z2382⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3857,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R Z4981 u12 12),Z1134,Z1134⟩,⟨(R u44 Z1826 44),(R (R Z5772 u62 62) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2614 113),(R Z7080 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z355,Z4288,Z355,Z355⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6348 u64 64) u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2946,(R Z7450 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4667 u62 62) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1448 124),Z5434,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2237 u108 108),(R (R Z6756 u4 4) u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3260,(R (R Z7681 u24 24) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z932,(R (R Z4836 u62 62) u126 126),Z932,Z932⟩,⟨(R u93 Z1594 93),Z5593,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2459 u64 64),(R (R (R Z6838 u4 4) u64 64) u68 68),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4012,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z5010 u12 12) u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5855 u62 62) u126 126),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2713 113),Z7240,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z429,Z4378,Z429,Z429⟩,⟨Z1347,(R (R Z5163 u62 62) u126 126),Z1347,Z1347⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6452 u24 24),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3019,(R (R Z7488 u64 64) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z671,(R Z4733 u12 12),Z671,Z671⟩,⟨(R u29 Z1473 29),Z5463,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z6783 u4 4) u68 68) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,Z7728,Z3339,Z3339⟩⟩,⟨⟨Z983,(R (R Z4874 u62 62) u126 126),Z983,Z983⟩,⟨Z1654,Z5624,Z1654,Z1654⟩,⟨(R u113 Z2507 113),(R (R Z6857 u4 4) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u68 68),(R Z4938 u12 12),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1751,(R (R Z5678 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R Z6933 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,(R Z4094 u12 12),Z287,Z287⟩,⟨Z1200,Z5081,Z1200,Z1200⟩,⟨Z1961,(R (R Z6024 u4 4) u68 68),Z1961,Z1961⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7408 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z495,Z4528,Z495,Z495⟩,⟨Z1386,Z5342,Z1386,Z1386⟩,⟨(R u44 Z2152 44),Z6613,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3087 124),Z7601,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z792,Z4759,Z792,Z792⟩,⟨(R u29 Z1501 29),Z5526,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6806 u4 4) u24 24) u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,(R Z7814 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z4961 u12 12),Z1114,Z1114⟩,⟨Z1799,Z5732,Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 Z316 39),Z4166,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1253 u120 120),Z5109,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u39 Z1996 39),Z6240,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2852 56),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z511,(R (R Z4584 u62 62) u126 126),Z511,Z511⟩,⟨Z1418,(R (R Z5388 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u44 Z2191 44),(R (R Z6726 u4 4) u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7656 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z907,(R (R Z4811 u62 62) u126 126),Z907,Z907⟩,⟨(R u29 Z1557 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z6824 u4 4) u24 24) u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,(R (R (R Z4989 u12 12) u62 62) u126 126),Z1142,Z1142⟩,⟨Z1845,(R (R Z5788 u62 62) u126 126),Z1845,Z1845⟩,⟨Z2626,Z7163,Z2626,Z2626⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z4308 u62 62) u126 126),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1323,Z5137,Z1323,Z1323⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6368,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z2970 u60 60),(R Z7462 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4686 u62 62) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1452 124),Z5442,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2243 44),(R (R (R Z6763 u4 4) u64 64) u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3297 124),Z7688,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z941,(R (R Z4847 u62 62) u126 126),Z941,Z941⟩,⟨(R Z1627 u24 24),Z5601,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6843 u4 4) u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3615⟩⟩,⟨⟨⟨Z261,Z4030,Z261,Z261⟩,⟨Z1177,(R (R (R Z5019 u12 12) u62 62) u126 126),Z1177,Z1177⟩,⟨(R Z1920 u103 103),(R (R Z5956 u4 4) u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z7269,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5176 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2082 u120 120),(R Z6476 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3028 124),(R Z7507 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z695,(R Z4738 u12 12),Z695,Z695⟩,⟨(R u29 Z1477 29),Z5474,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),(R (R (R Z6788 u4 4) u68 68) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3393,Z7743,Z3393,Z3393⟩⟩,⟨⟨Z988,(R (R Z4892 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1658 u80 80),(R (R Z5641 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2511 113),(R (R Z6869 u4 4) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z4943 u12 12),Z1042,Z1042⟩,⟨Z1755,(R (R Z5696 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6937 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,(R Z4104 u12 12),Z291,Z291⟩,⟨Z1232,Z5089,Z1232,Z1232⟩,⟨Z1966,(R Z6056 u24 24),Z1966,Z1966⟩,⟨(R u39 Z2807 39),(R Z7412 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z499,(R (R Z4546 u62 62) u126 126),Z499,Z499⟩,⟨Z1402,Z5358,Z1402,Z1402⟩,⟨Z2172,(R Z6625 u64 64),Z2172,Z2172⟩,⟨(R u124 Z3096 124),(R Z7633 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4767,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5532,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),(R (R Z6810 u4 4) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3505,(R Z7850 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R Z4968 u12 12),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1813 u103 103),(R (R Z5741 u62 62) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z7013,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z4172,Z329,Z329⟩,⟨(R u29 Z1261 29),Z5117,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2001 39),(R (R Z6304 u24 24) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2916,(R Z7439 u80 80),Z2916,Z2916⟩⟩,⟨⟨Z541,Z4600,Z541,Z541⟩,⟨Z1440,(R (R Z5406 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2203,(R (R Z6739 u4 4) u68 68),Z2203,Z2203⟩,⟨(R Z3234 u64 64),(R Z7662 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z922,Z4816,Z922,Z922⟩,⟨(R u93 Z1580 93),Z5571,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),(R (R (R (R Z6828 u4 4) u24 24) u64 64) u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R Z4997 u12 12),Z1146,Z1146⟩,⟨(R Z1865 u108 108),(R (R Z5805 u62 62) u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2662 124),(R Z7192 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z389,Z4322,Z389,Z389⟩,⟨Z1330,Z5142,Z1330,Z1330⟩,⟨(R u56 Z2046 56),(R Z6400 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2986 124),(R (R Z7467 u64 64) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4701 u62 62) u126 126),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1456,Z5449,Z1456,Z1456⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R Z6769 u4 4) u68 68),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z3318,Z7697,Z3318,Z3318⟩⟩,⟨⟨Z960,(R (R Z4857 u62 62) u126 126),Z960,Z960⟩,⟨(R (R Z1631 u24 24) u64 64),Z5607,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6847 u4 4) u64 64) u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3619⟩⟩,⟨⟨⟨Z267,Z4047,Z267,Z267⟩,⟨Z1181,(R Z5028 u12 12),Z1181,Z1181⟩,⟨Z1940,(R (R Z5976 u4 4) u68 68),Z1940,Z1940⟩,⟨(R u56 Z2750 56),(R Z7305 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,(R (R Z4462 u62 62) u126 126),Z459,Z459⟩,⟨Z1357,(R (R Z5185 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u109 Z2110 109),(R Z6484 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z7512,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4742 u12 12),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z6793 u4 4) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7765 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z998,(R Z4906 u12 12),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5652 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z6873 u4 4) u64 64) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4950 u12 12) u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,(R (R Z5707 u62 62) u126 126),Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,(R Z4119 u12 12),Z295,Z295⟩,⟨Z1239,Z5095,Z1239,Z1239⟩,⟨Z1972,Z6116,Z1972,Z1972⟩,⟨(R Z2835 u120 120),(R (R Z7422 u64 64) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z503,Z4551,Z503,Z503⟩,⟨Z1408,Z5367,Z1408,Z1408⟩,⟨Z2182,Z6696,Z2182,Z2182⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7638 u24 24),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4788,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5537,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),(R (R Z6815 u4 4) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R (R Z4977 u12 12) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1818,(R (R Z5752 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z7069 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4254,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2031 39),(R Z6320 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2933 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4619,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1444,Z5420,Z1444,Z1444⟩,⟨Z2230,(R (R (R Z6749 u4 4) u68 68) u80 80),Z2230,Z2230⟩,⟨Z3245,(R Z7673 u24 24),Z3245,Z3245⟩⟩,⟨⟨Z927,Z4825,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5580,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6833 u4 4) u68 68),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3976 u12 12),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,(R Z5003 u12 12),Z1161,Z1161⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5841 u62 62) u126 126),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u124 Z2674 124),(R (R Z7201 u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4362 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1342,(R (R Z5155 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2067,Z6436,Z2067,Z2067⟩,⟨(R Z2997 u126 126),(R (R Z7482 u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4706,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1460,Z5457,Z1460,Z1460⟩,⟨(R u45 Z2297 45),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,Z7710,Z3328,Z3328⟩⟩,⟨⟨Z970,(R (R Z4866 u62 62) u126 126),Z970,Z970⟩,⟨Z1645,Z5616,Z1645,Z1645⟩,⟨(R u49 Z2496 49),(R (R Z6852 u4 4) u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3637⟩⟩,⟨⟨⟨Z276,(R Z4062 u12 12),Z276,Z276⟩,⟨Z1186,(R Z5046 u12 12),Z1186,Z1186⟩,⟨Z1947,(R (R Z5988 u4 4) u68 68),Z1947,Z1947⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7341 u24 24),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z482 u12 12),Z4475,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1362,Z5316,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z6524,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,(R Z7538 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u79 Z767 79),(R Z4750 u12 12),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1489 93),Z5493,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R Z6797 u4 4) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,Z7774,Z3455,Z3455⟩⟩,⟨⟨Z1019,(R Z4910 u12 12),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5661 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z6877 u4 4) u64 64) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R Z4916 u12 12),Z1030,Z1030⟩,⟨Z1737,Z5673,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6909,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,(R Z4083 u12 12),Z284,Z284⟩,⟨Z1197,Z5076,Z1197,Z1197⟩,⟨Z1954,(R (R Z6012 u4 4) u68 68),Z1954,Z1954⟩,⟨Z2787,(R Z7400 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z489,(R (R Z4508 u62 62) u126 126),Z489,Z489⟩,⟨Z1381,Z5326,Z1381,Z1381⟩,⟨(R u44 Z2140 44),Z6592,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3082 124),(R (R Z7577 u24 24) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4756,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6803 u4 4) u68 68),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3489,Z7808,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z1095,(R Z4957 u12 12),Z1095,Z1095⟩,⟨(R u39 Z1770 39),Z5719,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),(R Z6970 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,⟨(R Z1250 u120 120),Z5104,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u39 Z1983 39),Z6224,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2841 56),(R (R Z7430 u24 24) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z508,Z4570,Z508,Z508⟩,⟨Z1413,Z5376,Z1413,Z1413⟩,⟨Z2187,(R (R (R Z6719 u4 4) u24 24) u68 68),Z2187,Z2187⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7648 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z897,Z4800,Z897,Z897⟩,⟨Z1553,Z5550,Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R (R (R Z6820 u4 4) u24 24) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1135,(R Z4984 u12 12),Z1135,Z1135⟩,⟨(R u44 Z1829 44),(R (R Z5777 u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2615 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z368,Z4292,Z368,Z368⟩,⟨Z1309,Z5132,Z1309,Z1309⟩,⟨(R u39 Z2037 39),Z6352,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2956,(R Z7453 u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4668 u62 62) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1449 124),Z5436,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2238 u108 108),(R (R Z6758 u4 4) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3261,(R (R Z7684 u24 24) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z933,Z4837,Z933,Z933⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5596 u62 62) u126 126),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2469,(R (R Z6839 u4 4) u68 68),Z2469,Z2469⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4023,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),(R Z5011 u12 12),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5862 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z7247 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4414 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5164,Z1348,Z1348⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6460 u24 24),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z3020 u60 60),(R Z7489 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z682,(R Z4735 u12 12),Z682,Z682⟩,⟨(R u29 Z1474 29),Z5464,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),(R (R (R Z6784 u4 4) u68 68) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3375,(R Z7729 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z984,Z4875,Z984,Z984⟩,⟨(R Z1655 u80 80),Z5632,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z6858 u4 4) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u68 68),(R Z4939 u12 12),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1752,Z5687,Z1752,Z1752⟩,⟨(R u49 Z2530 49),(R (R Z6934 u24 24) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,(R Z4095 u12 12),Z288,Z288⟩,⟨Z1228,Z5083,Z1228,Z1228⟩,⟨Z1962,(R (R (R Z6025 u4 4) u64 64) u68 68),Z1962,Z1962⟩,⟨(R u56 Z2796 56),(R Z7409 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z496,Z4530,Z496,Z496⟩,⟨Z1394,Z5345,Z1394,Z1394⟩,⟨Z2156,Z6615,Z2156,Z2156⟩,⟨(R u124 Z3089 124),Z7606,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z793,Z4761,Z793,Z793⟩,⟨(R u29 Z1502 29),Z5527,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R Z6807 u4 4) u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3496,(R Z7816 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4964 u12 12) u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1800,(R (R Z5736 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R Z6991 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z319 39),Z4167,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1254,(R (R Z5113 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u39 Z1998 39),Z6252,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7434 u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z512,Z4587,Z512,Z512⟩,⟨Z1424,Z5397,Z1424,Z1424⟩,⟨(R u44 Z2197 44),(R (R Z6727 u4 4) u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3211,(R Z7658 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z908,Z4812,Z908,Z908⟩,⟨(R u29 Z1564 29),Z5558,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6825 u4 4) u24 24) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,(R Z4991 u12 12),Z1143,Z1143⟩,⟨Z1847,Z5796,Z1847,Z1847⟩,⟨Z2628,(R Z7189 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4312,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1327,Z5138,Z1327,Z1327⟩,⟨(R u56 Z2042 56),Z6388,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7463 u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z562,(R (R Z4687 u62 62) u126 126),Z562,Z562⟩,⟨Z1453,Z5443,Z1453,Z1453⟩,⟨(R u44 Z2244 44),(R (R Z6765 u4 4) u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3300,Z7689,Z3300,Z3300⟩⟩,⟨⟨Z943,Z4848,Z943,Z943⟩,⟨(R (R Z1628 u24 24) u64 64),Z5602,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6844 u4 4) u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3616⟩⟩,⟨⟨⟨Z262,(R (R Z4042 u62 62) u126 126),Z262,Z262⟩,⟨Z1178,(R Z5022 u12 12),Z1178,Z1178⟩,⟨Z1924,(R (R Z5960 u4 4) u68 68),Z1924,Z1924⟩,⟨Z2734,(R Z7293 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5177,Z1354,Z1354⟩,⟨Z2083,(R Z6477 u24 24),Z2083,Z2083⟩,⟨(R u124 Z3029 124),(R Z7508 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z696,(R Z4739 u12 12),Z696,Z696⟩,⟨(R u29 Z1480 29),Z5475,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2310 45),(R (R (R Z6790 u4 4) u68 68) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,Z7744,Z3395,Z3395⟩⟩,⟨⟨Z989,(R (R Z4896 u62 62) u126 126),Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5642,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6870 u4 4) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R Z4945 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5697,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6938 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,(R (R (R Z4114 u12 12) u62 62) u126 126),Z292,Z292⟩,⟨Z1233,Z5090,Z1233,Z1233⟩,⟨Z1967,Z6060,Z1967,Z1967⟩,⟨Z2828,(R Z7415 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z500,(R (R Z4547 u62 62) u126 126),Z500,Z500⟩,⟨Z1403,(R (R Z5361 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2179,Z6676,Z2179,Z2179⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7634 u24 24),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4784,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5533,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R (R Z6812 u4 4) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),(R Z4970 u12 12),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1814 u103 103),Z5742,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z7027,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4182 u62 62) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1281 93),Z5118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2002 39),(R Z6305 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2921 113),(R Z7440 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,(R (R Z4614 u62 62) u126 126),Z542,Z542⟩,⟨Z1441,(R (R Z5410 u62 62) u126 126),Z1441,Z1441⟩,⟨Z2209,(R (R Z6743 u4 4) u68 68),Z2209,Z2209⟩,⟨(R Z3235 u64 64),(R Z7663 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z923,Z4817,Z923,Z923⟩,⟨(R u93 Z1581 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6829 u4 4) u68 68),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R (R (R Z5000 u12 12) u62 62) u126 126),Z1147,Z1147⟩,⟨(R (R Z1866 u68 68) u108 108),Z5806,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u124 Z2663 124),(R Z7194 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z395,Z4326,Z395,Z395⟩,⟨Z1335,(R (R Z5146 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u56 Z2047 56),(R Z6404 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2987 124),(R Z7475 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4702 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1457 124),(R (R Z5452 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R Z6773 u4 4) u68 68),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z3324,Z7706,Z3324,Z3324⟩⟩,⟨⟨Z967,Z4858,Z967,Z967⟩,⟨(R (R Z1632 u24 24) u64 64),Z5611,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6848 u4 4) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩⟩,⟨⟨⟨Z270,(R Z4050 u12 12),Z270,Z270⟩,⟨Z1182,(R Z5037 u12 12),Z1182,Z1182⟩,⟨Z1943,(R (R Z5980 u4 4) u68 68),Z1943,Z1943⟩,⟨(R Z2759 u62 62),(R Z7332 u24 24),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z465,(R (R Z4464 u62 62) u126 126),Z465,Z465⟩,⟨Z1358,(R (R Z5192 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6500,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),Z7517,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4744 u12 12),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),Z5488,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z6794 u4 4) u24 24) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,Z7770,Z3427,Z3427⟩⟩,⟨⟨Z1004,(R Z4907 u12 12),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5654,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6874 u4 4) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z4951 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z5710,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z6947 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z4126,Z296,Z296⟩,⟨Z1241,Z5096,Z1241,Z1241⟩,⟨Z1973,(R Z6168 u64 64),Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7423 u24 24) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z504,Z4555,Z504,Z504⟩,⟨Z1409,Z5368,Z1409,Z1409⟩,⟨(R Z2183 u108 108),(R Z6700 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7642 u24 24) u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4790,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),(R (R Z6816 u4 4) u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3531⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3850,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1128,(R Z4978 u12 12),Z1128,Z1128⟩,⟨(R u44 Z1820 44),Z5754,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2605 113),(R (R Z7070 u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4268,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1293 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2032 39),(R Z6333 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2934 113),(R Z7445 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4651,Z546,Z546⟩,⟨Z1445,Z5424,Z1445,Z1445⟩,⟨Z2232,(R (R (R Z6752 u4 4) u24 24) u68 68),Z2232,Z2232⟩,⟨Z3246,(R Z7674 u24 24),Z3246,Z3246⟩⟩,⟨⟨Z928,Z4826,Z928,Z928⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5586 u62 62) u126 126),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2435,(R (R Z6834 u4 4) u68 68),Z2435,Z2435⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R Z5005 u12 12),Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u108 108),Z5842,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2677 u120 120),(R Z7215 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z4363 u62 62) u126 126),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1343,Z5158,Z1343,Z1343⟩,⟨Z2069,(R Z6448 u64 64),Z2069,Z2069⟩,⟨Z2999,(R Z7484 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4730 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5458,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z6780 u4 4) u68 68) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R Z7711 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z971,Z4867,Z971,Z971⟩,⟨Z1647,Z5618,Z1647,Z1647⟩,⟨(R u49 Z2499 49),(R (R Z6853 u4 4) u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3639⟩⟩,⟨⟨⟨Z277,(R Z4070 u12 12),Z277,Z277⟩,⟨Z1190,(R (R (R Z5049 u12 12) u62 62) u126 126),Z1190,Z1190⟩,⟨Z1948,(R (R Z5992 u4 4) u68 68),Z1948,Z1948⟩,⟨(R (R Z2782 u120 120) u126 126),Z7344,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4488,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1365,Z5318,Z1365,Z1365⟩,⟨Z2133,Z6528,Z2133,Z2133⟩,⟨Z3044,(R Z7560 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u79 Z768 79),Z4752,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R (R Z6798 u4 4) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7775 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z1020,(R Z4911 u12 12),Z1020,Z1020⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R (R Z6880 u4 4) u64 64) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1033,(R (R (R Z4919 u12 12) u62 62) u126 126),Z1033,Z1033⟩,⟨Z1749,Z5674,Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R Z6931 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,(R Z4086 u12 12),Z285,Z285⟩,⟨Z1198,Z5077,Z1198,Z1198⟩,⟨Z1956,(R (R Z6016 u4 4) u68 68),Z1956,Z1956⟩,⟨(R u56 Z2789 56),(R Z7402 u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z491,Z4516,Z491,Z491⟩,⟨Z1382,Z5335,Z1382,Z1382⟩,⟨(R u44 Z2150 44),(R Z6599 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3083 124),Z7580,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4757,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5521,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2329,(R (R Z6804 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3491,(R Z7811 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,(R Z4959 u12 12),Z1102,Z1102⟩,⟨(R u39 Z1783 39),(R (R Z5723 u62 62) u126 126),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2574,(R Z6971 u24 24),Z2574,Z2574⟩⟩,⟨⟨(R u39 Z307 39),Z4155,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1251 u120 120),Z5106,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z1984 39),Z6228,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2843 56),(R (R Z7431 u24 24) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z509,(R (R Z4582 u62 62) u126 126),Z509,Z509⟩,⟨Z1414,(R (R Z5380 u62 62) u126 126),Z1414,Z1414⟩,⟨(R Z2188 u108 108),(R (R Z6720 u4 4) u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7652 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z905,Z4802,Z905,Z905⟩,⟨(R u29 Z1554 29),Z5552,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z6821 u4 4) u24 24) u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1136,(R Z4985 u12 12),Z1136,Z1136⟩,⟨(R u44 Z1832 44),Z5778,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R Z7114 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4294,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1321,Z5133,Z1321,Z1321⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6356 u24 24),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7459 u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u79 Z555 79),Z4672,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1450,Z5437,Z1450,Z1450⟩,⟨(R Z2239 u108 108),(R (R Z6759 u4 4) u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3263,(R Z7685 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z934,Z4838,Z934,Z934⟩,⟨Z1606,Z5597,Z1606,Z1606⟩,⟨Z2475,(R (R Z6840 u4 4) u68 68),Z2475,Z2475⟩,Z3613⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4024,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1173 u24 24),(R Z5014 u12 12),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5868 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7260,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4415 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5172,Z1350,Z1350⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6464 u24 24),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3023 u60 60),(R Z7501 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z692,(R Z4736 u12 12),Z692,Z692⟩,⟨(R u29 Z1475 29),Z5466,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z6785 u4 4) u68 68) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3386,(R Z7731 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z985,(R (R Z4887 u62 62) u126 126),Z985,Z985⟩,⟨(R Z1656 u80 80),(R (R Z5636 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z6860 u4 4) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u68 68),(R Z4940 u12 12),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1753,(R (R Z5691 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z6935 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,(R Z4096 u12 12),Z289,Z289⟩,⟨Z1229,(R (R Z5086 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1963,(R (R (R Z6027 u4 4) u64 64) u68 68),Z1963,Z1963⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7410 u64 64) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z497,Z4534,Z497,Z497⟩,⟨Z1396,(R (R Z5350 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2170,Z6616,Z2170,Z2170⟩,⟨(R u124 Z3091 124),Z7608,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z797,Z4763,Z797,Z797⟩,⟨(R u29 Z1503 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R (R Z6808 u4 4) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,(R Z7817 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R Z4965 u12 12),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1811,Z5737,Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z7011,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u15 15),Z4168,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1255 29),Z5114,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),Z6276,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7436 u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4595,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5401 u62 62) u126 126),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u44 Z2198 44),(R (R Z6728 u4 4) u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3232 u64 64),(R (R Z7659 u24 24) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z920,Z4813,Z920,Z920⟩,⟨(R u29 Z1566 29),Z5566,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z6826 u4 4) u24 24) u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,(R Z4995 u12 12),Z1144,Z1144⟩,⟨Z1850,(R (R Z5800 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R (R Z7190 u24 24) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z382,Z4314,Z382,Z382⟩,⟨Z1328,Z5139,Z1328,Z1328⟩,⟨(R u56 Z2044 56),Z6392,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2975 124),(R Z7464 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z594,(R (R Z4688 u62 62) u126 126),Z594,Z594⟩,⟨(R u124 Z1454 124),Z5447,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u44 Z2247 44),(R (R Z6766 u4 4) u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3309 124),Z7693,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z953,Z4849,Z953,Z953⟩,⟨(R Z1629 u64 64),Z5603,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2485 u80 80),(R (R Z6845 u4 4) u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3617⟩⟩,⟨⟨⟨Z263,(R (R Z4043 u62 62) u126 126),Z263,Z263⟩,⟨Z1179,(R Z5023 u12 12),Z1179,Z1179⟩,⟨Z1936,(R (R Z5964 u4 4) u68 68),Z1936,Z1936⟩,⟨(R u56 Z2738 56),(R Z7298 u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4448,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R (R Z5181 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R Z6479 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),(R Z7510 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z714,(R Z4740 u12 12),Z714,Z714⟩,⟨(R u29 Z1481 29),Z5476,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z6791 u4 4) u68 68) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3399,(R Z7747 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z991,(R (R Z4903 u62 62) u126 126),Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5645 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6871 u4 4) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),(R Z4946 u12 12),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1757,(R (R Z5700 u62 62) u126 126),Z1757,Z1757⟩,⟨(R u113 Z2551 113),(R Z6941 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,(R (R (R Z4115 u12 12) u62 62) u126 126),Z293,Z293⟩,⟨Z1235,Z5091,Z1235,Z1235⟩,⟨Z1969,(R Z6099 u64 64),Z1969,Z1969⟩,⟨Z2831,(R Z7419 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z501,(R (R Z4548 u62 62) u126 126),Z501,Z501⟩,⟨Z1406,Z5364,Z1406,Z1406⟩,⟨Z2180,Z6680,Z2180,Z2180⟩,⟨(R u124 Z3100 124),(R Z7635 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4786,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5535,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R (R Z6813 u4 4) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,(R Z4973 u12 12),Z1122,Z1122⟩,⟨Z1815,(R (R Z5745 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R Z7035 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,(R (R Z4183 u62 62) u126 126),Z332,Z332⟩,⟨(R u93 Z1286 93),Z5120,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2003 39),(R Z6307 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2927 113),(R Z7441 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4615 u62 62) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1442,Z5411,Z1442,Z1442⟩,⟨Z2215,(R (R Z6744 u4 4) u68 68),Z2215,Z2215⟩,⟨Z3237,(R Z7665 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z924,Z4819,Z924,Z924⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5576,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2420 109),(R (R Z6830 u4 4) u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3577⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1148,(R Z5001 u12 12),Z1148,Z1148⟩,⟨(R Z1867 u68 68),(R (R Z5809 u62 62) u126 126),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u124 Z2668 124),(R Z7196 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4346,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1336,Z5147,Z1336,Z1336⟩,⟨(R u56 Z2049 56),Z6408,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z2988 124),(R (R Z7478 u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4703 u62 62) u126 126),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u124 Z1458 124),Z5453,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R Z6774 u4 4) u68 68),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3325,Z7707,Z3325,Z3325⟩⟩,⟨⟨Z968,Z4859,Z968,Z968⟩,⟨Z1641,Z5612,Z1641,Z1641⟩,⟨(R u49 Z2492 49),(R (R Z6850 u4 4) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3633⟩⟩,⟨⟨⟨Z272,(R Z4052 u12 12),Z272,Z272⟩,⟨Z1183,(R (R (R Z5040 u12 12) u62 62) u126 126),Z1183,Z1183⟩,⟨Z1945,(R (R (R Z5983 u4 4) u24 24) u68 68),Z1945,Z1945⟩,⟨Z2770,(R Z7334 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z476,Z4470,Z476,Z476⟩,⟨Z1359,Z5313,Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z6516,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z7519,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4746 u12 12),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),Z5489,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R (R Z6795 u4 4) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7771,Z3451,Z3451⟩⟩,⟨⟨Z1016,(R Z4908 u12 12),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5656,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6875 u4 4) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R Z4954 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5711,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6948,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z297,Z4134,Z297,Z297⟩,⟨Z1244,(R (R Z5100 u62 62) u126 126),Z1244,Z1244⟩,⟨Z1974,Z6180,Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7424 u24 24) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z505,Z4563,Z505,Z505⟩,⟨Z1410,(R (R Z5371 u62 62) u126 126),Z1410,Z1410⟩,⟨(R Z2184 u108 108),Z6704,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7643 u24 24),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z883,Z4792,Z883,Z883⟩,⟨(R u93 Z1532 93),Z5541,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z6817 u4 4) u64 64) u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3534⟩⟩,⟨⟨⟨Z88,Z3852,Z88,Z88⟩,⟨Z1132,(R Z4979 u12 12),Z1132,Z1132⟩,⟨Z1821,(R (R Z5759 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z7071 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4270,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1299 93),Z5126,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6336 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2939 113),(R Z7448 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,Z4652,Z547,Z547⟩,⟨(R u124 Z1446 124),(R (R Z5429 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,(R (R Z6753 u4 4) u68 68),Z2235,Z2235⟩,⟨Z3258,(R (R Z7677 u24 24) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z930,Z4827,Z930,Z930⟩,⟨(R u93 Z1592 93),Z5588,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u44 Z2448 44),(R (R Z6835 u4 4) u68 68),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),(R Z5006 u12 12),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,(R (R Z5845 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u49 Z2688 49),Z7217,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z4364 u62 62) u126 126),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1344,Z5159,Z1344,Z1344⟩,⟨Z2071,(R Z6449 u24 24),Z2071,Z2071⟩,⟨Z3015,(R (R Z7485 u64 64) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4731 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),Z5459,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),(R (R (R (R Z6781 u4 4) u24 24) u68 68) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3335,Z7723,Z3335,Z3335⟩⟩,⟨⟨Z979,Z4869,Z979,Z979⟩,⟨Z1650,Z5619,Z1650,Z1650⟩,⟨(R u49 Z2505 49),(R (R Z6854 u4 4) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3642⟩⟩,⟨⟨⟨Z281,(R Z4074 u12 12),Z281,Z281⟩,⟨Z1193,(R (R (R Z5056 u12 12) u62 62) u126 126),Z1193,Z1193⟩,⟨Z1950,(R (R Z5996 u4 4) u68 68),Z1950,Z1950⟩,⟨(R (R Z2784 u120 120) u126 126),Z7349,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z485 u12 12),Z4492,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1368,Z5320,Z1368,Z1368⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,⟨Z3051,(R Z7567 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4753,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R (R Z6800 u4 4) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z7787,Z3458,Z3458⟩⟩,⟨⟨Z1022,(R Z4912 u12 12),Z1022,Z1022⟩,⟨Z1723,Z5666,Z1723,Z1723⟩,⟨Z2522,(R (R Z6881 u4 4) u68 68),Z2522,Z2522⟩,Z3730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34361 ok34361)
