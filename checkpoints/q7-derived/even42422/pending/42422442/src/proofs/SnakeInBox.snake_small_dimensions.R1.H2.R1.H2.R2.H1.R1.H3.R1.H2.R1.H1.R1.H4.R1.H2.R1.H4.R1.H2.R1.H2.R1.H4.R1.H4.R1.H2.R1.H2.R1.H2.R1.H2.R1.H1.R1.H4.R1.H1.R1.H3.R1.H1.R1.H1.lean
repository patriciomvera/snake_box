import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7969885242734605287460) (lf 57349)) (node (lf 88255274414894044026257412) (lf 10201727000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878649893058) (lf 12885590080) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549))) (node (node (lf 13355835527) (lf 3408225) (lf 1107986671322202160) (lf 13355835527)) (node (lf 1433647) (lf 918817891967811608) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1130531059214909452) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 1062926485121794060) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956875) (lf 1597584) (lf 8781695115361749106744) (lf 9731956875)) (node (lf 134702322458773) (lf 918833285130780702) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1130512369261789222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615604) (lf 747678907372978196) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910037) (lf 1144013272338382900) (lf 1071984262045827152) (lf 1677910037)) (node (lf 1548459) (lf 9371765740242601426990) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130534363923857512) (lf 2056395) (lf 2056395)) (node (lf 141304291655872) (lf 9076680872263355498518) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1138823) (lf 3440961) (lf 8781623046772594769956) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 900814493138354220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 117661166649416) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 9076689871766028861448) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778631) (lf 3244397) (lf 127550328799280) (lf 10268778631)) (node (lf 105015105872015) (lf 95667712540696) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097464516) (lf 1130534357884059662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584177088541540398) (lf 6789140487533087719438) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10134659219) (lf 1080971123154092056) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 117653516222494) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 138004547862576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 8707745989688981749780) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3825410057) (lf 918844288233209928) (lf 9076861052532334362712) (lf 3825410057)) (node (lf 1548469) (lf 7084369478396991160372) (lf 1548469) (lf 1548469)) (node (lf 1843423) (lf 140754334679156) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 9003074039953478221846) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 1098969576328527910) (lf 2483134469)) (node (lf 15637880969) (lf 1080963975791640630) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745221) (lf 17046683732) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1153049057083326472) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3539321) (lf 140753326932016) (lf 9597722763)) (node (lf 1369155863667154990) (lf 7379562404179991855128) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130856783495310) (lf 1130493676490096662) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946225) (lf 828740402130911246) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147925139) (lf 123156241842206) (lf 8707908145663846449220) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 1130512371275055172) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 7231862349700968775702) (lf 7852597305) (lf 7852597305))) (node (node (lf 972861642219094152) (lf 13691805772) (lf 9076897093423981297774) (lf 972861642219094152)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652184) (lf 675614716265152520) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359007) (lf 1153012775078117412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 972868784883367974) (lf 1006706695)) (node (lf 26941055082509) (lf 117657408553044) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 1130511267736879112) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 7969732107153134878732) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940485) (lf 94568939913260) (lf 7969885253729721565240) (lf 9731940485)) (node (lf 64325255864357) (lf 10201235480) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 1130494776941264932) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507124990184) (lf 9076861011850404134926) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84023517546404981246148614) (lf 11544059948) (lf 8707836089169320017990) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 109962706092076) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866572952) (lf 1130538759688732742) (lf 123159866572952) (lf 123159866572952)) (node (lf 14093884496544365527102) (lf 1062931982679670806) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6510092319) (lf 1144046255204073539) (lf 6510092319) (lf 6510092319)) (node (lf 614467) (lf 12214501430) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 828737101985349640) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 8560118002699601379364) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548869) (lf 3522871) (lf 9002902910864219226148) (lf 548869)) (node (lf 12148056197) (lf 105562780467230) (lf 12148056197) (lf 12148056197)) (node (lf 1026932878448541828) (lf 123158187999296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 8560172030501967134728) (lf 16443580645) (lf 16443580645))) (node (node (lf 7305658333200028598407) (lf 3539297) (lf 972885277557686320) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 10200793112) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 1130538755796418572) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 8707836057283482812428) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745222795) (lf 107212584501272) (lf 8781713129760258621496) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 1008906378532012062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415315) (lf 1130533259983028262) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443539636) (lf 81369229557780) (lf 16443539636) (lf 16443539636))) (node (node (lf 1677910025) (lf 963877534855512118) (lf 1071986461069115472) (lf 1677910025)) (node (lf 2056383) (lf 105564793733166) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1130534364192292972) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 9076689879462610255894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8707908128071660404772) (lf 1204363)) (node (lf 15503515783) (lf 11543904300) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1062924286098538504) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499205) (lf 3244399) (lf 135247849717808) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 810731501447970840) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097415308) (lf 1130485979774369812) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 7969732108252646506510) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 1144021517937393688) (lf 1044942872669454404) (lf 14161207443)) (node (lf 101717107859607) (lf 1080981565829988382) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 138005219033136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365750) (lf 1044916484390387732) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 84628054252196339615170568) (lf 1008916278633300040) (lf 8781713156148537688168) (lf 84628054252196339615170568)) (node (lf 4362592303) (lf 100067638165556) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 666607514862911496) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 1153055655092715542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 7969822193439333613606) (lf 4630814725)) (node (lf 127555698213000) (lf 105562780631104) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852041) (lf 139652339056726) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 1153051256106614792) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624270987) (lf 3359103) (lf 140753863868464) (lf 13624270987)) (node (lf 12282405043) (lf 8855301930079440338968) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1130511268676403222) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 8707745986390446866446) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925125) (lf 139648916504606) (lf 9003074065242245660740) (lf 12147925125)) (node (lf 31339772813337) (lf 100067101294636) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1130533261996294212) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 8560027923010472411158) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 253979) (lf 117660831105108) (lf 253979) (lf 253979)) (node (lf 4362543153) (lf 7896071254737473241142) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 9002686722688942260232) (lf 827427) (lf 827427)) (node (lf 3211553) (lf 90165322580004) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1098969576328790054) (lf 1543626759)) (node (lf 59926403915789) (lf 1008923973939626070) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 1130531058946473992) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943787) (lf 882782497342357516) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 109962102702152) (lf 1044936275599687736) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 117657945423896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1130512369127571492) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 8707538824106122330132) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834823) (lf 819750794189783086) (lf 9003056051943247773766) (lf 100615582834823)) (node (lf 12416622745) (lf 9371864818334892130348) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 138004547862608) (lf 680011) (lf 680011)) (node (lf 141304358887647) (lf 7231952421693516349462) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1297089473536049176) (lf 83572547633176) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1663171) (lf 9371909859828724056118) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 972852292208689160) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 9076626836764408348708) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 1044925280483409956) (lf 286739)) (node (lf 125906229502117) (lf 117657408552990) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 8855355999663247949896) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 9076680864566774104072) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143286557491204) (lf 3309923) (lf 1098986069003108400) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 774702704428941336) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 137998239137806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 6051198666989325418510) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 864780748853870616) (lf 9076897063737167347768) (lf 79724123619464)) (node (lf 31339772796951) (lf 918839882200645662) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 140754334040102) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 1071938082557001748) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346057) (lf 900827140743299136) (lf 1099009158747635792) (lf 48929945346057)) (node (lf 1126004373065187498) (lf 109962840309806) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810637) (lf 1108015258960576620) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 1098960780235767830) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1153049058962374692) (lf 1597587)) (node (lf 11208532105) (lf 918829991159496750) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 117661435084876) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 140746615816200) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 3457393) (lf 140751984590896) (lf 110511187435657)) (node (lf 8781505959233624260750) (lf 98966247473176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845511) (lf 1130511268542185492) (lf 16040845511) (lf 16040845511)) (node (lf 140203773485231) (lf 9076536752677232869390) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 98966985670686) (lf 1107993268392165444) (lf 46732801155093)) (node (lf 135801968418983) (lf 1144037459110920222) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 138001057972280) (lf 5973401685) (lf 5973401685)) (node (lf 9372058511608756486326) (lf 1107966880113098772) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094462601) (lf 1144024264971190339) (lf 1153055660595642472) (lf 101715094462601)) (node (lf 4228309023) (lf 8855337974269622157364) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 666607517010395144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 7231871364596804927524) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 882796791798988838) (lf 13221568645)) (node (lf 11611234443) (lf 918844284810657864) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 1130480481410842632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145191) (lf 6051207673089068548108) (lf 16175145191) (lf 16175145191))) (node (node (lf 1207006482449645572) (lf 3473791) (lf 7969876246530466807864) (lf 1207006482449645572)) (node (lf 16308953267) (lf 8265042148516679974936) (lf 16308953267) (lf 16308953267)) (node (lf 1513271052884082760) (lf 1130531059885998102) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312605488510992432) (lf 8707754993589701623822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 30238650343447) (lf 819749701120606252) (lf 972886377069412422) (lf 30238650343447)) (node (lf 4362543157) (lf 8855301941074556616748) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 1130538759554515012) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 7305658333195195957270) (lf 1040507) (lf 1040507))) (node (node (lf 14765162636) (lf 1597524) (lf 14765162636) (lf 14765162636)) (node (lf 106115624304824) (lf 7896107283534492270646) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 7305649318299359805448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 1071946878650023972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 1153051258119880742) (lf 4764917767)) (node (lf 130303739125925) (lf 16107307120) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1130538755527983112) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 828739302619283468) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7527046280383705464964) (lf 13087408212) (lf 1107986671322398776) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 139648178307096) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 1130533259848810532) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 738671705970737172) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 1080959579020197934) (lf 1153051260267364422) (lf 118209782145159)) (node (lf 1007677) (lf 139649520484396) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 17181925456) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 8781478923887937257494) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 819738704729260056) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 9372026953419035902006) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1098953083654111240) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 7969876235535350530084) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1107975676206120996) (lf 1138821)) (node (lf 10846928735012479320070) (lf 139647641436190) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794375) (lf 1008916274136907848) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 8560181037701221892104) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188989885655097348) (lf 3228009) (lf 1044943972181000240) (lf 1188989885655097348)) (node (lf 91277957943850287122169870) (lf 7084333434206809341976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 137998239399950) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541573222) (lf 675618014800035854) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9731948680) (lf 918841536568459288) (lf 7969885260326791331908) (lf 9731948680)) (node (lf 65424633159703) (lf 1008916274136809502) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 16844980272) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 9002839851673342902292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972893717) (lf 12886237248) (lf 8707908156658962727000) (lf 5972893717)) (node (lf 12953559221) (lf 117659421818926) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1130538762373087342) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 8707908120375079010326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 828753594659766310) (lf 1409359877)) (node (lf 15637733513) (lf 12080775220) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 1008923970718318676) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1153040260990173192) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3375481) (lf 140753058463792) (lf 1138699)) (node (lf 62126769446957) (lf 7896026202248525037592) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783528134) (lf 1130534358286712852) (lf 130856783528134) (lf 130856783528134)) (node (lf 9372026984762366017710) (lf 747675608838094862) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840614172431630340) (lf 109955994902558) (lf 8781623064364780814404) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1130534360702631992) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986815065) (lf 1153051256911921172) (lf 7986815065) (lf 7986815065))) (node (node (lf 119307280490633) (lf 963882476215304259) (lf 1153052362329145452) (lf 119307280490633)) (node (lf 8523341855) (lf 112162266251316) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 6124994647185017716744) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277077) (lf 8560036937906308562980) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 891803991053746214) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 13422952520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 74770012135432) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 6789140486433576091660) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743115) (lf 89620399390744) (lf 9002893914660080746552) (lf 95117487743115)) (node (lf 31339638579237) (lf 918817892505059352) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 1098960780705824790) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 1071934784022380558) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47830836371463) (lf 918841537910636588) (lf 1098987168514834502) (lf 47830836371463)) (node (lf 106115288719541) (lf 900814489111822380) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687688) (lf 1130531063107223622) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056427) (lf 882787994900496406) (lf 2056427) (lf 2056427))) (node (node (lf 2080563215) (lf 15033983072) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922744) (lf 9371846809433940754486) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 7305658325498614562824) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 7231952429390097743908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 101160438923312) (lf 11208302727)) (node (lf 1062952877763674276) (lf 783709901133430808) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 9002893890470824935436) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215997189164187654) (lf 131952335257712) (lf 8781623057767711047736) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 1008900880973791262) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 140754334023716) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 738671708118220820) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 900827139937992756) (lf 1098997064119550032) (lf 7896026202252887867526)) (node (lf 1007667) (lf 7896026214343152943150) (lf 1007667) (lf 1007667)) (node (lf 1827019) (lf 1130537661385048152) (lf 1827019) (lf 1827019)) (node (lf 141304358772929) (lf 7969876227838769135638) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351717) (lf 83572548075544) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 828737103596027912) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 9002893903664964468772) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 8560181053094384680996) (lf 90117)) (node (lf 12148121765) (lf 94567664025630) (lf 12148121765) (lf 12148121765)) (node (lf 918844288368394372) (lf 8855401031261475225664) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517))) (node (node (lf 11208417415) (lf 3440993) (lf 140749836845104) (lf 11208417415)) (node (lf 26941189349415) (lf 83568521101336) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 1130533258238197772) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 1071933684510752780) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387271) (lf 139647641436227) (lf 9003056044246666379320) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 12080021534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 137999850012710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443654324) (lf 828743699055116308) (lf 16443654324) (lf 16443654324))) (node (node (lf 13745439023113) (lf 900819991971561526) (lf 1099005860212703312) (lf 13745439023113)) (node (lf 2056381) (lf 7379562416274619760686) (lf 2056381) (lf 2056381)) (node (lf 1126021967398977738) (lf 1130537662458789992) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1157564758318907584) (lf 891795194960723990) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1204359) (lf 3473729) (lf 9002983975657512042532) (lf 1204359)) (node (lf 12282355879) (lf 918828891647868972) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 8855446071655795523656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1153030365385375752) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004103) (lf 3309933) (lf 129749620490288) (lf 13490004103)) (node (lf 131404458746023) (lf 6715425574329711493144) (lf 131404458746023) (lf 131404458746023)) (node (lf 990904631520952460) (lf 1130537656418992142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 7231862345302922264590) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 10939990040) (lf 9076689904751377694788) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 131948912214046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 138004682096688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323383) (lf 9002893894868871446548) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972893705) (lf 109956800512067) (lf 1153051261475323992) (lf 5972893705)) (node (lf 1548461) (lf 7379517383576880857140) (lf 1548461) (lf 1548461)) (node (lf 17114603743) (lf 140754334695542) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 9076861016248450646038) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 1107976775717486630) (lf 4630618117)) (node (lf 101166211170440) (lf 12214992950) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 8781713103371979554824) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3187075) (lf 1108016358136594480) (lf 11476770955)) (node (lf 1369155863667154988) (lf 7527136356769936703512) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1071978770662473870) (lf 1130494776001740822) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 8707691943194918322190) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876933) (lf 1335326) (lf 9003056050843736145988) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 138001863278660) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 7305649325995941199894) (lf 7852466233) (lf 7852466233))) (node (node (lf 972878684850667668) (lf 1144026463994478659) (lf 1153055660998295662) (lf 972878684850667668)) (node (lf 17114325175) (lf 131953475846196) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 7969669054559328321544) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 828752495148138532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1044926379995037734) (lf 1543577607)) (node (lf 59926672416805) (lf 131951059927124) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1130512367248523272) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 8560027917512914272268) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112709673787525) (lf 94567664214060) (lf 8560181064089500958776) (lf 112709673787525)) (node (lf 64325255864341) (lf 1143997876692221976) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 137999715532836) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541484) (lf 6051207677487115059220) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84023517546408279848181766) (lf 11543273516) (lf 8781623065464292442182) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 9371846803936382615596) (lf 12416639129) (lf 12416639129)) (node (lf 761939) (lf 140754334302278) (lf 761939) (lf 761939)) (node (lf 115457101795695841518534718) (lf 1098960780235505686) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092313) (lf 17046986878) (lf 6510092313) (lf 6510092313)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 882780298319101960) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 8707691955289546227748) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3178809) (lf 9076689887159191650340) (lf 90119)) (node (lf 15369412773) (lf 109960827043870) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8707745983091911983112) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122313) (lf 3162467) (lf 1044942872669356080) (lf 1122313)) (node (lf 61027123601455) (lf 6641602569237720039448) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928820162573) (lf 1130485979371716622) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218401956012) (lf 9076861010750892507148) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11745222791) (lf 774708756306296856) (lf 9003074058645175894072) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 1080963973643681822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1130534359494672422) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 972858889278455828) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 12215148598) (lf 1099008059235991632) (lf 3825410071)) (node (lf 1466539) (lf 7527172397661583638574) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1099008059705819244) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 1044917583902015510) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3178821) (lf 8781695104366632828964) (lf 1335435)) (node (lf 100617059360903) (lf 1144008873016803372) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 9372026963314640552008) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1071931485487497224) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268778629) (lf 3285391) (lf 17180524592) (lf 10268778629)) (node (lf 1071952929991475342) (lf 7896017195049270280216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040681671) (lf 1130493676355878932) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735727) (lf 8560027918612425900046) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 945853788350218387) (lf 94568939094046) (lf 1062957271447371844) (lf 945853788350218387)) (node (lf 135802102669479) (lf 14362001438) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 17181925424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280234678) (lf 1062930883168305172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84122774184073) (lf 1080973874818842696) (lf 9076861061328427384936) (lf 84122774184073)) (node (lf 4362592287) (lf 7379562419573154644020) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 6789068426640514777096) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1153056754604359702) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 9002839861568947552294) (lf 9463472261)) (node (lf 127555698196616) (lf 1008911879311720512) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874249) (lf 131956428636256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 1153055654153191432) (lf 7584161865) (lf 7584161865))) (node (node (lf 909820592747806859) (lf 3383707) (lf 140753998102576) (lf 909820592747806859)) (node (lf 12148170899) (lf 105563317338136) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1130512368188047382) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 8781532962685419290638) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 810731505810817156) (lf 139651063988254) (lf 9076861041537218084932) (lf 810731505810817156)) (node (lf 3825655861) (lf 7527136367765052981292) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 1130534361507938372) (lf 6510288921) (lf 6510288921)) (node (lf 13872483031964266987576) (lf 8781388851895389683734) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 12684796045) (lf 131948912214083) (lf 12684796045) (lf 12684796045)) (node (lf 11806208975238779568176) (lf 8265006136212335362102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 9076473698983914684424) (lf 876647) (lf 876647)) (node (lf 3244321) (lf 972867685371478052) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 140748629082150) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 1080981567977685078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044945627757707400) (lf 1130533257969762312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 891789696731316236) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988677) (lf 112159850332195) (lf 1062950674377605176) (lf 11610988677)) (node (lf 93091568007182266614972436) (lf 123155503644696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400632900) (lf 137999715794980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 9002686729286012026900) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 864786796906020910) (lf 1153049061244076102) (lf 118207768879239)) (node (lf 12953526425) (lf 11543412780) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 138004682096720) (lf 679963) (lf 679963)) (node (lf 141304358887615) (lf 828744800177422358) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 158336117375000) (lf 774702708455473176) (lf 158336117375000) (lf 158336117375000)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1044909887320358920) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 1153022670682914852) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 1062939679261327396) (lf 548883)) (node (lf 125906229436549) (lf 123154966773790) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 112163608428616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1153029265873731592) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989884648439812) (lf 3342691) (lf 140750642249776) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 94568200896536) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1130504671069667342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574827) (lf 6051207674188580175886) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 79724123619464) (lf 878307490654584856) (lf 1153055657374416952) (lf 79724123619464)) (node (lf 31339772698647) (lf 963875879145439262) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 138001057775664) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 828743700665794580) (lf 8523800663) (lf 8523800663))) (node (node (lf 48932092846103) (lf 105558753960000) (lf 1108016358136594512) (lf 48932092846103)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1130538762238869612) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 1107967979624726550) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 9076861023945032040484) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 1080959577745129518) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 123158993305676) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 8560262102494514708488) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490069641) (lf 3482023) (lf 1062977062656868400) (lf 13490069641)) (node (lf 35737416622125) (lf 9371756720948718764056) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 1130512368053829652) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 1153011674090078222) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801122309) (lf 100066497314846) (lf 140750642348100) (lf 46732801122309)) (node (lf 105015642742935) (lf 16107044894) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 1130522266074546232) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913385) (lf 8707908119275567382548) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280507017) (lf 1144024269602144328) (lf 1153056760107286632) (lf 119307280507017)) (node (lf 8523341879) (lf 109963242962996) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490649) (lf 7969660047360073564168) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 7969876236634862157862) (lf 10000375941)) (node (lf 15772000427) (lf 963880281084444744) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 1130485978969063432) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 7231799293808627335180) (lf 15638257865) (lf 15638257865))) (node (node (lf 1207006484530044938) (lf 3506559) (lf 8560172056890246201400) (lf 1207006484530044938)) (node (lf 16308920467) (lf 8855337958876459368472) (lf 16308920467) (lf 16308920467)) (node (lf 1513271053890756684) (lf 1062931983686795286) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13577312605488510795824) (lf 972855590743834638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47830836387863) (lf 864785697394393132) (lf 1044943972181082182) (lf 47830836387863)) (node (lf 3825639449) (lf 105564659515436) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 140754334285892) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007723) (lf 747680006884605974) (lf 1007723) (lf 1007723))) (node (node (lf 14765490324) (lf 139646433132611) (lf 14765490324) (lf 14765490324)) (node (lf 1153027620231151800) (lf 8265042165009354391606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 738665111048454152) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1098968476816900132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 9076897053841562697766) (lf 4765048839)) (node (lf 130304812884133) (lf 1144046256412147824) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 140754333794312) (lf 7181279307) (lf 7181279307)) (node (lf 62129722712109) (lf 8707691942095406694412) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 117660831580246) (lf 140749837041720) (lf 1171471)) (node (lf 99517816152213) (lf 810742494416699422) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 1130534359360454692) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 6789140490831622602772) (lf 16577880275) (lf 16577880275))) (node (node (lf 819738705199775878) (lf 11678277678) (lf 1044953867785797712) (lf 819738705199775878)) (node (lf 516147) (lf 98967723868206) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130531064315183192) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 9076626829067826954262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368227) (lf 864774701003046936) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 139650191573046) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 140746615554056) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 8560172045895129923620) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 140748494864420) (lf 1204357)) (node (lf 10847144912193109418018) (lf 783720902826508332) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512007) (lf 13422461000) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 8707754990291166740488) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84122371432583) (lf 3309929) (lf 1062958370958917680) (lf 84122371432583)) (node (lf 96218744414351) (lf 7379481339386699038744) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 1130522263255973902) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 9076473702282449567758) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9731932296) (lf 963877532842246168) (lf 8560181070686570725444) (lf 9731932296)) (node (lf 93694038668630720082395158) (lf 13422362654) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 138003205521456) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 7305793440084505690132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759285257) (lf 12885450816) (lf 9003056061838852423768) (lf 31337759285257)) (node (lf 12953559213) (lf 123156980039726) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 140754334629998) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 9076843001849941131286) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 882796790993518630) (lf 2483101701)) (node (lf 12416491657) (lf 864791193677463606) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 14362001492) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3408249) (lf 1071986461069115440) (lf 1006739467)) (node (lf 1369129474381430828) (lf 8264961083723387158552) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122059348295822) (lf 1098959681194197012) (lf 122059348295822) (lf 122059348295822)) (node (lf 1974385) (lf 9076545759876487626766) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 10939432990) (lf 9002983993249698086980) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 8855220876281263800364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 1130537659237564472) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 6125057705276382412822) (lf 7986815033) (lf 7986815033))) (node (node (lf 119309428007061) (lf 1080976073842098252) (lf 9076897092324469669996) (lf 119309428007061)) (node (lf 12953575607) (lf 9371864822732938641460) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 675614714117668872) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162391) (lf 8781397866791225835556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 7969885243834116915238) (lf 13221666949)) (node (lf 1417261) (lf 1144024266179592264) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 74775045472264) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175145161) (lf 7231862344203410636812) (lf 16175145161) (lf 16175145161))) (node (node (lf 112709673787531) (lf 107212585435160) (lf 9076680890955053170744) (lf 112709673787531)) (node (lf 29140480991253) (lf 112160387203096) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 1130537656955863062) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 1098956382189256718) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832447049751) (lf 963864889196724268) (lf 1107994367903793222) (lf 47832447049751)) (node (lf 12416639157) (lf 7896107278036934131756) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687640) (lf 1130533262130511942) (lf 123159866687640) (lf 123159866687640)) (node (lf 2089087) (lf 891795194289455126) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 16107462768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441906360) (lf 112162400469046) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876131) (lf 747672310303211528) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 7305739405685070168100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 972878680487821360) (lf 13355786375)) (node (lf 1062944631225090188) (lf 819738698689265688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 8707754992490189996044) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1215997190170861578) (lf 131954482741360) (lf 9002983986652628320312) (lf 1215997190170861578)) (node (lf 134702591025301) (lf 11543085086) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 137999849750566) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679253) (lf 7969732111551181389844) (lf 7852679253) (lf 7852679253))) (node (node (lf 963870386017198214) (lf 12080930868) (lf 1108004263508508752) (lf 963870386017198214)) (node (lf 94905178124558540946620442) (lf 8264961095818015064110) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 1130538760896692312) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 8560172038198548529174) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10773348927599370608674) (lf 963853892805378072) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943859833552900) (lf 9371846814931498893376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 7969822176946659196936) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 9076680879959936892964) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8707755005684329529380) (lf 155653)) (node (lf 11611185285) (lf 95667175669790) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 117660629778496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 882780299124572168) (lf 6778560549) (lf 6778560549))) (node (node (lf 13355901063) (lf 3490145) (lf 891820483057057840) (lf 13355901063)) (node (lf 61026184060971) (lf 963853888912605208) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162635) (lf 1130534357749841932) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994218402152652) (lf 1098955282677628940) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 139651064135806) (lf 9076843020541638803512) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 864791188308672542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1130522264866586662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706416615604) (lf 882786895388868628) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759301653) (lf 900819985864613942) (lf 1108013059601662032) (lf 31337759301653)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130538761970434152) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 8560181045397803286550) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1335431) (lf 3506497) (lf 9076770951952484466724) (lf 1335431)) (node (lf 15503581351) (lf 94567664353324) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 972852292208951304) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 3342701) (lf 130849266335792) (lf 84122371432581)) (node (lf 131403384938639) (lf 7084360455804573614104) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 1130538755930636302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 7305649321597894688782) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 10201096216) (lf 1153030369411907652) (lf 14161191059)) (node (lf 101717107957911) (lf 688158) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 134148673929264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 891794095449096212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155865) (lf 109964249694280) (lf 9076897081329353392216) (lf 5973155865)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 639585919246123016) (lf 1827031) (lf 1827031)) (node (lf 3522827) (lf 9076870023447705403414) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 7231952430489609371686) (lf 2483200005)) (node (lf 127555698213028) (lf 1144014370574942262) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729259970569) (lf 131955757547606) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 9003074032256896827400) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3219847) (lf 140753461166128) (lf 13624254603)) (node (lf 1466419) (lf 864774696976515096) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 137998776008726) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 9076626824669780443150) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147957909) (lf 548894) (lf 9076843027138708570180) (lf 12147957909)) (node (lf 1515577) (lf 7379517379178834346028) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 1130522266879852612) (lf 48933972287513) (lf 48933972287513)) (node (lf 7047159865) (lf 738672807629848598) (lf 7047159865) (lf 7047159865))) (node (node (lf 972878684850667656) (lf 1144026468625399884) (lf 1153056760912593012) (lf 972878684850667656)) (node (lf 17114325167) (lf 139650057355316) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 8707538817509052563464) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 882795691481890852) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 1062940778772955174) (lf 2617319431)) (node (lf 33538393350157) (lf 1179732) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906121) (lf 137997836746760) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 9076536751577721241612) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611021453) (lf 105564056191040) (lf 8707755016679445807160) (lf 11611021453)) (node (lf 64324987297813) (lf 8265105198911463276568) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 1130504672546062372) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 7305586274501646270484) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615582834835) (lf 13087637548) (lf 1153040265150922822) (lf 100615582834835)) (node (lf 12953526453) (lf 8855355984270085161004) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 138003205521488) (lf 778323) (lf 778323)) (node (lf 141304358953199) (lf 1107967979624464406) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 158333969612824) (lf 17046683715) (lf 158333969612824) (lf 158333969612824)) (node (lf 1614019) (lf 8855401025763917086774) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 891787497708060680) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 8781478931584518651940) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 1153030367264423972) (lf 155655)) (node (lf 15369281669) (lf 112159850332190) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504451858498) (lf 139650862661696) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 8781532959386884407304) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133852209159) (lf 3195235) (lf 1062957271447273520) (lf 40133852209159)) (node (lf 61026184060943) (lf 7379472332187444281368) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130493675953225742) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1153051256375050252) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783705509597364358) (lf 878296495538143256) (lf 9076861034940148318264) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 12214255646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 1130537658029604902) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800691) (lf 1044916484390125588) (lf 8523800691) (lf 8523800691))) (node (node (lf 5972893719) (lf 12214362166) (lf 1108015258624950352) (lf 5972893719)) (node (lf 2056371) (lf 8265042160611307880494) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130537662727225452) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 1062931982679932950) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3195205) (lf 9003056033251550101540) (lf 1597579)) (node (lf 8486322024707295297670) (lf 819750799357165614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 139651399532616) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1098953083654373384) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3342703) (lf 1044953867785797680) (lf 13490004101)) (node (lf 1071961176664260750) (lf 8264952076524132401176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13624729743) (lf 1130494775867523092) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 8781388847497343172622) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 95668450738206) (lf 1071964470836330564) (lf 1220629)) (node (lf 135802102669463) (lf 1144031961552699422) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1130511270958104632) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 1071938082557263892) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 13422362691) (lf 1153051262549065832) (lf 101715094462613)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 7231790284410349322248) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 747687701318516772) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 9076626837863919976486) (lf 10000343173)) (node (lf 3154485291) (lf 1080969473349779520) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 139653010145376) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 6051171644292049518604) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 3408255) (lf 7305793459875714990136) (lf 1155085)) (node (lf 16308936883) (lf 900803493995544600) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 137998776270870) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722499121) (lf 9002893891570336563214) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1153051260133146692) (lf 1237015)) (node (lf 4362543159) (lf 864785692092792876) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 1098986069473263684) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338057388088) (lf 9076536757075279380502) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14832279693) (lf 1335380) (lf 14832279693) (lf 14832279693)) (node (lf 141300197744825) (lf 105565330604086) (lf 141300197744825) (lf 141300197744825)) (node (lf 843843) (lf 738665108900970504) (lf 843843) (lf 843843)) (node (lf 3277089) (lf 1044925280483147812) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 9076770953051996094502) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 14362476630) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874296258696) (lf 1130534357481406472) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444023324234301610) (lf 76971183046668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 112163273441356) (lf 1071957873766563896) (lf 13758472325)) (node (lf 93091568025196665124454420) (lf 131951596797976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 1130522264732368932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 9076473705580984451092) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 900815593925050414) (lf 9003074066341757288518) (lf 118209782161559)) (node (lf 864792845495992472) (lf 117659287601196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 138005084799056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099734106334) (lf 7969822184643240591382) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 303139) (lf 783709907710230552) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1062924286098276360) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 7305793448880598712356) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 1071946878650286116) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 131951059927070) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 9371864833728054919240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 891787498379329544) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143286557491204) (lf 3178857) (lf 108857020432432) (lf 9740205143286557491204)) (node (lf 91276186993368266130636814) (lf 6641611576436974796824) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 1130511268139532302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574823) (lf 6124994650483552600078) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 79724123619464) (lf 900809545872900120) (lf 1153056756886061112) (lf 79724123619464)) (node (lf 65424767508519) (lf 12885426206) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 138001863180336) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 7969822183543728963604) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677893641) (lf 1008911880586788928) (lf 140753863868496) (lf 1677893641)) (node (lf 4362575917) (lf 1080959575597416494) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 140754334613612) (lf 8523620447) (lf 8523620447)) (node (lf 3482023) (lf 140747555340310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1153051257985663012) (lf 1089541)) (node (lf 12416508041) (lf 11678122030) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 131955086458956) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 8707836055084459556872) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490135177) (lf 3506545) (lf 1071984262045827120) (lf 13490135177)) (node (lf 62125695688749) (lf 7084369463003828371480) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 1130531059751780372) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 6789149494732342476814) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836929063844724740) (lf 105564055535646) (lf 8560262135479863541828) (lf 10182836929063844724740)) (node (lf 135802505322663) (lf 17046683678) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1130531062167699512) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913369) (lf 9003074038853966594068) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007063) (lf 112155823800387) (lf 9003083094431732973676) (lf 119309428007063)) (node (lf 4228243487) (lf 918833285667848244) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474265) (lf 8707529810309797806088) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326223) (lf 747687703466000420) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 8707745999584586399782) (lf 11074117765)) (node (lf 11745452171) (lf 1008916277358231624) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1130493675550572552) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 9076473701182937939980) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1207006484530044932) (lf 3539327) (lf 8707746009480191049784) (lf 1207006484530044932)) (node (lf 8929043885775664726162) (lf 109961363914776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513271053890756680) (lf 1130533258909286422) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577312604388730732592) (lf 1044913185855504398) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 47832447000599) (lf 900814494413422636) (lf 1062958370958999622) (lf 47832447000599)) (node (lf 4362543129) (lf 9371810775139363586092) (lf 4362543129) (lf 4362543129)) (node (lf 119311441666201) (lf 138001997496390) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089211) (lf 9076545764274534137878) (lf 2089211) (lf 2089211))) (node (node (lf 14765490316) (lf 14362001475) (lf 14765490316) (lf 14765490316)) (node (lf 1153027620231151800) (lf 8855337975369133785142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 747672308155727880) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1107975676205858852) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 1153055656166457382) (lf 9597689991)) (node (lf 130303739076749) (lf 17046831230) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 1130493675819008012) (lf 5167996939) (lf 5167996939)) (node (lf 62129722466349) (lf 7969876222341210996748) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603750411) (lf 123156242235488) (lf 8560262128882793775160) (lf 25840603750411)) (node (lf 103916265447589) (lf 864785690750451742) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1130537657895387172) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7231862348601457147924) (lf 16577880243) (lf 16577880243))) (node (node (lf 963853893275631750) (lf 1144009973803499566) (lf 1062968266563715152) (lf 963853893275631750)) (node (lf 516123) (lf 7084369475098456277038) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 1130533263338471512) (lf 2056413) (lf 2056413)) (node (lf 141304358904033) (lf 7305793441184017317910) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1400995) (lf 900803498022076440) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 7896107289032050409536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 7231952413996934955016) (lf 7852597349) (lf 7852597349)) (node (lf 3309873) (lf 8707745998485074772004) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 8560262117887677497380) (lf 1335429)) (node (lf 10847144907794593103878) (lf 819749699845537836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 1144024264971288648) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455))) (node (node (lf 9731907719) (lf 3342697) (lf 1071965570347876400) (lf 9731907719)) (node (lf 131403384971431) (lf 783709903683698712) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 1130531059349127182) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 6125057700878335901710) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 1008895936929988632) (lf 8707755023276515573828) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 963882476215304222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 138004279394352) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421687) (lf 882786896194338836) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48929945329673) (lf 13087801408) (lf 9076843038133824847960) (lf 48929945329673)) (node (lf 1581245) (lf 131953073193006) (lf 1581245) (lf 1581245)) (node (lf 8523603999) (lf 1130538762775740532) (lf 8523603999) (lf 8523603999)) (node (lf 3227913) (lf 1153049058022850582) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 91264834207782) (lf 4630585349)) (node (lf 15637880997) (lf 900819990696493110) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 15033172052) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3424633) (lf 1099008059235991600) (lf 2885804043)) (node (lf 11216124835161333678124) (lf 8855256894083166552088) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130855441318030) (lf 1130537656821645332) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946281) (lf 78070694674446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876947) (lf 5637693470) (lf 9076770969544670511172) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 1130538758749208632) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 738672805482364950) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007049) (lf 13691543628) (lf 1153055660864077932) (lf 119309428007049)) (node (lf 12953575599) (lf 12080283700) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 7231799291609604079624) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277079) (lf 9002758795676143108132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8707755006783841157158) (lf 13221798021)) (node (lf 26941055131685) (lf 1080976070419546188) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 137997836484616) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 7305649320498383061004) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988683) (lf 10939924510) (lf 1153029269094957112) (lf 11610988683)) (node (lf 33538930286629) (lf 963853888913047576) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1130538756467507222) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 1107963581578215438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84022336846697872777953286) (lf 1008900885470511148) (lf 140750776565830) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 8265042159511796252716) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311374549144) (lf 1130534361642156102) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529086) (lf 82468741185558) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4362330137) (lf 16107044931) (lf 4362330137) (lf 4362330137)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 828752496758816804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1062950674377408560) (lf 10134610055)) (node (lf 1062952877763674252) (lf 864774695634059288) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1925323) (lf 1130512367516958732) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 972854491232206860) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1215997190170861574) (lf 1335440) (lf 9076770962947600744504) (lf 1215997190170861574)) (node (lf 103915996881045) (lf 810743593928343582) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 1130504672680280102) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 8560027921910960783380) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870385950048390) (lf 12080144436) (lf 140751984590928) (lf 963870385950048390)) (node (lf 1564861) (lf 8855256906177794457646) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 140754334449752) (lf 1728715) (lf 1728715)) (node (lf 141304291786976) (lf 8707745990788493377558) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10773348923200854310916) (lf 1008889889079164952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 112163071557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 8707691939896383438856) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 1153029267752779812) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 8781541981979301953572) (lf 286725)) (node (lf 15369347237) (lf 100065222246430) (lf 15369347237) (lf 15369347237)) (node (lf 1026930679425286276) (lf 9371909865326282195008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 7969876220142187741192) (lf 15906709733) (lf 15906709733))) (node (node (lf 13356032135) (lf 3514795) (lf 107757508788272) (lf 13356032135)) (node (lf 26941189316623) (lf 1008889885857398808) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 1130537656284774412) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152620) (lf 140746884251660) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745239183) (lf 89620398456856) (lf 1153049060304551992) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 900819985864507422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130531060959739942) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615604) (lf 891794094777827348) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48929945346069) (lf 900827140072210486) (lf 140753058463824) (lf 48929945346069)) (node (lf 1564843) (lf 8265006131814288850990) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 140754334580840) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 8707754997987748134934) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3522881) (lf 1153040262869221412) (lf 1597575)) (node (lf 12282290311) (lf 1080958478233501740) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453701) (lf 9371954905720602493000) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 1044909887320621064) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731907717) (lf 3162479) (lf 134148203872304) (lf 9731907717)) (node (lf 855780147877691534) (lf 7379508360984463310872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464460) (lf 140754333843470) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 738668409583337486) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 13087473688) (lf 972885277557784644) (lf 12013723795)) (node (lf 105015777091735) (lf 1008923970718318622) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 138005084799024) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280365782) (lf 8560181044298291658772) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 48932092846089) (lf 963880284506996808) (lf 1153055659521900632) (lf 48932092846089)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 8707502788712033533960) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 9076897045045469675542) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 828753596270444582) (lf 4630683653)) (node (lf 127554490237064) (lf 900825488254632000) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333810761) (lf 9372026971011221946454) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 9076861008551869251592) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3416479) (lf 1108019656671526960) (lf 11476787339)) (node (lf 3691421747) (lf 8265006119719660945432) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1130504671606538262) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 882783597659455502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190661) (lf 1597470) (lf 1153049061109858372) (lf 99516071190661)) (node (lf 35737953558581) (lf 7527091331768779194412) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 1130531062973005892) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862825560) (lf 7969732112650693017622) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 972878684850651272) (lf 117653516222531) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 8781325793804024987656) (lf 827459) (lf 827459)) (node (lf 3178785) (lf 891802890870849572) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 1071947978161913894) (lf 4764803079)) (node (lf 59926672416781) (lf 139647641436244) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 1130522262853320712) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726091) (lf 828739301008605196) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758505101) (lf 107215269789760) (lf 972878680488017976) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 8855401009271242670104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1130511269615927332) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525096) (lf 675621313334919188) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118207768879251) (lf 819750800632234030) (lf 8707908146763358076998) (lf 118207768879251)) (node (lf 106115288703129) (lf 112161729380396) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 138004279394384) (lf 778315) (lf 778315)) (node (lf 141304358953151) (lf 140747555078166) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 158336117096472) (lf 17047249022) (lf 158336117096472) (lf 158336117096472)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 74772159791112) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 9002839860469435924516) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 972867685371740196) (lf 155659)) (node (lf 99517413499013) (lf 9664364574) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 8265060189303468556360) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188963496369373188) (lf 3228003) (lf 1071964470836232240) (lf 1188963496369373188)) (node (lf 25841409253391) (lf 7527046284777389129752) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 1130494775464869902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994217999302828) (lf 1153055654421626892) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 79724190736521) (lf 783715955561054232) (lf 1153051259327840312) (lf 79724190736521)) (node (lf 1499191) (lf 900825483422728222) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1130538757541249062) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986896951) (lf 1062930883168043028) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759301641) (lf 1144021519950659638) (lf 140753326932048) (lf 31337759301641)) (node (lf 2056363) (lf 8855337970971087274030) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 1108015258624950299) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 1071939182068891670) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3227973) (lf 9076843009546522525732) (lf 1335443)) (node (lf 12416508069) (lf 864786795630952494) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 13690896460) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 1107960283043332104) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268844169) (lf 3375473) (lf 1098997064119550000) (lf 10268844169)) (node (lf 1071961176664227982) (lf 8855247886883911794712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040681615) (lf 1130504671472320532) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 9002749776382260445198) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801122323) (lf 107214061027358) (lf 1098986069003206724) (lf 46732801122323)) (node (lf 100617327796375) (lf 15033171998) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1130512370469748792) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050110474928310) (lf 1098959680724140052) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119307280507029) (lf 1144024267454660680) (lf 9076897090125446414440) (lf 119307280507029)) (node (lf 4228309039) (lf 105565196386356) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 7305577260705321746440) (lf 6510288977) (lf 6510288977)) (node (lf 3211535) (lf 6789149506826970382372) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 11745468587) (lf 12886081600) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 139654083887216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 7231790286609372577804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206988890263601156) (lf 3441023) (lf 882806687403638840) (lf 1206988890263601156)) (node (lf 12282388627) (lf 7896107267041817853976) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791060552) (lf 1130522263792844822) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129454063665) (lf 891790796914212878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 17044108140563) (lf 810742501865848876) (lf 1153055658179723332) (lf 17044108140563)) (node (lf 3825655833) (lf 8265006130714777223212) (lf 3825655833) (lf 3825655833)) (node (lf 103971162662587912732344344) (lf 1130537660042870852) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1693417238545760312) (lf 747680004737122326) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12617678988) (lf 688195) (lf 12617678988) (lf 12617678988)) (node (lf 141300197728441) (lf 9371810780636921724982) (lf 141300197728441) (lf 141300197728441)) (node (lf 876579) (lf 7231862342004387381256) (lf 876579) (lf 876579)) (node (lf 3178789) (lf 1062939679261065252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 9076861025044543668262) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 15033565280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296242312) (lf 1130537656016338952) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613))) (node (node (lf 13758734477) (lf 9664364611) (lf 1098979471933440056) (lf 13758734477)) (node (lf 101716973740197) (lf 9372026936926361485336) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1130531060825522212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 6125057704176870785044) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 1008901984982138926) (lf 9076861042636729712710) (lf 118209782145171)) (node (lf 499763) (lf 123156845821996) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 138005219033168) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 8707691947592964833302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 810731505474502680) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 131953610063926) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1071931485487235080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 882795692287361060) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1098968476817162276) (lf 1106053)) (node (lf 1368103) (lf 1179678) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 963880277192114248) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 7969885227341442498568) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989885655097350) (lf 3211625) (lf 972886377069330480) (lf 1188989885655097350)) (node (lf 91277957943850287122169894) (lf 6715398552731947221016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 1130512367651176462) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 6789077437138304417806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731948684) (lf 900827138058944536) (lf 891820483728162884) (lf 9731948684)) (node (lf 65424767508503) (lf 963880277192015902) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 138001997414448) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 8707691946493453205524) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 1080969474624847936) (lf 140753998102608) (lf 3825410069)) (node (lf 4094074925) (lf 11677630510) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130537662861443182) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 9076770944255903072278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1153055656032239652) (lf 872488965)) (node (lf 15637880999) (lf 900818891184865332) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 139651667968076) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 9076770936559321677832) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 1099005860212703280) (lf 7379382255801213173892)) (node (lf 62126769446959) (lf 7379517368183718068248) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845455) (lf 1130533258775068692) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 7231871352502177021966) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981044251920580612) (lf 107215269134366) (lf 8707836088069808390212) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 7379481350381815316524) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1130533261190987832) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 9076861015148939018260) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094446217) (lf 112163272949836) (lf 9076870070726705397868) (lf 101715094446217)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 9002677715489687502856) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 7969741127546529169444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 9002893904764476096550) (lf 13221601413)) (node (lf 15772016811) (lf 1080973871396290632) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1130494775062216712) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 738667307924226060) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940491) (lf 83572547674136) (lf 8781532985775163473976) (lf 9731940491)) (node (lf 1482805) (lf 9371846792941266337816) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 1130534358420930582) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 1062927584633421838) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832446984211) (lf 918828892922937388) (lf 1071965570347958342) (lf 47832446984211)) (node (lf 11511056563710617616408) (lf 7527172396562072010796) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622395033) (lf 1130522267014070342) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056435) (lf 828744798566744086) (lf 2056435) (lf 2056435))) (node (node (lf 120958896734348) (lf 15033172035) (lf 120958896734348) (lf 120958896734348)) (node (lf 140750441922748) (lf 109963377180726) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 7231871349203642138632) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 140748494602276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 882806686598234160) (lf 10134560903)) (node (lf 846771849111306380) (lf 774702701744472088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679563) (lf 137998104920076) (lf 1679563) (lf 1679563)) (node (lf 110016382146554406048989228) (lf 8707745985290935238668) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1215988393071165446) (lf 123158389719136) (lf 8707836081472738623544) (lf 1215988393071165446)) (node (lf 101716973625493) (lf 918828887084204062) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1130538757407031332) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 7305649324896429572116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386017198226) (lf 819754099167117364) (lf 1071975465952673872) (lf 963870386017198226)) (node (lf 417835) (lf 7379517380278345973806) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1130534362850115672) (lf 1827027) (lf 1827027)) (node (lf 141304358904001) (lf 882787995705966614) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1466531) (lf 918817896531591192) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 7305739390291907379208) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 8781532974780047196196) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 8707836070477622345764) (lf 1597573)) (node (lf 10847144912192639614982) (lf 864785696119324716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503909063) (lf 8265105225299742343240) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 9002902895471056437256) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 3391851) (lf 118753162035248) (lf 110510650499207)) (node (lf 131403384971407) (lf 8264925054926368129048) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 1130533258372415502) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541573166) (lf 738668407435853838) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 8781541999571487998020) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 13690830878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 129750627352624) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 8560172037099036901396) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48932092846101) (lf 918844286085726280) (lf 9003074076237361938520) (lf 48932092846101)) (node (lf 12685058221) (lf 139649654702126) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 140753863925876) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 8781713111068560949270) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1062940778772693030) (lf 1409392645)) (node (lf 15637717129) (lf 100065222492214) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 16107044948) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 9076842994153359736840) (lf 16040911015) (lf 16040911015))) (node (node (lf 80396297311661228071944203) (lf 3449251) (lf 1108015258624950320) (lf 80396297311661228071944203)) (node (lf 1369155862660497452) (lf 100065759117336) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130856783528078) (lf 1130538756333289492) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 7231952417295469838350) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190675) (lf 117653516083230) (lf 1153040265016705092) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 140754334187576) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852597337) (lf 6789140491931134230550) (lf 7852597337) (lf 7852597337))) (node (node (lf 828746454143238280) (lf 13690830915) (lf 1153056760375722092) (lf 828746454143238280)) (node (lf 17114341567) (lf 117659824472116) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668568) (lf 7305586267904576503816) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424537) (lf 9076545771971115532324) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3424597) (lf 9076689888258703278118) (lf 1105927)) (node (lf 26941055131661) (lf 13691387980) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 1130504670667014152) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 738667310071709708) (lf 1925227) (lf 1925227))) (node (node (lf 13758472331) (lf 13087408158) (lf 891813886658396216) (lf 13758472331)) (node (lf 31339638464533) (lf 1008889885857841176) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 140754333909014) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 8707908115977032499214) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84023517438318590189256710) (lf 1080958479508570156) (lf 8560262136579375169606) (lf 84023517438318590189256710)) (node (lf 12953526455) (lf 8855337969871575646252) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905540248) (lf 1130537660177088582) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902398014) (lf 972859988790083606) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509813785) (lf 16107724912) (lf 6509813785) (lf 6509813785)) (node (lf 581699) (lf 1080963973643927606) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 9002758780282980319240) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 7969822192339821985828) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1098979471933243440) (lf 11208351879)) (node (lf 1062952877763625100) (lf 900803493189894168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663115) (lf 137998105182220) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 1044912086343876620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387275) (lf 1179715) (lf 8707908139066776682552) (lf 96216999387275)) (node (lf 134702859460773) (lf 11677319198) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443654372) (lf 9002749779680795328532) (lf 16443654372) (lf 16443654372))) (node (node (lf 1253401) (lf 13087703092) (lf 1062977062656868432) (lf 1253401)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130533264412213352) (lf 2056403) (lf 2056403)) (node (lf 141304291786944) (lf 9002893895968383074326) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 10773348927598900822020) (lf 1080947483117223960) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 1080969471202066496) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 8781478916191355863048) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 891802891542118436) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p39372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160a9acc8ad0d3900269398894800f020c7da80851ffe18c403e8ea70002001c0048287043a1f9440d8841082613d427b8177065a40629abc03d1fde117c807842526ab068c04b45cf8b9e172c9a9c28904394d462f286fea69f0f7430084e307f115de6e9842508aa117c7ff900f00ce069c2bb90150c524b029a6c81b10824442941c2e3027115de6e9900f034e019c1f281f3012e1e8c40d88411ba6019c1ef840f201e13dc80c85770dda1ac63a190168aef1ca435885ee8a530f9c22b92828a4f149c2bb8528a6971bb430a85eea69313941fc534787ba01c421584fd26624cd40b053458ac2105c2ad53438c2a4a129a0c3e523c54cfe0318161000a025299ec18901294cee18c9322a6731d1439f8fdd05f6405a99bc03b006e397a99ac30d10794cce0c884f9159d4cc631684fd08254cbe44d8095265b21f43d043418c8201ec211433f867e0e141a0532b8096043c972532980d207640af532780d202ec00a525d83da4972992c07b0c7a1434211532383de4c52990c7df263f22dc3d8531d8a26108a98dc01b002e05ca98cc01702e94c5e0f7821d2552025298ac62500de087a989c1ef023e0614189821f02c24c463f0830d91561ef2184c30d06fe0c22987c5a5082e1482986c59f0b714c2e2d085bca61316a4354876ca4370f1490d417b87260e545a1417782f6008c0bb470988ee12ea381c7090bae1c0a347c02901be479a345c68f0baa1a2a983c6fd18014c1630c8214a6070cdc1968244a603163c2dc52ff8066037c20452fd87820ce297dc12102e94be62e985d50d714bde87490ed0d7a43aa97ac57b0975476e14c875123b54bce40d889ca5e3184490152ef8f1222520fec1ed008209a40fe52ed8dda4b3a975c12102954ba6060810ca5cf16942c152e5818203c2971c7550f011cbe37687048e571cac2ef872ea5c3428c85286bd21414b7e0f992dd8c8608b296dc58d24c14b6611a82a8a4b30ef492c52d78ade15cc25c45c187ca163420445bf8b8215bc2df52d58b1e498240cc8d506f620a440c52d3863e4b464678805917e2012967c63b0eca1ca2966c3e50c2a1022965c7290e4e0cdc29152c98ed64b1e1de86b8a58b12bc2c152c383ea094401952c1a2224a4404b529380ce4a4a95fc315043d4af61438a2ea5770ef41e852b9820a046295bc06700764a4a95ac7990f131e24959c83722214ac601285eea34b18c4888c3df082110061f28400a1fb44443a0873f21f94446888874523494abe1ef8073082543d639b873521e94ab60f9863f0bdd4aae0f781890632023c10f92a9a3be1e62953c1290a161382952c433251d4a8e25b8582a54328e437e8a64a53f024c3e8c7d1253b23143cd47f3916e1fca94dc64d043a4a668ef889490af21f442b529791861fba947d27f251e024a94ad27310a14a4e1ef841101264a4641b928f91861e62464c8c91196216a946c7331add4a2e225843118c532f669d82df19794a2603a84ba90bf22fc42f52878d6e043425d528587ca1184941c051080d4a062f787570de6160a93fc3df03de1f6c41b821f0e2e104a93ec45f0cb949ee02d8406a4f31bc437f5277869e0d545e348bd87520f2a3c9c793117949d61ee83f6881b0f7c2065273918620da938c1ed03f949be03b80b6a4db183c36c926b8d0a4734343526980ea01ec25d52678a56157292fc75724bd49961ee85f7087a0fda931c60f0dfd49862d085b8a4bf1bbc2c1525d85be17e402281fea4b71d542d387250edd496612782aca4af161c29f85b087b748343e143d987b60df41ec525580b6100a3c6c0150f1a1e2a929d1d510fd1efe45f87bea4a3147c922524f878a1dca926c60b0801492e438879ea49317e40fe52478a22108a922c3372459490e32092418dda0cb4396504da0921ce4826506d8e8a1cec836523f80b6052a91ec12102f11dce3aa8772901b22ac406523b87ca07c402e8032a473184424d8400a46f184424d8408a46b23143db5233912a229e46188a6a463186402e8404906721f4419522f918a1f42916c6ed0e5948ae09183908fb3048402c830102951e463c887d890e322ac43852298b1a489e23b84a2a44b1d54116863f0c861dca911c1f3045948860908172a43f163c8e5521d86d647f290dc7550b521adc3b8521983e619141165217873a0f5a90ac7771811484e41787ab916e1eaa418c8310f7322ac3dc48a1916e22823ffc6ed0dfd1e5e3cb87fea4232314416520f90fe219e46588668fd3231c3f4486d910e21b2906c79310d5482e2c89209873a0752903c83310fa1f5a437c82d118a21ba8e6c5912399481641688c5112d480e3328686915f22bc36952018c6a19728ffc5d30e5122c631d8728915f232446588ae8f2b1e5445851fd87360f428fdc36b07a147461b391d085630e2c15851f983ea07dc1c851f781e60ac28fac203073e09da3fcc8c70ff147ce1f483eb0b0547c629884d909dd47be26c8502a3db093c1cf8390a3d70e848f4c14503a5479e0ea81d10742052a8f2c2c7063d478e30a8406a3c31f3c8efc8c30fb5477646a83cb104f1e5c413488b8f12222c2e851db8ec223443f6c8b30fd9476609080328f83232c3e051d791a61f1644387c4a3ab232c46451d386ca47461cc83d0a39f2324465881ca39b03bc8e5c3a303a947267408e6d0d823a0a8e3c47d0971) (ReplayFast.packedGroup 6 0x3f72947c5c31ffe019c9ea86390c6a3ed480c9355271e4a3a9eac067202617f47f785fb202e17c42e385c327aa403c9c187a31036210427b90190aef1bb42bb53838346025a2bbc5c70b861e8c3d0881b10fa21043f18413270613d427c85771f694f5603383e5271e117c9b98093080e49343d180571036210420984f50ab216340e853d3918a22342e853d1800603e29e1c2fb0e09203e0ca8ef8802720e48d24011a0220044407801320324f0c7ee82371f6a07bc032862f279f4f043d0887d0fc64f1a9e5c1ef00ca4afe31792bea7874f0c80780130b9f1cf480c4097812e000404c4013a786403c31b860700263ed403293c10f361e8c3d088c5103621f441688ad0fc64f2c7ee93a71fde115432e86bb0dae40547e4862b0b9e0a2434e53cd88aa1972009c0132786403c9e5c6070e864f263ff9016a78b0f7401e83f8a78718dc22c860727194eb60d6923c901f40444078010a71b4e9432e537387ca4e32407cfff00ce203c7ee82371f6a07bc3189373271608741879385271e4d5431a901b0dba4e049e253858c624a4a9b9c06707be1f943ed881b118621043cc8413012e024c29e938f201d203e0339373201e4e3c04987a3103621049cd806726e6403c9c780930f4221f43fa880f0f46206c420879b118a20b41ef860703e618e49d6830f069a08b41408fc905760b0412d86bb24fa3fbc1fb84810d12179433290150c52104c80d8717270a40629d6c639271e0f7c30393a524fa3fbc1fb8481275a406439b901727774d4434253ad8c724e947e4938f07be4eec9d6817f031e066c7a28ef90a2a48f29d6c3df0c0e49f47f793ad07f14eee9c786070c7249f47f783f91f920cdc7a2818f275b1ffc80b86fd27394e9636e901a8aef1cb419b8f448023404480985770022403c9d28fb500ca4eb47ee93bb27814ede9db828920294eee3d0887d0fc61e6c462882d27764f0c22a8fef07ba00f41fc83f7269e13949d3848d202e3be480c8e5f05f60c640298f45035a4baa9e1c06503de18dc9e190190c5e4f1e10e93b7278b40541448fc8a78701940f793a71fde182c32e8fc920361b6c80a862b26a54e9e1ee93a6a7830f9c04993bf806a00f47f78455277b182c20353bb80ca07bc3d0887d0fc64ee610f82190c564edc80a53a7807a0fe49a784e5274e405c17d8ef8a76f12d475382871f914eb6008900f00ca069c04b879b118a20b43d0887d0fc6019439e87432036406480b86ed0c124ecc1878313275a4ed628f8f44a76707bc31b821f0c56405436d87650cba4ec620b8726a74b004c9d29012a75f041c08c53ad8c6e0f9c211872d08aa1bb47f793a9202d4eae25a8118a53b4a7441653a9807a4d3a9d3c03d269e405c304872ea74b0044807873d0e86406480b93a38dda4e8630486fea72b1b0434c40118c6e0f9c22c84230a2614447a2901900c64e443cd87a30f421e64462881b10fa230c44688ad0fc61eec0088fb526fb07bc3178319043d004631b83e708b2108c28890190a263d1400883170025004631b83e708b2108c28890190a263d1427a8011002708dc7ee401180c6063c39b8161202e406c00980110c12197435d86db202a198431386990e1a17422bbd01320223ffc9be901100ce4e3c04987a110fa1f8c2bb830f27163ed431c87a3103621041ef93951e8a4cc480c93a10c52405480d87650db6088c1ef86b90bca103c27a8726a74340449cfd38f25254e761e48356a71b016c9c6539580ce4e3c04987a110fa1f8c2bb830f27163ed43d1881b115a4e4c80c862d25254e2e0f78631043d15de033938f01261e8c40d88ad10820f7c04585771e8a4cc480c9395273515de3d0887d0fea1e8c40d88ad0f362314416888d0f32230c2bb8fdd26f64e2a9cdd1a51f6915de1ef939b203218b493f87371f6a405c3048fc9079218e40f98fc9045a0a0416082bb0d7619d432e857707ee3fba9cdc3df0c6a4e4c28a8fb50e561cb40f786310dd217443309399a02a4e5e3b2901aa72b18e40f983df045a0a047e4901b272a18a480a87650e5613d4207539587be104c27a872b0eb61d9480a86610d821a6a9c9c63903e60cdc28a822d0e560a043ad8fc920361d9480a86610d8218a434d539181264e3e01a803d1fde0f94305938d88be101a9becfff201e4dcc7ee937d271708dc7da537da01e4df47ff53898db6406a9c3c28704394dce03383df034e1cf43a180972036406480b87a30f4218d4376881b10fa21043f193831f6a4e1419b93731e894e161ef872d259e13d480a862908254e0e1ef81ef0c62087c209830f09ea1cb29bec06703464df29aacfff201e019c80c84f7106e230c3cc9354a7031d9431881ef07be4b3c39585e509ea1ae4209828126ff20fc9b1821ca6fb025c9bdc7a326f3206c42091a4a6ef3ffc807937587be4dce27c840e89ef0f7c31684f708254dc69a6935ea3c7005c01391e2a6df48b480b536da42220e29a6d34d0fc94dae00b802326d30bec0a5536783de062c189815d2622087a9b2c11f1df14d8e43e87e2a6c307bc21583dd0c9a1aec35e901520364d7c3ee87e5118a206c446882d10820fdc20993310ce213d480c85d10c761d943748726a6bf07bc10f933b043a0c3c80c82810c761d94967935d8bca1ae29adc0831f6a02147ff863100ee374c21b805f03464b02287c50f0a16)) (q (ReplayFast.packedGroup 6 0x1ec0438dd300be02047538fb51fba3d140c78313000e3f229bbc6372799001e0f78287012e4aa410c4005802240440028241000d2a6e1df877707ad13de9428fee800f404400880051ba62a6c7da8fff0c6213dc9bb8fc900fa3a9c02f93870fb6230c3cc8093271e001c80753f9a02a4e7e3309012a70f07bc9c353779ba63d140c48a9b1e8a3ffc7da86311ba6017c9bb900f09f20f7c9aa8412a6ef374c9c7805f012a1e8c40d884126ed4e6e3768726a6ef017c7ff8a9b273513de0bf8fff1ba6001402f9377036a05ac0b481ad201e3be401c80910f46206c42084f7066a4dee80c9015272e1caa9bbcfff15363ed43188dd307be017c7a29377201e13e4209883711861e640bf8096a6ef05fc9c7937aa6b7182c304939f1fdd2a6e11b8005800a028403c8fdd00ee3d1403a935b201e064c0518a9aa6b7028403c807500ee3d147ee846503162a6e7da8fdd1e8a0c4c7538ab71f920a1c9fc8a9a800b3f747ff805f1ba6508480780051f6a4ddc7a2935b201d4dde27c940a800b3ffc6e99421201e020c7a284f900fe3a9c7ee81a726ee001499487bd11561e7c04b53779ffe374ca10900f01063d147ee81a700be02443d1881b10824ddaa10cfdd00be50840418fb5271e06849bd5421a71e3f7402f8f45284250a47da5421831e5082a14cfdd1e8a063c9c7805f00fe3a9c0ec80910f3a22dc3e581e507923f22a13d01705c613a409c54258b864442207c3df081d502e1ef940aa84707641e481e4a8430254954941ea81718c4a05941f86264e2aa0ac1d9141520c64189414a83b08e47da806f0c5e4c4a9f7c1b927db013405b5379877e474a474c72d061e1c7e0399379271500460088dd320224fbc38f82411fb91c7e31b83e708ba108c38f851f20324c749f6471f84823d1431b83e708ba33ac7ee871f11d2403c0c989150e861cf480b901920361824376865d0bde08e436e86db08fa3ed47e490150cda0a2412b8a9a91d31c7c22e92471e8a3f7480c831704720cfc0c58ab68e3f3f747a2863707ce117421182391f6a0c4c03780af1f9223a451e833f248e1c7c8078743202e406c304865d0bde4ecc35d86db0cbe4d663f29015103618ac1449358a7c701cc9f15379a6f21f92a0dcef91fba405c18482e3154d4fbe0088dd3202209049f7541983023be2a0bc4e513f15056021811f09ca04daa09c267202550460e8858f0ac150261f28406a7df3ffca0493eea81f1b5c809540d832e3be2a04cfdd04723ed4a048465034a403aa05d363082550267ee807302fe062c7a28197034a3be4807812128124f1e9c592bf061e4f1c80c54098c6201cc1ef87e5103621049ffc41327e313d42ae53efa7de4fc49ff8f44a80f15f42bc8520a80b1cdc80b53ff9fba4ffc2328659201e1d0c39e90170ffe40629ffcfc91fba4ffc4fa81ab0792500e5239401873a073a9ffcfc91fba02bc1e48ac127fe0e141be83bb156e48841a58303154d4ffe7ee8fc907922b049fec39d07a14fc69f88ffea7f718d42e753f9a5fa0f041c582a682c722ac0ec87bd02c54fde9398412a7e301c40a68fdd07be08e47da8fc903de18c4189821f0fca206c420841309f2403c23293f7147a4fc41e48a46a7ef3f247ee80af156e4fc41e48ac0a7df4fbc7ff4013905a23140398012a7e71cdc80c53ef84724fbc9f98f44a7eb08741609297a52e1f6a9f9cfb50c6201cc0f78fdd1f924fcc232900f0e7a1d0c80c901b202e1bb49fa938b043a0c3c14492cf20294fd6318807326994fce7e48fdd07924fcc0d980af201e291c39e874307b2406480b86350c121bb432e87770e5205b439353f39fba3f241e48fb513ea2b040878ea7050e2a6c1de83d107020a9a9f7cfb50c6201cc7ee83df06264e2c3f287db1036230c42087c7082613d427c900f08ca3ed47ee8313029a3f241e493ef148e28f49f8c3bb06720dfc1e853ef815e043c2af8ea70b5607640f453ed8e7a403a9f5d38920294fa646187baa7cf0c4c10f53cf87ca015c9e753e58a2a0cb40bb53e389ee4d8c95f537ba6f602529f0c477097d4afe0f792bea76b0c5418993b520314f7e0c781a71e8a4c7480746778cc219da9eec4f50e554f6e08f8160a7b3014c8ec531d8c6e0f9c98e53bf87ce4efa98ec45926394f5e1f3860b00ae115420353d587be0c64998938b26c74d8c41f53cf893e10129e6c60b27994f1e28a8178a78318c41ef830f065a4e2c7a287e509f2206c4208412a73f13a480b524787ce18d422c9246a71b405419ac62922210046808833500214d5e9d29012a6ab4a4404b528f80ce44422bbc06709ed0cd62e485c30aee0cd47da8065279d0cd619a90190be24a3c2bb935527ae403a19ad28f274a17c42bb86370cba11547f7860127910cc6198833507214d5631b8459271915de2e18fff0aee18d49cf93548aef3ffc2bb93c126a915de7ff928f2782403c2bb8fef07ca019c2f893c7012600d499b849f26ae10129e3c5c3256915de033803d0c02024c2bb9016a783170c9cf528f8be217242e190130bf617f480b8fef07ca4a3c31b845508464f5480787ff20324f0403293d71f694f069e087a110fa1f8c9eb93c71f694f5e11b873d1fb94f5627a845507ca4dcc2898511080e493477c8f452032015c23b80632722060c08f84a70f32163446187030ac21eec1b48161062e) (q (ReplayFast.packedGroup 6 0x3d140378fc90cba1aec7ee93b527661b6c9fc9358a74b404400887ad00f6491c80c8fdd280a08b47da901100221eb403d931d1e8a01bc92390190c6e001421283e7084613d47ee86090cba507495f8fc91df21f6c9f788c30fde502c9d293a7850e3a9a3d6c22d0485101e9eb8e5e845b404411c8fdd1ba608b46e9900f0b9e403c808800508863fbc358860b0ffd08b67e490110022021c7ee924720324e9c00284252022004431b865d1fba021c98e8f4500c6491c80c8317277e4f7c1f3842309ea08b4753808f0f32230c3d687bb02c2003c07c828d27d508b600284252022004431b8fdd010e4c74923901907ce108c28385a519d612b425a8583280a07cc6758407045a0a8414d924f203616d438192790f020e641c84407a03616d493c833d07760f0c3c04011a022101c6e9824100214a0e3ef88b70f62504a4f7c15b01f900467ff8011080e374c03c8fb50c6201dc7a2805f07be40447ee941f0fca206c4209283201e27bc31a940ea507004400b80271ffe0014212901108524ef47f749ef8022101c6e980771e8a3f747e4901125063fbc04e80a126860d5c80b8ef906120b8c0c289eea50700442038dd300f23ed403b8f451fba3ffc318805f07be507c3f2881b1082503c008805f1ffe101c6e980771e8a01e47da941f0fca206c456884100ea3a9c143863120224a0c3039013285240549cb85d707be509c39354298cc21b0434e52838022101c6e9805f1ffe01dc7a280791f6a507c3f2881b115a1f74462888d00ea3a9c143863103de009401383df000a1094808865d25061ba437690170c0250862e8901b27f31b6c36e93f8a5071aec2f7865f0d3a4faa203c011000a3ffc2168fef202210943058027002e101a260c4770b0512f625e8579098100467ff800520220044941900f086e50361208dd2a7f703e49fac8c30f5922a645b88a8a50740441209282a7e7099c2fe848d0ced4a0e7e480052022374c033842d271e3fbc1ab8ef92506187431c86331f6a40540f78289043a1f6c4618799032a023a941cfc91ba640440028425085a3fbc30582371f6a18c40f7865d06ae3be49c78067032a4a0a9f2d297057d4f1e0da93e4a507023c3d0887d0fc64f1c10e40119ffe00447ee900f20224fec00284252022403c2148fef0c1619749418fb50c6201cc9f953578c6201cc0f7828926ad4fce7ee8fc907921aec9b993c785124faa9b9c1ef27e900460088ffea6af198410e880b8d3a1f9440d88ac86af182c9b940c987ca015c2034011a0220324304901700224a0c9ab8dd31fba0014212942127e5032694193571ba600440d98fb51fba3f24318807303de0f7c0028425202203247538287043a1f943ed881b118621043f7940b0cba18d420a84f502ee05d4093833b07760f041e48a9925f65032064d28326ae374c00881b31f6a3f747e48005084a40446758357024201349f7880b0fb6230c3f793a50cba17842f1803301924bec287901b0b6a1582405c073278d0d5e94193571ba600440d98fb51fba3f240398005084a404477c942120320c5495f87e50fb6206c46188410fde202ca1493a50cba0f240cb85df06ae1cdc16b8701202d50a605b801b0c6201cc1ef8175284f13d420a5421836614542ae53918eea4d6e2d185bc80234a0c9ab8dd31f6a3f747e4807307be001421290111e8a0c4ca0f87dd0fb61f7c46288c3116e20b43db880b0f624e442f8860b0c12181c7f790172026004477c93ef26b63a9c143941383b203f29adc10f1cbe062c1e48043091a0d5c37e83fa8023182480b860b1fde06149ad804700214e469418fb500e63f747a2941f0fca206c420863107be4e44a07d01909fa10529c8d2831f6a01cc7ee8fc91e8a507c3ed88c30fde001421290110c6a19749c88ea7050e502e35d93cd87920b029c8c005084a404431a865d25063ed40398fdd1f923d14a0f87db1186202c3f7831326ae374c9d293ef1df206149c88fef2686405c171939ca7233d147ee928326ae374c002842520223ed47e48073283e1f6c46187ef0c6a19749d293ef27214e9635d810f1cbe0f2416082c30512099ca079014a72340449418fb500e63f747a2941f0fba23143db8ef9030a011c08f93a3284d4d5e0458242a50740449ab900f2506019c9c85357800a404421b9390a5073f248088fdd25064d5c80c93a5274f1824a0253a5a0223f7400282391ba610b47f793a503364dcc77c53a587ca404400284250c7208e46e9938f0cba101c92680570902397c047879b118a1ea480d86dd2026099c06a4811919620441bd5357a02218e400284250a2a0cdc39685d7047219746e9938f26ae023c9c9c17f0ab94d5e3d1881b115a4e4c9ab53918472374a9c4c7bd11561e7a941cfc9202208e47a290110c7207cc7ee8005084a374c216938f031e3fbc1f2860b24fa1aec04787a10f3221f446187f50f76101c9b980571cbe4a0c187822d05024e94a0982bea5073d1477c811f1fba374c0c78005084a058427a81bf0ab9004608f9282800b40440088005279a0204753807b1ba602147a280871f6a017c7e49391201e0644003809706321e6c3d09019118a21f441687e3270e170c31593a7202a3fbc9c49376a7233f2422c81ef0c6e0a1c9c887a110fa1f8c9c382190c5e18ac1879019202a1444395872d0d52175c32e53cd810a) (ReplayFast.packedGroup 6 0x21c002844d0f46206c2089219050222b444e8645000a1cfc80b901b0dda4b3c39490150eb6187c362869b273f1714326441188220012808d39f0009296e002844d07be188c033841303464042208c32b276502669d28411000a374c116844d0c8e091c04393b51e8a0ca452d881b0f464eb477c8039033a026252dca5b00094ed60438005089a064404b87a31036296e52d93b38e72406252dc8ad14b54cce0848032882300146e9822d0a5a191c7ff846d274a091c03380050c460f7c22693331df206742085333800a11349d993331e8a020c194923ca767019c002862307be11340bf81ad20223d149d3c4f908254e96002822d273f1d147ee535383de4d4a9acc741202d21ae27f856d10d622fc43b53558c4a4e1a99bc73b20314c4e2fb861f0d8a1932116c22d201d203e46187db26451eee376861527851a3e002864d0e8217c49e4422d800a191c1258247045a3d140da83290d1e144c0bb468f800a191c125822d1e8a091c04181f31ba633ac7ff83df0c4610e4033868f08d60f943dd880f09ea104c41b88c30f32065477c812100b600cc0499337039a0314287480f8f760ca40da8083101d1eee03380050872188c1ef8411a0221042347c067000a10e431183df065206d404181f30f764c4c27a8413106e230c3cc81951df204840498035007a3fbc1f28403006615842c6868ea62706d4407c1790242203a3ddc067000a10e431183df036a40449ff422d9ba606246e98063000a191c1258247045a10943dd808708a63fbc1ee85f7007a02543cd87a3118a206c416889d115a0fdc24093132032144452d5313800a114c7f785f7084a188432687330d761b2c362901720264054979c60f24f719943424a5b83e6001419592dd0e560a0435b875b202a187c36286a08f7708b42128dd300c60014323824b048e3ffc23583df0c4640449988413203213d4321832b0e5a48b439585d70de6405c2fa9313000a188c1ef9011082613d41f28ceb0376016c2ad84090b4617042c18499092e4cdc80980950d961ac63d192f30c9908b66e980050c8e092c123822d061e49ec7ff83e7010e191490c84230b4a0a0427a85110a0e406498e86b11df200e408f8a5b088a1eec7f753278e66405a91cd2f30f451eee00285112032188428384f50b4a0f9c0318ceb011e1e8c3cc881b118622b43dd93291d4e12b425a8583202a48e4362939f0d39296e03180950f32230c3dd93291d4e041c38a8a5a8d63001467581bb0d621c5456b531d8d6e493a93dc063000a0f7c311843920224cc4209901909ea190c916872b202e17d493d93139df200e404a87a31036406c44e87650c9a1b1480a527b83761572808c00508724d523d6c6cb0c99101e94e8094845b018c2038ef90072047c1168fff07ce021c322842309ea05843de88ab0f3e023a116c4071df2047c01c8063000a0f7c3118439045a02541b483630f361e8c5d188c510361edc42093310826406427a8643245a04dc37e9016880f06ec1168fff010e19141f381bb000a33ac21185a50a22141c80c84070d6311147f792550ac2163426044078376001455b835b0e661c0c80b422d80c600141ef8439156e0cac80c93552661004608f818702c100161169011281a1ac403281ef2022004431b83e7000a10942038f45010a4d949df931d2032403c31784431fde182c93d8ef91f9206749ac821d0f434aa40474407a022004400293130d620c6480c87ad201e110c7f78fc90c16064403281ef07ce10949df927b1df2047c9ac808f0f361e84462887d0f161f8c10e85cd0c56405425a8ea7264e101a9acc6b1276e00423d6d313061e1ac403281ef2022004431b8005084a491c28880810e5a1cac75385d70cba1aec3548fc90f5a4054143862b04394c4e008800520223f24989860b1fde110c80793591e8a4dae042931ca6b340447e493130c163fbc01e86b100ca07bc008935901023a9c14382190fb6230c3cc8189011d4d6600290112626182c7f78443201e1ac403281ef0022491c80c862f26b2087a989c6b100ca07bc808801107ce00142129313203218bc10f87db11861e649b5900f08863fbc9df927b1df20674047538f8966160a9b5c6b103de019498990190c5e087c3ed88c30f321f74462888d000a109480880110c6e1974116938f274a02147a2808f02fe060c77c936b06ae405c7f786eb0c020f74a1053a58d6207bc0329313203218bc10f901100224c747a29359831240449c787db11861e643588065011d4c4e00284252022004431b865d0d761ac403281ef26ca3d149d2900f088606447f7931301023a9c14382190fb61f7c3f088c3116e22ac3cc87b10f7a4d62989c005084a0044808863726ca3d1435881ef26261ef445587e127714e96358806503de004480892470f5a02049d38218a6cb0f9c042851f08454d6600284431fde1ac4032801103224c4c0408ea7050e4f440475313a022004431b83e7000a109421184f502c249ec9b247ad8fbe22dc3d887db11861fbc3cc86b100ca40440089247271e020475382870582023c0ee80fc8d6340447da82370459173e0379312845b4e948078fdd045a1ac2007c06f03de0a1c10c87df0fc222dc45587b10f7a058400780f8845b4e948078fdd0b9e404430486ed203608b47da8011202218dc002842507ce1eb403d84230a3e)))) (q (q (ReplayFast.packedGroup 6 0x230c415889507ee1eb4326848120261aec979468f826a4d82208c225026a3f7400480051ffe188c04c82350a2a0cb47da872b105a4e6209ac009026a00147ff8623069e0fe47da934d27150fe6002874507f2403a004c1351e8a50647e48099009a04d40bf8fff000a33ac0048425086a10ac8078fef07ca4d0c80b868f080500267a28fff000a00247da93d5203210442f885f5044a405c80786ed26721c12208cfff000a04d431183df0822206c3f2938b02aa104c41f887d11364dc480d400981322af40028fff0c461d1480787db0012089400287410e761eb480b878b20311f6e7ff87db26c34d847ee53978ade4e362b984baa6f718449e748378fe60b0210fc2d7029504d67ff8099000a04d480784350e8a1ce439f8fdd2032405c80d82350dda3ed49e0869a826b04d47ff8099000a33ac0dc821f084a10ac7f783e52686495480b868f8aba15842c687330b3e406428484c0843f04d41128fff106e3ed410f8fdd266a3d1480d868f118622547e49371800a188c416864d202a1aec9b8536f90361f929afc7650e554cd604c81b9009a001403b812126d2405c3999019065a14549d6421f844a001431183df0e821cec80b901920361bb452d9013043e3d149de87e51036210444e84130c9a13d435e88d72029087e11280990372001431180770242145410f88d71186405444a93f8906f026441b8abd846a3f7241bc225000a3ffc31187410e76405c80c87db107e21f444d8a5b20261eb47e447db800a1cec80c8741202e1bb480d862307be104c27a88d72719087e0f783df0fb620dc10f841313df0c3c27a81788f6f076405d80f68f63013403b80b7024200cc073859109ef11ec2534225813200142f885f709ed04d60028fff1df208949b78fb5026a10d439c873f2032405c80d86ed0d36001421a862307be0c3c1968f4509f2004499a84128d37001496790151f9219c60f7862307be1b14144882d043a17143f2881b108222b420993970d3504d69b78fb5044a3ffc002900f0ce210942158fef0c963f2400280992686405c80d8733203206f477c93c71e8a047c09a830f26461f8445587bd27e2058209acef9023e02640de80050c460f7c55e935f0fba1f943ed87df0fc2231440d88c3116e22ac3db8841115a1fbc3d887bd026a0a2480a8765284e1caa09acef9023e02640de80050c464dec16083c706da0b5c4f78ea7021e397c01f813493df0f7c4f78414a6f7026402881bd000a188c1ef80b700ea3a9c9bd9015082a1a849cbc4f527694dee3b2872b09ea4ca29afc09903de08741449015259e175c942529b88ee129a55ed323157a1f8445587bd02c213d439587750abd22362d287088ce30894807936f1f6a3be47ff8671111a3d1246bc63b276d2236002862307be4f547e49019111a405c2fa882d203640543b2841110361f94991935f061e1aec395864d09ea4fdc44a488d81324d0c7f78047111920b60f7882c911b00142fb93d52032188ca0588d68ce33be480781ef000a188c7e48671202e17d43999019065a14543959397202a20b614486c525351ba694c864c8ce302647e4900f03de001431183df26863fbc2fb804726f6104c41c883f118a21f4446882d1136193436590130ce2183c37486fea6f73f240f780050c4613d49f3938b043a0c3c38b828926f5502e9ac8004a80719948e353e7800a4e96311934ca6df08949b0c23501314d6631192ee844b08949f352b38e8a403a347c0050c464aca112cfdd000a3ffc04c822508563fbc9a19358844b3f740028fff0c4608947a2868f1f6a07bc39d9019269a087c18780050e82405c3768515274a4b762e986fe8d1f08947a28fdd000a0fe699b80050c8e14549818643274908967ee8ef91ffe026496e8fb500f23ffc04c822507f23a9c0ec8a7f016627a21fcc0991df23f7496e8fb51f9207cc08f80050c460f7c347846101660fe29a3c0090c991a3e04c868f021e504296ec0050c4602649ea93bd0e8240643f2901710364d0c44e8fef0bee011c46bd3610f17296c80943f99fde17dc023878b11ae406432192dd054a4054362864d112e225446288c3105a20dc1fc841309d213d49b748d7862e4d1a3c5c0050c460f7c111810d0172444441c88c50f16235c00a468f800a191c12281f31f923f7404c8ceb016e506c00c868f156e0c5c80c86430dda4b74394872d054a0a841a685a7202a1dc456086c50eee2b4a347c2230219089604c80b5015e05347ee80051ffe188c1ef86471f9209141e494032816089497484f5054a104c80a883f0d8a21f444d85a509721a3ca06c57d0a55502ea0a8ea6844b026405a80af28164ba411293a520320c5c27e8bd0a817088c974540588ee12e29ffc5130ab92176463885ca7f31af4326534987ba17dc9a453a787be4e9a9f5c643065648b29f3d011201d4f7e92f8583025213829e4c2fb0e0519c600283dd0bee0fdc2e8864d0902197c35d86712026183c34253c387ba0fe29dfc1ef043d4ef60f7862527cd4dfe0f7833505264dfa04cc0991f914ee631192b4a76f1d9439353b58eb61caa9d9c08303e60cdc96e53a5800a1d049b74dd38c2a1bfa52dc60f0ffd10464208005045b188c8884099a74a374c116809909ea296c7ff80050c8e091c2088f450a3e4ecc0024411800a11340c88097000a4ecc27a8a5b1ffe) (q (ReplayFast.packedGroup 6 0x3f3439d8fd4954f0d14569921907921b3c3668ac11dfa40c4814866525920f448e9839b154e1a1c171860f205948662ae8fcaa42b3f1c3679002a3fb00148fe86ad276648542188427203a40bc7f993430e6e40b290ad0030e76402a8fec345242a10c42138fcd1dfa40747f9937b268640a4184902d0d9a47f290ac34520023f1c8018ef70d9e10f47f69343061240248fec2e3155d40662ae9018a34b16843845019868a40641e48fcaa1eb0c3c0bb4fff9d5240747db902500d63ffc95f506d868a01dc00285af034a41b41229013209941b62969011201e2b9429d8ad0a09b14b4002900f202a2b42534c34500ee00140d980af14d23aa47e583c9202e08e4809901d097a4004367843100da188c52b9111148e49cc1ec88950db21eb480f50179f9609147db9011050e01ac800863126e6087436687df0fc6407c98f883f01f2444405d84271cc24dec7f84a69800a0d142d78a69202e0912534c0050b5e29a27ffc62500d61f8c41f8fff200210c4888501b91521a7280ccfcb1d5200141228fb720220a1c03584bd200218cc31893730d761b3480f86070cb9405e809900f14aa4056223842f2005404e322842294d340448078a690a762952808c637084503d607a878ca01f49842d0938c9fff1ef47f7c73b20493f7631d93808f6306ac3d84fc98c5e4a92338c0730ce13ed68f993de9e8b190c9654ef980c64aaa465c62526cd231e0329316905b189441647ad8be61eb2462c62926fd230e332926c917f41b482648b783e64892459c7590b0522ae0309354913f1b049f9489380ca4e1a448c3e52695223e03993d4910f0f7c998488580e6507a43ec73321e921ee0f6924890f3182c93e48298eea48520fdc1ed03f508060f6820083ff07b40ff43f387ba0fca1fac3dd07e90fee1ee83fa83b707240ed422183de088210cc1ef0431104e1ef8412843b07bc10e421b83de086a3aec7510eb91d8e3a887628ebf1d443af441587be10523b0c7510ec10fde22083f6817f20a405f48099052202240ac8871029218e4438884909f221c431481b910e213a3dac81b0f691e8e40d87a2907f21f441f484d91662132422c8bf10891fee45f87fa8cc7231c3314813918e204a3c7c8c70f1d21264638848902f232c40b4801919620023e6c8ab0f99215645b88548f9722dc3e547a9918a1ea23c3c8c30f0d198e44f86628ba3224c2e848779122174243ac88f0ba115b643b856c90e721e42b6481790e615b240ac87b0ad9204e43a856c86f720541bd47a5902e0dea3c7c81306f502fe3d280be802b1e3c00a47878f0e005219ac06d06693a9e039938a86830f9c1a04577886e15da72fc1f1260907f62ff81fc99d70fac9534abd8eaa4c22487c073234922b61f2925490630ef48fe47e587ca493237bc7570ded09660fa82588edb1d543b6476f8eaa1dba3b8c7550ee108560f8821488070f94201440987ca1022336c7590cd9108e1f3842285ab07dc16a44e187d61382202c3e508091f6e2d4931c8f7b19049b2469b8786496a1fcc087243102661f29230801f01b40398e9c80130e2c1c3833a800b00147ff800900e63ed40078099046a0fe47ee468fa7ea20aa002c099001e1a3c002900f03664ffa347c09908b6403c002c00f000a1d1439c873f1fba406480b827f8a3e490a007c00f1fba02647a280050d3601c43478ffe84f709ec1c0827e8f1715cc25f469b801202640078fdd000a1a3e34d868f201d1a6e00790108a37185429444118d5a1b82008c12d0385003e04c82351e8a3ed434d878b201e06347a28fb50d361e2c807806f001200143128099001e109422b8fef0bee3f2441690150c7a1ce439f9019202e406c37687652761003e3c5900f013201bc00483e7000a18940f78ceb0822003c0db8ef9023e1ef47e487db1d4e004418c90190682146c28b84ad096a160c80a86c5051208743f2881b115a1a742e28661105a404c22092371fdd004603781ef00224c4498a47db80de07bc1439329262208723dec09900a2012c3de8fef1062397a3dec099000a00d40288fef08824d22007c78b201e0264037800907ce001431281ef19d6003c18c90190682146c28b8fc90f7a3a9c25684b50b0640543628289043a1f9440d889d115a1a742e286610c9a404c2208fef00a248da3dec00500de18940f7828725060872007c06f00121e2c8078411013201ec1f3800526463f243f088ab0f7a00440b08ef9023a013405b800f1d4e12d40808107202a00cc144890e8f1702640378009000a04d480c878b0e66405c0c093c91df11e2e04c806f001204d480c8319037a00147e493230fca1f8440d88ab115a1ef43c58161023a047c77c804d26d24c9a3c5c005013204d480c845b00f60f9c31284f5084618f480a86c505121c4c350469b800a3f7434d92b288230f9c20880988d373d147da8fdd000a01bc00480990d1f04d499b441189ea13ec1a0901887ef011c9a4422588b601ec1f3863d264a108c28384ab0b0616d49a2413588b60f9c2888340801302640028fff001204d421a842b201e3fbc9a190170e821ccc7ee93c7203104d60048fff0132001409a8fdd044a403c39c873f2032405c80d8235065a1bb434d8fb4844b3f2400481351fba4cd477c8225000a3ffc31183df0132104480c8733202e4d0c7f780470d1e3ed4416927f202a) (ReplayFast.packedGroup 6 0x1ac7a18e4da4623cf2465c1570d1e29a40578005201e4fda3dbc3130e3d055e3478a6900f60d04808901302ae06f49c680af14160cfc9c0938b26fe28f23d7c2cb0255055e534868f0f5e01ec993901320220d040ab800520321edc05788ca942307647a38f490e723d32465c1b700f6108c30e93272022001446586bb0dc24deca0a8f471e823b8c7a484e52699232ea0a93d48f6f0cfc98887b7242639847db47afa7f23aa2347c00514d21a3c9aa81b9037a1ebc9598239000a1a3c5349355037206f43d780af000a4acc25e8633272e4d849b381d91196284439385590b4216f42eb89398db61972465c4bd0b521aa43848a15098e28323d7c07b2022404c993842324b6393430e87af087a3bec7f047cd9f9610bc7e347b38c6a4e6a3d3cfe1088e3f7a347c7a70d1e055c02584030e1216842ac47a78d1e055c0258005276e4052347c15700963bba0abc17f14d200149f8868f037206f43d38fff00f60d048089013067e055c7498ea11cc23a720abc33f1ca201a43d787cd162e2c1c0ab87b31cca398a3d9c3dd0176010c3d947cda70239849c547b381ee24e4a0547af91963ec23d3c7a724b64f3c9b347a7a09a4d8403487a7084e396c77a80bb007e076407b87af0f661ea43e680d1098a079a3d3c0691fda397402184890176076406887a727ea03da9b0cf43084e3d02826c07b2022404c9b0904d017607bc0358e4d11960f7421e80431dfa4e6408f80f728174c7c00a48cb80d63bd47f98fd9023e07644654e4d9e9210f47a0468fa7e229a400293550d1e39347518e931d524fe4752807109f2502c755800526aa5042a05c0430c464b2c9b6d36d08254fe603d901128163aaa347c0050d1e4fc49aa93f88d1f001434793f126aa29a480780af27ed3fbe42a882e8d1f00149f8935514d201ec1a09013264e1a3a732ce590e763992730c313015e28f2728cf491e7e1cec7a6468f800a406434781b7067e4c443db92131fde40723dbcf471e9a3cec2d7831517a51a3e728806924263fc480e8e610f6e010c34792caa42707642d78b189ca339447a38f491dc63d0405d83f7007e122490980d0a6ab2a9c03d901126aa3fc421e901ca8233aa45348e93279e3a9427c940f800a16bc8078c1ea8170d0439c8eb0a7f300149e78a69201e045c9fb47b79cc21edc7a353f794aa282c0ec85af1e8d4fc698493f0a7e73cfc7ed8fdf0b5e13e460f53f180a24e5ca04840327cf184494d53df8b5e4002984c0511ddf01ec7775283a5064c229eacf4b1e8e3d2436185af18454f3e03d9010a78301449dbc60b28114ed67ed842f1fbd4ec67a3842f1e8511ee23d80caa75b33a42c1539983b23d229c6ceb11d561cec7504fe99e8e111c7a44a11867e28445038a190e323fa49bf8fbea717076479d538183b23cfa9bfc313062a3d329b8c48924e94da6a1292749d2301dc0ba4a6980ee3a448088a68a6cf3a942138ea29d233a44534ca69009601347ffd39703a13a46534801b00ee05d403b932720261ef40028a69003601449b381b3014a3ffc80c8e90a6cf01dc9aa92b30f7a404c0ba8fff836206cc7ff8fdea6cb48149985299a5324cc2959d2b3200610f47f653619cc610f472d5355888e10ec7f9534da66217dc023889724224f0a54fd0031d4a3ecc7e392150c4a4ce48ef88950c9a4cc42f98fed26f64012534c077153e40445348005047209047d78ea11f863f6c0359231085e109c7ef8fd90366182c20287090b42157a9a5c30f27594d2629b854b159d4cd699a8eab1d4a3a743678ef3121d4cd699a84d510a2477c93993492006243c7dc5349a6723ecc007822ca67301ac9aa53378c4a087299ad2150d9e3ee487a871ea66317dc32653278c7a108a54fd27f153d496e755843d1d4541367dc843d1f613bbe21185d328112a7e5348a9f1ddd3bde31186cf22223bce94a84d49ddf403c002901500ee3bbc0ba8121000a3bdc92d82351fbe41347794ef7800a40048268ef6a4b7001480a92ab24b641362d7819920993bbe0d880af1fbe3a462d78a54953f29a403b800508461ef4809861d0c7a406498881b102ea04849939335262e3bbc54f8ea926623a42777cfb726623bba99acfcb1de24cc62d7819915a14c9e98a931726422a7c992cea9088e3aaa54fc06b050e4c749b981dd03c205dc54f8327055d4c867db84471f714c760358287043a4c8407e53178d9e1b1c81553159f96111c7e653119fbe4c267f487391fc14c169b18ea6a5e74c8410c52cb89124992959c431084e3fca955c00f1d523f2c9188fb6a54f01b4918506da0da243a952c6110809486631186cf24314a0e39e8745205d40a636786cd205149fe0d9855ca4fb11fc019526d81ae00ca92dc00f1de23a449188eeea4ab0a1c9b9524d8ef60f6280bc3451f963aa41e49016a493163c0e8523781f24c8410e5015a02a4004218901ca463243c3189225850e41b6420936f0439406693085a10f153bee7e68eab1f7240ac1e4828700d61b1c9b94aa7954e40042138ff0954f10ec2178fec94d301dc0028a69016e05d4090906d022e406411c9013154e065c77d8ef11d223bf477b806d0d9e188c2189219a22220ec42a91fd89aa16ac2af4aa780ee404c25e863f047205d40908345000a47f45678aa70d521ab456b93b324322b041ec877b0abe1c4c81252198792))) (q (ReplayFast.packedGroup 6 0x3cfe3a28fc29e770efc1eb4efd8b5e135277ac3c924a93ace08f93289d5f16ac2ad4eada0061d147ed4e9d890e4992728cfef09a12b4e569845b1de92b4e80084571fe129864879295099d23a60c684f913f523161e18390901f12742044671865a4d7a192c611081107a61928178814701bc9de400f82ae1094007846508ba194c12080a31f5e3edc3a1873d1f7a3efc4078fc08147028c7508ea91d4a1d0c39e8eaf1d621bb447440a380d6028c80092311f95028e05192a71fb61d0c39e900915a63cea051cfc71f864f8c3a18f431e75003e0ab80a3016a02cc212800f1d563ee47e68287254e400c22d845703d22314315862f205640bc3388eab00d60c3c9cc8f3e918b3ee49cc931c8ce34d7c81841e9a03a05d40f485470a7a2982007c157084a001400786711d3a3a7c03786250d9e2314752888f1d62394475484611d4617dc998882d112a3ab48ef9323061e4d7c7594e518e7e3abc4078eb2918b109422d84571d523a8c39c873f0bee3ac47578eb3105a39347564671800a055c122800f016a02cc21280690ce223147d68fb30d9e188c888883b24e6215444a84d526623ec423092ab09f2152c4fd48c582ae109400286251ca2231499c86cf0fc6477c41f8895121e4cc48008ef588c23fb2462c069084a3f1c44788c50e3e3cec7e8830f26be3f5a728c4250e721cfc79d8f4326721f8c41f890f20122b4e806880f9c9a12f2338c42508b6115c3388fad1f6e3ec436787390e7e3efc7de8fc10c821bb472687271f761d6c30f828d0d4248cc99846718c4a3bd431287390e7e2c3c338933923be2254998864d1ff63fe42f88641245a1bb41ad87008ce318947e28fd51fa64cc4320922d112a0c3c407400f848a055c212800515a639447498e9d1d3e3a9431286cf001e19c475484611d464bbc99846718e721cfc7588eaf1d660cb472686711d5939460028157048a2b4c05a80b3084a394477e8fad1f661b3c036862322224cd4939889526623ec423092ab1fd3152c29b89fa9e9722549984efd800a109405a8efd00d643d43128425277e1c7c8ef92152002225423093311fd93bf639c8efd02ed3d0e0358fc71fa63f5c4628f419c9a3f4279dc06b201648c47ea4efd861e4c0c38f900a95a7028c212845b08ae3bf45698e931d521ce439f8eb124863aba77ecf3b1f6e1ce439f8fbf24863ef2569c62515a63bd67e58ff11cc74ce4367929895a7189403587390e7e2b4c2fb8b0f0c9a225c44a921123be0fdc99c93bf1de24d2c79e4b0f8d861b3c7e88fd51fa639347eb4ad39e823fec9218ff894d344443619346913b22543d3d273121d0d062c684a083d33fcc80e8121282e3bf20abc7a7000a055c0f4834114d23a4c03c90131d4a08e411a8eab1d3e1b3c44e4acf8c9a4cc42fa87451d463abc9a18ea8913b3a7c750818b07922b3c5698ac109f249342af8ea88f4f0d0411c87a68f9b4a5426847a7800a29a40ab81e906821e9c03c9013046a398c0028069161e22743e6818b24323f82587cb0f1f85398e5878fda9cc3010c9654e4d8dda235a3d3cf4900f2404c7a1862300da444441d8855046a398479e86cf23f90d063d38341279e3a9474e8a691d2607a41208ef48f4f0d040f4815714d21e9a58bc60127851ede0c58fc28f4f090458b8e4d0f6e09047d7938b0f4d1ede03692310f6e3f0a58bc241279e3f6c7a18b0f83b21e9e0c58a7e86831e9c1a08e9c953f4efc9b1841286833aac74f800514d207a40ab86cf0c4a3a4c58c80a7013a0d04752890f107649cc42a889509a24cc432684811cc63a8a1a0c62500de0d049938eb11d5a4cec144882d0fbe171480d489d83b229fa3d3c7a703d2055c534889c9423134432684811cc522760028e5100d22c6408b81d9153e29fc1228b1702aa1c7c5838fb91f5a0d7c31186cf161e44440f18ef28f9b0014807818b27e51ed67e584fb1fa91e9e0028a6903d201ec99384230c3a3d2c03483410f9a1e9c7dc8fbb27163ec47d686c3051a03f499887b511391e9e3d380691faa3f4418c829303b23cfa3e6c7cd14d207a403d9327084618741a0815714212c664fa8a5302a6282a508d019142229fc58b8b190a723edc98e8fca9e973d2479d8f4b00d60a4c361821d0fbe477c4548895273e1a727a3c6ad097907a60ab855d03d13cfe97980fc9df7182c9424eef831607644f44a7b8af216f2465c287246d1f3603d84230ba64a120f4c0050f9a07a49928ea9279e10bc75247cd80f2404c11c901483d307a40028a690f9a090480a47cd80f640442118fe92642187498a87a783b24c720f4c00514d2055c3d393b52762076446587cd013a07a4217901683d30f240ec818b00d24f7c7d981e906260a1c3e391df0431232e9d8818b13d11e9e03d834120220cfc7f493210f4e0c4c0c5868f83b229ea0abc0af119606f47778ea102ae29a434780051df608e47558e9f07921b3c523873b14ae0f643bb8eb10c861c9c3a086ed1d5d3bee7498e9d1d4a06f477ac7b71d413bbe46581570d1e29a477780af0472505472694151e853bbe0de81b9015e50540028f3f1e923cf49cb83c90d9e282c5238a571dde493452a4eef83c2291c771c39d03a539960ec80af1415232e0ab88cb1d4a29a47498ea909f21a3ca074e4d80da393479d4e638be21012730cf471e7e1d147a44e519e76) (q (ReplayFast.packedGroup 6 0x1f3c3e984ab27ea1fcc2c180f9017202ec74540b98b2202e20b1c7dd0fbe48bc3f981ff058217c435d865c802342fc7d180111d16012c1328ee100d21e1c8b7807b115246ac22e8239202202dc83784f502fe0904143910d062608640b187e09153468445486250a37146c83748a98f0e45bc7d182651dc201a447488a911d641ba454c4f500f63b848d090bf050e24e410e93270fbe46dc45486c51f72171429d882c91d31e1c8b7807b1f460994770806900223a2c02591a1217e23ac8378287043a1f743f09211061a24e405b817f13f6452c47481b7268243f24fdc3f71f6d24e62128f4291d7146c8d047879f46099477091a111c601a485f8631244a1e1a474ceb31e6d1e1e3c3918c8a3708d4758426580223a2c7d191a104ca146c471d06f046a08e47f5451b816a109412f90330a3645bc22b845d229646ac7a586251f75146e10b825f206618c455c87a7048222548d585f90c9a3ecc8c64265a3423e8c0088e8b04be40cc85f8265221a08d4120906f235601bc2fc851b22de149c21a84f914a5146e28d882d1e91146e223918c84cb01d402580b702fe03047d190bf068a1d143a191ab237646fc11c860920de0cfc037831304ca1f843f1830d107e0c448db862b231a1e1c8b783e7202213d40b0851b023a452c0198fe913051e1e27c842f08250c46319893884cb0864753813785123d248b7403f847241ba008cfa323420044770803f026e097e11d823f1fd504de03a80cd217e40cc13d804104c228847f4914b00a202dc0bf825f221a09040db91ab1e6e21ec2a1811f0faa1ee409b425f80a24d043a191ba819f18149389207278500fe8d080b5084a3e8c85f803f20de033c886823b048240cc8d5804104c217e4312887b245e225c326814f8d9e4632067c34503260c4c19f89f0807f033485f823504624434819827b032609844f54011802202d400880bb1f4601a48d0803f22de149c474403f819a115c22e914b2356463425283dd0086122473088eb141a27dc415814f0f0d004685f80cd1f464684008803f0a4e01ec05b804f009a40cc13d8f3704c2061c4f5403f9f462c642a6853b13f50056120910c802342fc0668fa32342004479b804d036e44341e481d91416282400a839b07a20e1c13e4015a17e3e8c0ec83c9141200548198d8f1b22280c132825f007e474472f823f229611048d5403f874a0ef41dd83bf140a281c50c828d062220643ae4015819a07e4130827b1405004685f80bb1f4601a4066811f007e004411d903304f607b413088e3019e1eac00a4ff380a2100a7a1c4571e853fc62d293e09fdf0d5c8a54ab98a5a0534205852709f241bc886833f03260c4c55c4feb9d6246aa7dbcfb71e6d3fa621d918c9fcf1ee43ea4fe58e8a46aa7f0c1b11d613f7e3a291a09fb705141d0859103a53eee02485f90c9a225c908922f24ea49c4240825b26553ede3a281b722193ece36790be9e9746343618f49896a46da7a1d18d22963b8473190be9d631d14886421f8092087c0ff4e638c4a398a755c73f23753aa62128453229646343619330959f0ca456783f89d4b10942259011235512a63c2877d079a1dca252c4a50ae612a2750c63100e60a248364a118c4610c4888883b24e6215444a8a109d270a9431f9222959f088c0bb4185a6ca39820aec11f030a057232fc071274d055e3219244801f197c0078157000a3aa47528eb11d2601c42128239046a3aac7508e9f0c461b3c9778ace9d63197c7548ea5001e055c2128005047208d47558ea11d3e188c36783c9159e22643f982c105024ecc39d8eb09ddf0d841e84ea9801e197c0ab845d1d56116c75482350e8a3a82757c4d110a62144908927326d12c3e090923e95a71b3c3618fd081fb0b2418140fb84ae17ba005c0fd001603ea461c12b0065197e00782350cbd1f363e691108cbf0014569806d001e055c2128239016602d47a1865f08c22c3c7a58fe11dde3edc817862d0e6e4444816883b10aa3abc26a8f492062230c8144f4b80da188c3679111107649cc4548895266219347fe8fd90b8a17d439d8fb91ff23fec7268ff6961f3f347e28fc30c461cec3a09111161e49cc7a5465f80da001420581f3084a119c7ef901d1f961cec3a086230d9e409481190272222190c4488e4d1076197c81088a91f713d0e0ab80b50166003c569806d000a102c2128fe91e863bdc7d94fb9851a1a727a4d02b262e3bcc19a4eef9dde3d227dbc33702ed02e615d80f904b602e40784f438a5a001411c8235016602d47f085af034a403c4fe4ead8bba1a12569c00f02ae10940028f431d5a2b4c7dc85f71f7608d43678fdb0e761d048059009201a190c3768e4d0e4e3edc8034fc18cd23efe06182589f77001436785f7001e055c212845b0c8a3eec11a8fde9f771cec3a090252046409c3768e4d0e4e40847dbc75b0c3e0a3435092330c993ab60078ead1f6e08e48014fb7801e055c22e8235016602d47f081a513f614c44fc4ead801e191c7db82351d593ede0028f43001e055c22b8fb71f753ef603494129f771b3c3238425046a02cc7f484d510aa22643a2873f25063f647f58fe72662393430f8fe49f733ee4801846520013ee622d845d20393d0e0ab8f431f8e116c7e54fb7816a055a7d9c745046a3f0a7a1cf43001d3ebe73084891ca13d0e11c82351f9a) (ReplayFast.packedGroup 6 0x69c8d0464983123e8a2b6c455080914760068e47007f10cc8c64015a63e3ef2006c00d007e14748b7807b0096005488681bd08b602dc8c68241235642fc0a7823520de18943d8810f1dc24ce48ef88950c9a10f48a5934323761f7c98f87dd245e01ac143823b2066232c7de80031f4607fc28982e525f63cda28ec015221a15b4311851c8adb0054886851d217e1ec42b6807900ea41bc770933923be2254324456d807e012c0068015221a06f485f856d016e08d4087906f231a3b8421892a68adb1ec400690bf084a11848c6914b026e15b449c88948c93463409bc6cf0862193201fce8b002a443485f823b048208d481991ab20de17e4130862500821f3c3e9922f23be1fcc44b93391dc24634367864d057e10c409b4015801a42fc3248465231a005401f8e8b047e28dc819827b1f4609849b588eb144245bc0288427229528de0a690bf007e3a2c00a8649068a08fc11c903304f641bc19f82610626287201fc015001a1924232804b11d63e8c01f8efb229523ae0d9926e807f192411f90330092181400a800d047241bc01f8345029a0c4c3e4833f0fba48bc47181ff1e6e0d4c0dc89f0802b463432490bf047e08e4057903320de23ac770810f1d1609ec13083c9146e452c252801509122d2c1a7835316822d1c529c3bb23a528de3248efb001923ae8c6800d0c9200fc85f806b050e4c741e481d926e63e8c475936b0c1645bc8a58427254d280e0ec8b048c9346ac324918c93f74d1c88849efa4ea48143264649801a1d048dd9343229642fc01f86cf087a4cc444a864908b645bc2b689398f4e41ba2b6c43d217e1b3c0c28e8b26622254939911100da15b477046498c9240cc49c823120dd24e685f800d0e8246ec9a1914b007e10f436781851d16012c998889523be398c3e48ee11f4601d408781b3016d192601f90bf001a1d048dd9343229610f43679331112e48bc3d88049044b07fc16b8702807f00346c9803f2356192430f8623237e46dc8b7822508b612d40d98ee11cca3e8a01fc00d217e00fc11c906f0c6218ac8b791b726d612d47d18ee100de0c4c1438218807f1f7c98f803f001a42fc318862b22de46dc9b584b51f463b841438fbc80830104130927091d7003423290bf0d8e46dc474c311237d238e02382df03fd215e27a84148f9301bc18993be8f6300342fb85f522964d0c8dd456d9f7608c4819451b90be15b2132c56f0a4902e607484a48023059c095400d801a02e4819400d801a468485f81f90022146c087918d1d1609ec02082610f9245bc217826508c646ac2fc86cf10f6188c3c3d22f112e1932132d1a1001a146c8c68011021e07e413d90bf1d1609843e4916f085e01441f2878712aa3e8c057826503323cdc3d884028f93014422b84b5276e42fc8c691b70d8e46ac370844716bd146e8c68ee1002246842d791a10a3601ac471451b8f92146c9e091aa8a37468485f84470d9e135442891df2672146a3e4d0bf084a115c231916f1dee46aa3c3c14d234245bc29384f9085e2d6a132d18d151a111c21791ab22de063630585288023003405780111f4646848c6818d2296468421d80111f46003400a810f1dc207640598a7e802b452c0fc90bf1d1609ec252826109122a3a008d14b001a468485f8011002a3a2c0878ee1231a10ec2d78787221a09943e4825e84cb01243029211245e22740ff8f3705ae09949754787a29646848c6843b0f0e08d48374787a17e398c28ec2412355097e1e481a503d5005685f80490c0a098493887d71066005493a8489231900567f491a08023029c006d1a1217e00348b780b92066004401a8051009a012c8a58f371d1610a42728261019d00468d0800d22de02e412f91ab0022109421493b7229500468d08011001a45bc05c825f235640cc00a86050c06452c8dd84632681005612f91ab2066215c28e8787229604840248f37113a20d43c881ff05be005242bc25f235640cc85f82d710ae06ac0d88f370612011430481ff0f9e1f5c8ef8833237e22748a5846304720c4483791b7115301cc3189352913b13949e1485780ee02dc11c846320de452c02481ff0f4e1f3a3c3c07710ae1f7441c851d229601243c388350f2207fc132823920de01cc3188ea713de104a132c1ab0362099228ec4630a3a28da42bc077242248bc3c3914b08c6147405b81ff0356011479b478780924f0c2728f370356052a28ec07708c602dc12081ab04cb443416f8f3684bf40cc75885f9086a188c85f823520de4634367889d0c9902e612f91a0801b468485f800d006a0144027804d0096452c8198f371d1613941308fe9019d003600891a101723b841f38077217e0994837800d084a115c22e914b235646342fb86250d9e19340c288971d1648440608fbb07ee40cc79b81f123b10036132906f00ee42fc05b817f035606c479b910d079214748d5823f2066463425a82df008a16bc8db82890c561b1c16093730fe21fd4006923510ae04e42a184d48a3b01dc7f080b684cb42fc1328239231a46ac25a86cf088e1b8452b4265846a443422e8fe4817300448d080f3017211748d589390a3502e603b80b70362443405c8fe482c701ac143862526e502e685f8077016e06c488683c903563cdc6c982390c6e404411f906f0a321474819806b050e0b7c0228163270e170c31581ff236e))))) (q (q (q (ReplayFast.packedGroup 6 0x203c0068e47017e3a2c286889b265a1a62465c5f90c3e1b143c380408f1b00dc0308092850b46dc05e91ab1cca0a12358c12105ee052a142c28523421ac4996889b0a1a02fc74591b7017a46ac30f800d1c8e4cc4326914b0be201745a0878d22dd0a16358879923be46dc0068e47050a41bc0328649217d0a1605e91ab0e8a0a12358c5c91f46143405f8e8b236e02f48d5861f001a391c358805f101f0194033906f012e45bc8c686c3030a452c55c851308a6404a358c50d001a391c05f8e8b0d3300dc04945c98a1a003472380bf1d1600dc031933d0d3240cc0068e4700c6143405f8e8b236e02f48d5861f0f364cb4908889b231a2d042e48e6122de17c48a5805d0d6244343a291a10f1b3aa4a0446b18d3240cc0068e47236e018c3cc91df045e42fc324906e8d3b44448b74699801a391c031850d017e3a2c8db80bd235617e48c685c9806e187c36185c78d62024a2e2c61900ba50222d6c00d0272391a286c00d1c8e02f409c91aa851714342838582817f02f48d5800d1c8e02fc09cc44b231903e609c81fe817f46dc05e91ab0c3e003472380bf206617e407c90bf0d8a193444d932d012d03e605e91ab017e40cc2fc91b70c3e0a2c07c932d113611d6732864c851705fc4fd916f001a391c03180651f4641bc0d181a1234244342898ace81f303e408ec00d0126391a05fc0f9001a391c05f8ee100c2024c05f8ee1236e02f48d5861f0f324cb4453889b217e1b1432685c51f7102fe02a89fb22de0f9c0f88081018200cc07988cb1e6e03e406691b7017a46ac30f800d1c8e364c8c690bf0d86065404b932d11364cc4326914b0be202fc0318fa30252203a05fd1b7017a46ac361861f001a391c79b8195012e4cb444d864d0b92171c2e2879d10aa1e64453879b023a363c05f878c850b08bc88640bf8d3a134426a869905160a1423a85ad0ebe02fc46a48cb80aa27ec8b783e703e2232c7708081018200cc09289fb127245ba465c05501f242fc0068e4700c246dc05e91ab0c3e1b1414680930f3a4cb43f9889b057e4cc4326825b229617d472f8301237503e64fd916f001a391c6c98001006a000c01d803d007240cc8a58f3716b63a9477091b7017a46ac8c686c30c3e003472390bf0dc20a344658a5701f241bc229931f045e46843ce8efda21a069c04b4ea58c320304040923b024a203e40786a096b7463405e91ab006a0034723803b206600f48a580391e6e2d6c8dd85f513f645bc8db861f0d86193444c885509a21354240809908a616bc8d04b5b8c320c0420480e9042927ee0068e4700ce46dc05e91ab0c3e2d6c02b914b0bee27ec05e91ab236e399636290be96b746340068e4700ce46dc05e91ab0c3e1b0c28e91110be217dc41d914b10aa29a626884810811147630f8a68817b02f48b7851d236e02f48b790bf16b63a848374b5ba36e02f48b78629001a391c11992b720651ec602d934082c300f494940bd817a42fc8db800d1c8e463436381610002018c0328fa320de4dac3d891a10892025c3cd8efd242248bc8a58f4b231a0034723936b234211240f9808107ce2d6c7a48e8b1e6e03049ec4161a17e46dc05e918d0d8e020431b800d1c8e399479b8039146e023c3cc879d23be4fa43f9864920de3ecc2128ea5089210fc27a91a122964dac3058fa3023e058418794092446015c02e82811d1640cc13082be9f6746dc85f800d1c8e399479b8039146e023c3cc91df0c9241bc3cd922f231a1b1c77e914b1e923d2e11990329e9318144718f43846e443277ec79d10aa463422a84d109021f92732d18d001a391c77b8e65006a00ec01e90332296183477dc45528113bde0068e47089210fc7f791a09ccb42fc8db918d0d8e003472380930f361e643ce921123be215477b8e651d153bde77b805900b640cc5ad914a9def13442408489229615b6305856c9ccb46dc85f864920de07cc05e808107ce03040298033024a24e66c981cd0d4312b49c746498c564d4a05ed0bf236e00347238ee1017a443432491df0d4208dc837469f90aa1e72324c0bd221a0cd40068e4700c21e64049808f001a391c28e916f146e3cdc324914b06ae172c8d046498a3a45bc0068e47088646849b58648866b0034723803b047a40ca05ec00d1c8e42fc8db80bd000600f401c914b1e6e0d5c8d081a7066a1e6404b85cb8892463219ac00d1c8e0a3403093fa817b003472390bf236e0a340308eb30f361e6491791df24e6229c350906f0c720cd48b7869f017a172c35d823320660b7434a91ba866b147419a46a18c56224a34ac2e11cc90b76304865c817b42fc8db8d911b1e0a340068e4712720184759879b0f321e743f993f5001603e405e93cd23be48bc745859d07721a543af9387119a41bc119903327ae452c30281ff05ba0b643c7469f801a391c03090bf1d6646dc3ce8855084a11648c691a10d8e3bf22e5c69f0b961a8249cc00d1c8e42fc8db828d00c200dc05d89391d6700347238093011e069c0c7819b23423e8c79b936b06ae45bc216914a9d63181493a4e658c0607fa5adc60526e12d1e3148b41806e4a4a23cc4790cd92c66164833c960b4dac0e341399fce04e255cc1a323412a3e02b93b6951b18ac0328293012629fe954821c946f00347238183033a3e8c9b591a092734fec3cc47b1801a391c11b936b221a) (q (ReplayFast.packedGroup 6 0xfc02d809920de182c8c68ef7121e3bec8b740bb817e46ac01f805b01ea00347238ee1017600dc0308403090203443cd813881a3003472380370f52034207ac425013241bc0068e471dc202fc8d586250f1a1e648ef8893217d02fe0068e47006e00fc04c906f06ae468405f916f0c6210dc94940bf807e182c02d8efa807f0264837800d1c8e3b8403080bd1b263cdc01c803f221a066c05f808f0f3603d49088fa302ba170c318862522de46ac042936b23420a8c8a5860b08aa4c9c25884ab0a32160c08a8057093a1012151c039088622720aecee1001a391c030809920de3cdc01c803f221a066c15140bf9e6e0034723803f221a066c04c906f00723b84030808f0f32477c0f28ee1001a391c030809920de3cdc01c803f221a066c8c6808f01ea3e8c3cd92110b8618c4312916f23564dac8d0844907fa02fa07ac79927d2477c3cd81ef0f920c4c08f85cd043203d40ae43fd87fa46ac0068e471e6e00e404c906f007e443477080610336023c3cc9273121e45bc22a89f5160a44348378fa3067e0c4c51e43fd801a391c79b8039013241bc01f910d1dc201840cd918d011e1e64939879b245e112c92e890f206645bc30c805d07f90a8e047879923be07969c390be807f3cdc01f91ab217e0264837800d1c8e00e4770806126721f8c99681398272024a01fc00d1c8e00e404c906f1dc201840f28a3722de18c485f93870fc64cb401f809283cb003472380391dc20184047809920de0034723823d206600e477080610f361e6490891df217e4e1c0a785c30c6246ec8b78609054646842e581e4854702f422c88e883cb00347238039017a22748a5845511d102fe44e914a813302fc8d580991e85053e30182e5011e1f440ff4099817e46ac0068e471dc242fc03081e5206600ec759879d0f9602647d1818f284502660068e470342020c05f91ab001a391c85f81e5206600ec77080611d661e6c9178695237618240a78099017a18fc0f9847b05be3cdc09082a31d1609ec130811513d50a8e28680532296087e302821e83cb02fc11991aa829f02fc8d580991dc202f431f817f029e3e8c0f2914b046e44347a5800d1c8e182c030803b08f60b7c7598f370f320d5c02d927323425024212845526ea45ba0f2c0bf235600347238ee100c207948dd8f43001a391c01e8eb30f3648bc34a8f4a83cb0034723803d1dc201840bf80bd0c7e026405f91ab054602443ce87cb03c90a8e30484250cb9079685f80bf2356053c7d1817f1dc207640f283c91e85053e0bf80bf235602640068e471dc242fc05e863f00c2364c0418237221a053c911823305020a8c14e90330076023c3cd879d245e1fcc34a91bb08f60b5c16f8f3702420f2415d82611d16072c1c886f105a9143602983e525fd11ee0068e4700760184047879b245e1a548dd86090f3249cc0ff85c30c0a452c32e800d1c8e018423d414f817e46ac0bf80991dc202f431f814f1e96003472380610076023c3cd8799245e49cc0ff85c30be218148a5865d08f71154212869c829f0cbc199800d1c8e42fc05f91ab046e44340bf80991dc202f431f80611b26053c1c8829d046640cc01d82e1011e46ec3cd879905ba48bc939842508f6170c3029111229611548b7447b801a391c01d80bd0cd249c4020825b1f7e3a2a0a7c38102ca02fc8d58237221a020c0068e471dc242fc0f98061029e452c1f2860b046640cc16f8f3700b6072c019847b0811053e0068e47046e44340bf803d011e1e6c917823320660b7c3028f370082072c74540bf817e45bc2d6800d1c8e3b8403090bf029e452c01e8093231a1b3c2fb879b242249d424193c30b161e7442a80991b1e364426a85410a1a046452b841714d514362c984d910d5053e05e80bf22de021c2d68099001a391c77090bf00c2364c0a7850d2342114c8098a5709560a2c08a849d0ddf015c201450d8b5a0034723850d0126053c3ce88550f3648bc3a2873f221a46ec117903313f63a2c8c680570c2a29a2286c00d1c8e00d401d9033045e186488683fd9fbe05862299408817f42fc77080bf2296053c1fe40bf8c460034723843902c102660068e471dc2018435d850d017e02648b783fd801a391c03084752066188c21c893909021f348c64099817e0264745805707fa1bbc8d0885188a6100a377c3fd017e026474580570e7e4b348dd43fd81323a2c2d680bf07ca120424c849d231a21441fe8453234202f46c984b10d46160c95686ef1d55214604386bb017a00347238d93202612c435684f5051613442c183f92342214442c8519061e4fa43d18fa303224cfa04cc5ad017e1aec85f800d1c8e00dc04980990f3a120442a84d1231902660068e47006e024c3cd922f13f640cc1178099221a114c7ef49fb8bf2010249cc61900ba102205fc6bb001a391c8a58445007a17dc049879b0f3a4cb4908922f10aa226c9e193310c4645bc05e91bf231a452c2fb800d1c8e111405f9033045e44343a28741234246ec35d86ad0d5213541fc85ab268a1c0c407c7810b930eec8e840bf801a391c8a5803d03fe0b5c37e80be8a1b02f48d586db237d11d63118439007617e42e34285807a025205fc703237502f68db80bd235614341429033017e17e430f8474817f17247d1850d017e3a2c8db80bd2356187c0068e4711364cb43c68ee100fa) (ReplayFast.packedGroup 6 0x40362c7930a8927124c2b385b0a0170e7409681ce8ebb1a5c3ae5009858e0d2c173484f8b0e20462a085b08ffb039c90547f7819a401a2b5c2e90fee1ff4408884f0ad613ba347c5950d1d401e12682b504dd400e23b84a09fff0d8c83f425d86ee09741734ffb8d5a041c25f4ff986d2071a7fbc4d90a62140a7f7c59f0b79032e23f80ca9fd719fc33d85ee9fd3166454f4fe7875a1d7a7f2c0e516093bbe1dd8eee9fc3041c15349f593ea2c6a7efc3bb1f7b0d7c1e84fb98b2a1a727dbc4d9119314c438984ef11921d7a7d9c0af037d3e8e2c685b89ea3093c08386b7078a0ab27a5c6390cb93d2634b8760819704040654f438406090a79bc5bf0b72168c3bf4efd890613aa77dc61128111d2e323874a9dc3078461249f593ea07847708c249def163c8f44ee194d22962759c0e902353aa62c78ea89d571dd42df4ea9a43e074c02980dd027a00ca4fac9f517f13a960e981bb24c13a4e1d8859b02b61c5c0ed831f100a1f0a745c58f03a539962ce868e94d30e8c5344a9f8e261d7a4fac39b13ea364c54f42958636076414a4a9f953e30b2723c16b1b730dac05081c49b270efc8fd4d91828a0c1a6c7c77d07b12d061018304953f2a7c4fa839b1682296407281cf036e046a5a0c59d07720e6c1e883bb168230945eb8bb30e2a0d2c3af88cf18361e4c2a08bf78dfa1d225adc41f0bdd2d061cd8a59028a03940e74b17840609e2583c6fd18352c16057811a9573154c93048af8d2e22ba54fc40701ca296224cc5d7093129ae2c78a0a93eb27d456a4a4790c616c24fac17f03ba077c52c8a4713e929a62c785ca93eb27d42c78bf6948f291c6124a61810a4882523c0e5080d22be4578760947b31bc0c48cda94171dec98549f58746172c5238a0b03ba27d251bc3d1070e09e2474c16b0065238e3a488ab8f26233a3e6c3bd07ad1f2e09687a98b1e3b8a3c6c7190ebd1bc60aa831e8d3b0ecc347c7150ebd19a61b583d88b9b21b446945cb81ca07522d6c2770a1b094c34244b180b64a9224cc5e50d0911ee11182a6880f163c90443fd8b1e075219ac3bb06c20f52151c2a3066a01cc0388db8866b0a8c6ec806f1b7d0a8e031806500ce3d42020c60500810a460d592fa83cb11749e740f780c2023a05ec053029500fe03e91d8801b079408e800d1c8e00fc01a803b007a40cc8a5860d281100fe14880bd007e12d48b7800d1c8e463421980f701250a4605e803f096a45bc0068e47231a10cc25784b701ee04746c9879b0f3248bc939890f222241bc2e181f300fe08cc11b90bf20664434020803b03fe3a2c16f80c11e6e014c0e691f30b06049401941e581ee047401f800d1c8e10940f283e508aa117c8b791a105221e6c3cc922f24e6243c888840f20de170c27c81f300fe08cc11b8fa3217e40cc8868041007607fc74582df0182015c8ec8f368523109407b800d1c8e024c08e81e508be4684212800d1c8e0cd477e428f80fa048491d421f8c6208720f2c00d1c8e452c01e811d0cb2109407b803f017a12dc25a84af231a45bc04992930f36170c3189211245e49d48378489046608dc7459033221a07fc34a88e305ae46ec79b8705039a497a07bc0bd007e003407b8e46823b00fc05e800d1c8e047407bc06701ed047601f80bd01ee0034723811d006a00f48a580391e6e00dc74581e52066186410f82f704be24e210fc1e5206600fc05e800d1b26092403f821e84bf03bc10a421f81820f940f88033024a24e424e8499254504760068e47235610e431192b50239079e03f8e9283cb003472391ab03ca45bc21c8623256d079601f84b5017905761d782990fda1e9209cc631256d03de25a916e81a3101c9a740bf80aa046a05dc4e9162d026627a830f153d00fe0068e470176452c01e80bf1dc20184049879b242203dc01f80990376468406893c3035a3e8c0ec817f0f3a1f2c2a081e6813302fc0068e471dc2018405d914b007a024c3cc91df013241bc0f280f7017e00347238ee100c202ec8a5803d01261e6c9179211007e026483785c30c4a49d48d58481047a40cc938825b217e01047458053043e00a408c80f081ef44340068e471dc2026483780f70342057409c8fa306261a3a09cc0f7027205760068e47221a068405f8ee100c20264837830f000e42fa07bd10d017e00347238ee100c202ec8a5803d01261e648ef809920de03dc7d1833f110a0c4c9de916f235607640e28459160d03de88680bf001a391c77080610176452c01e80930f3a1f2c01f81af234203dc12f90be827300fc09080bf001a391c77080610176452c01e80930f3249cc04c906f02e605dc04284f522de18c420940f78b5e4632068c0bf001a391c77080610176452c01e80930f32477c04c906f0b86079205fc00d1c8e02ec8a5843f231902ee01f809920de00347238ee100c2363c6c880bb017e46841ab91ab01a240cc01d81390bf200ec31280610f361e6491791df10f607fc4559337277e0b1c1cb828f052203d640887e704dd034604c906f007e016c05f91a106ae46ac312800d1c8e3b84030861912720584a04848122de10948c6890f107621049498a61263e1e8c00180f703be025a05fc03f01a246ac8c68ef7017d03460068e47089a02fe05f800d2706391a05fc09920de00347238ee10f32477c05f91ab115642fa05fc79924e6))) (q (ReplayFast.packedGroup 6 0x1814024929fa53e49c2964c18f012d4ade0328092830b10f40c252b58be61932959c1890f414aae4fd92a9a36e0afa5a3c433168d4a9e360929985124f9432440418092181494c8040a547110408e5299a40e49d2949c3e709754a0e1f384b8a4df02cc08e525d896a0aa292dc42b023949161b48242a4871b1c26852378342025a526c2770d151e8603287a10c9128ce5199237143e0ad4526523785660adc5134a33943628cc15c8a2ea46b18a494948f38c0e1a242ee865c8603016418048f191e614bc47852338e0248c62f2868c88eb019c23a482d80e620b2912c4b5022948660338412a42b1994956521380ce069c04a5205861e3a9a8fec427023947ee2ee868ca3b3112408e51d780c6060c0474e519ca249d22e3c0670d9617cc21c86230b8d46fe93a929d012546ee451883324e946de91787f0a357019432451a380c6060c9ed51a1851218ac03282bf252e0872261c3e709851e262128788a31b02cc32d846aa2df02cc12347878f0e21ea8a5c22306c60922886c6790cfa17ba87ac8051041309e0fa81f3054d0c061808c26a17f0954156507f8bbe174c382506f88ee128430a87b1281240ce07681d68af315f42bc8524a0631694a0684c2a05f44a4713842d22a540b60f08908a057109c21f8df6a04b088c15548e9820a108425e411d91d22c6c08e81dd15a9408e2e985dd20371a343705017874203341fe4fdd813a04627c3c28b097514ce95493be823b04745fc44ef89b214cc2774ee18772406a474c11d163623a47708bf89def05141844edf81ce2c12616cefb244d30ae040852a984f185c10a42af8d6e0aae157838705551e961d087a4983b041c35682ac91d304744748bf89193166c1dc84d90b161bf44644bb3844e1384379833e953f1dd44fac6ab183923a654f8c2d13ea23a4613858f17ae4e443818bb316c230a458382b920fd309e5eb835117651b4639286d097470d441a68ba28013088c00482a8953f2a7c96a4c218c1a085260bc58f15712a7e54f8b1b07561674613852d11561c4c2a98c2091571d7c4558bf6953f2c6c1d5859d184e0d443ad92d50a5a154c54f8c17119e1c4c3c98b070e91309e5eb8bb297ef0d445fb4c238e263fda60ec3c50ee123a61b488e897af163c8f548e986c623a25eac3cb239e1d7a54fcc1d153e305a474c8e916352f4e07381d091d30d1452c858f015e04640798ab9176630845c68bd6852f1634986411d963627d408e829711d12e361638e9291d323a45b04b5d83ce0462474cb8d16ba0e741b583d1070a2ecc0a28d91039e0c0c0f8820904161bfc2f58a59015e035c0e381bf0ab2059c4744bb18cd21d6c3be4b5d86d649345ae8bb0971b07245c686690ef61de461583b90b3a0e5c1ce8a551dde2e4476f8bd4971b0e741b58b8d17a63e1c6154bd3953630b25c6cb8d073a295477783b90b2e0e5c0e48bd7204e09345c8412b89ba04aa5c6c36b0392308c1ec8777184e0ee42ce839d072e29547778b8d17a63b7e1269026852f0a5c52c4c1b8b4a10843844c1584460cfa14bc11d163627d414b8b6098271de43344b8b87320d9c1ea4b5d87323bda5acc39d1ddd2d161b58299873a4aea14bc669073a0a5c3bc8c2d14aa2e4415a80af053120467cc81d91dbd1fb634b868e8da305b419e468f877216743b042998b3a0ee412686970ec223443f6829901e604622ddc5a30b750a5e1ce829716ba1ff45ac8b570b16204443f91d506d64aec59b83b51dde0f445a283bf0d1e2d8a14bc2970cea1ff4609429798360dac812859725761ff45c583b5056a09347c38c150d2e1d8446887ed0f2a0a5c36882170c8e02bc12447fb8ff60b9a7c3c3bf07a1306e60d8c251766165c26482f117220ed44578c2d1b270efc8e848118b2e13244084c1b98360b5c38184810d761a2c37e91bd0d76364c3be4c0f877e1df252ac36b25751e960a281ce85e30ef48e8411d963627d480b8ad503be2954203811d0f4a2d8208eca59073a27d458d901715aa077c52a858f204616741dc86bb0ffa4c2c3458c0f0a5a0bc41de83d1068a40ac3b0902f119e234c40287930f8a40b4323835f17ae1c540a88323023a076c0358fdd26be4f1c2888f86a05b0d14816502b877a1aec345869120621b1c361902b216540c634883bd0d761a2c85186c522fe40ae11b8107055d0bc658d901715aa077c81182f10d2e2e42178c9f51636405c56a81df14aa0e74811858f080e074c3fe930b0d761a2c029902f1f820bc4818903321d50bc63ad86bb079a40ac35c875907220bc4091814aa0571aec345863b20560032826c5df26b940ce35d83d120fa1b3c87f8633062217549645031869e0f441dd8bd6a05f405c4fa8b1b15aa077c81183b90b3a1d844678793073a29542c781d30ffa303c29686bb0d16462481791090342062c7218f9f00ee48841dd83d0a05f1aec345834521761b3c816c74d20570d7c38a8bd6981f27d480b8b1b15aa077c96a8a55a0461d6c35d8b5d14aa1ff460786750efa1a2c60c85610a8e468a07ac24d01e9409e3a88715058e20643af50258ffa303a811cc25185a40862c79018959b150456648af856a22ba80ec74911561d7a80dd1d703b5405e58d901714d630a280cc77926b5405e61281df15a91e9633a8a5901ce304a14ac3b103920dec3d288050fda0a5280ac58d2615) (q (ReplayFast.packedGroup 6 0x2a1e5938a86a8ff51fc5e054af8d9242aaa56c0eb2957050c0e754a9865a0db23fdc3bf0ff5529e014802302194f5e8f993d70b055296958802d0219528e25a8466a94307dc017802502ea0d0aa4fc245048602d432e54998b22050ca4c546d82ca51b2a4ec15b25a5526e1c982e8a93303b40e8549788fa22caa4ac4871821524e0109436a5031904940549189b20fbc275548f826213ba5f6c3b107722fb2a46c24d072e1e3aa15c2c7069250aaa45d2030cca51eaa44cc3316de19d46255487805600940864bcb8e2e14c43a4431f86920c7a5d6c6fd18791a0e103868304f52e9e5e58ba717592f2e1a8834b17950b46168833a85cf0b1c17354858ade1e2aa41c4df0ded520620b846ca8ff0d1c5f5547d83e207cc122547b8ba61ae2a3cc2cf06791fee1cd83d686f71fec1bd54778cb61b9aa3ac6ed0e51509e1e19426a8e718dc2f754718a622fda5d3c34d174d0b6e8ea8f4884d70b6c135429d87160a72a37c6ad204951b616792fca8d70d7c1ec437786ee0b6413552d387661c64969878ca8d3183413d54678c121c02a32c05500a60c0a136c39504d9518e32d824aa8c31c54471545f8bf207fa010c021002e03c2327c64f083211aa60cc4251d612b46568854d0a8e3062568cadf0a862b42593c15502a22c9aa2ec5e50bba1cb2460c60f0d0d202640488c0a8b7190c396429d8eca0a7214fc29f072151660fa81f3055142fe99990bea8af169c3b94e67a0fa3f0c1348e66853b0a7419d46b58d661ad42f750bf855642fc1158032a7b71d5c9ed53f38b524fcc9b394558ae611fc9f34c398a8e30e2819c591074240caa29c6ed23fe1bfa378c7170de151462e684fea89f13742c14b5b897e12f423e8b5aa89b0c0c30b8306a7e716a435493f2a89711f425f4179810a05e2104c1470411512603e81729d6b0efc75a5447877e1ddc5c55445890e3ac236ac64b0da9510e3208728a8831c5c26c853102b6140aa1fc6430e513ad63bb94148ebb0ebc3ae47718c7e1ae2357c5a90ee21dbc35793c69d2b3ad418b8e94a87b10ac70a543b873e052407581cea873105c2d284b8a86f012c05b53f18b4a4fc2a1ac6350e5150ce00c810ca8630edc7f442f385e60e42a17c07702f1413631d904d0e5150b64028320a5bf092c122807925bd4e3e33f938ea857054418f54298b4a0f0c3929424a537164494d54278e4a1dcaa12c6a90ee51d7638a875ca8471a0413d466d84ae19b29f8d3f10a45508620b84688413082418454158d525052a0fc4170979145e3558516a83b07dc9fb541b891a433aa0cc58523d5505e02a80f0a82b16a43b8533382164cca819c14920654b96974801725c9504e37f8304a8231bfc183540f8282052401945178b5211dc2c8851709714ef632d93bca81b185c37f540b88b612ea9fdc38b070203ea543cae502b62a1a9fcc38b07020c125f1c13f0065130e1f484c296132aec5f18153161119b623e866ca7ef0b2c01953f388ee4d9a9e3c723278d4fc62be84b88de7190439645178eaa493c2c186410de6145c39653e980ae11ba9f3c1d327ce075207dd1f901f60e429f3c05301e14f7e0ea81d300a64b929edc2cd07214f662eb85d30e594a0e1f49282a7af1bcc2f753d58b521db29e7d37523d94f36063825885df0bbc1c853c78e3a17ba9dec223016a0922351c6a30d4a17ba9ddc3a103a54ed62d284bea71f0e7c1089387849e09e2457c3b7115d097e029825e829f01140a7432388560c8a9adc63126b51ba621886e8a56b189495a5213886e484a12ec39704b91476218851c826f188c09b4e63887a398a003c065000d3d261db8f48a69b11dc9c751ef8b2647ba97fc6032699475e03392fe8da30f0c3684d918072475a5a0c3a11b2122761cf8b40819f012406741e9808e2272093c12703d14d262a493488ea701ac9c346638ea6198a9cfc59d273d1e361d9878ca76316849c153a98b1a4a6a758c0491d614c8631d9320843f01cc10f53a788864ea205dc04701750a4603b82908b970e8c2e550fd8a2a055a0b0c05b02c1221e0388886a1f743f4399873b0e7243ea9b0c61326c14d7e30a935ea027021c8094e5f80ba397a9cfc3b90ebd4bf611192fc8f1b16643c6539b8b460f0c3b753998c82145c211538fa7ce128a754c3a31d514e3607287a4a7171e1490d53838b1a16da9c0c38706fa09e29bfc2b7117947be29791ee88f70f0423d537587160dfc58b537180fe4b7a9b3d367097d4db602d8efaa6d316440ea5367a5d2020425c53658406092a9b0c05504ea08521b9c4970936160a191c03d0bee188c19180950f361e649089273278614c490c43238c4600f42fb85470a7a4db49e1432186460dcc190533780ca4cda9afc05b08114d7603b8121035605e29adc65f26c61f2260fc54d0a9614f460f53558a221caa9a9c60f27754d3617281fe8dd301cc28e421d8dd20872903c605240d4d2e21e811ca68f02dc0de8244a0db01cc83652078092481a9a0c10f09754cfe024860524e14ac601392b0a40f49d49039270a0db18c483653358c22015c99a533d84ea091a99ac49f08114ca63678474a64b17dc93a53218cca1d9436c86b88227014c089531f8c22100298ac8350f46025a988c425012503e630182e501f13be63178ef8a61b111408e5303a3c249c297fc42d22214bce216811ca597) (ReplayFast.packedGroup 6 0x5140e354dd8052006c07854c983e2532233cd41d0cf21b6ca2594db94a6079c12454d9927211aaa6bc57b0b0212e2a6ac3992575534e2d29282a9a30fe412454cf888a449aa66c6dd0491532ea0781d2a98b531489a842d22bd53260fa8278a98f10ac70b54c58872111488c54c38ae215bc96b852508454e2612486e123f6488a008c4dd0021057e9c4815e8cf316ac07d878127e619e471b4e818c8a4432261c4c3214538de1b391eb028a29dc96b4dc384c6098474045278a4e370c71b8e1709fa2caa9a8c60f26a21a32a60c6090c1a0c12a0ec5ab01f65072a5dc5f71059505ea0b8402a8771b749db84a08cf303ec2d5865b0cf2080ca1d53db80b60c229e6c7171f2d19e632d85ab0cf24b5c235846d28960d94125893908ee50e48f5855a8cf3196c37085ab07ce1064a25839906ca230c12494bb0cf24434a5e93db05364f32a5ec3bb077a0fe2a5dc365049609241cc893908de4d145298a5507f1512e2d580fb0f0150ee125941d86ca1e02590c5370a822c82a0dc7930e9926de2c48587136d505e1d0814900ae073a918c5d72461504e24385fd1ca10c1e1d0941d060e0c140f8940ea7ef164425053f3942e4f9e0ef8a00918707c4461538f880a00742f75369a8ba4f643464bf58a922fd2961c0e300650b2e2ed85e90d1900461658010a3f7174c8fd40198032005c08645e586d2179412181f113d149e60e381c5027e05f28f4c37d0ee52f8ea0d90ea95bb02cc08c49e980a62f8a461c1f30485193e32d824b049224e432792228e3b45448b984391c490b461e1871d05a10bd62a582f4836306dc0d888c285eb14dc56e42ef85ea0bba462c755059223123c5c4230bbe13823b3c467048211a22bcc65b0dc1130e736848d210d04262c48b1e81f704242d486a909861e2c25e84bf0ae611fc07d83a101ca075c8fa81f523d103ee35480fb02121e2c2d584bd0b5212fc2b991eb268a11fc23e84c327c20e843aa89e923d200942ed91f924421a343b386e10af2196c80849e98d5216a408489e9097d49161d091f927ee0e428f4d40f00f604623c5c5a90d5204241d0877704261e2c8f44ef786d2084a53bc1c7037e144c2ac44118bbe4b72108c1f103ef07dc53b410982121ddc77b821304221d5420842118eee042477b82130f4a4ba403a807f042147b632a8408a1f3152c2a08a829def50ec1d086a90b52039408281012506073c0a0940f258607c413b4411878a47b49c7820324f20da477b421184064912084c0fb07421ddc35485a902120e141e2821108224126073936894ef17b42ed941288230e8420881450f4a47a4995857309720fe42f2441194ee1044785c1e303c22a2253bd283020204141d085ab1e160524a0781f10bda176c2f486ff08121a3418286e10482196c2b0811d209229dc58a891183be2442824d09f1bd210fc8444f0b874216ac9dd81cf0ae64cac25c93451e1629dc819cb1503be2b2a53bc1e303c229dc1598a789e173c2c6f481951ff32a243d7c1e1159517961b481c704924dac0df421182120f14819410981f60e8435485a90eaa47e43b981090742041c082810125061794a0793bb039e15c42b980e1042212e401987bd0f5d145e2a4811c821316a435480fb07421d548fc87732066145c0858109209216ac7fc85610ab205143d2851501e2012c85fc369037d3fe63bb80fb2066145c0848213028a1e94078804b1ff141261d093e70ae6084494182cd0dda503c1859417039d40ce3bb83a10d524fcc3d282128bcb0e842f293cd27b52b161d3831c8823152c20846f3a0f6412414490f8842350e437984b8841f16242c38c2e81f740cc10785a90d52130c1e18773297a03ec391871d07421d548fc82c907221ddc5628141217e512c1088258a89740cc2d486a9289508467f593c7042209ec0728212841f11fc107503387421d541e182c90722031c35485a90ee652f407d91f90eee2b140a090332976084ca5fc0e5023540ce35485a900ea4a0c0194ac587861aa42d48ac50ee5084e8198212a97b0b241d0814506ba5132a5dc0fb0d5216a41e1877307421d548fc8777158a0504a5d8107217e40cc46d54bb8d5216a41e1877307421d54164839123f203ec5628141018e09642f3803300fa01fc1ad8338a067077c0f18a08958b0b241d0835b289903ee0a480fb041e27a62b993ba841f1aa42d484be81f7007c35485a907861dcc391871d07421d548fc80fb1fd6083c075827a81f70e840a4903301f64cac0e744118a822b12109c9e903c227ca07dc3a10d5216a41e187730592052438e801f0e461d54a5d80fb04260c2c52d8609082152ee00b8019021a038408d54b9833a37a40cd8f0aa89b0c1c376941095bb150456e49f1869a27c20ced07b1bc206747815411a89a5042a5bc59309fd4b461a78a3aa3bb166c0ad81da8dab131c36a4b31875a47747f447058bd6176438242db85b6401a16cc0af023109b61d4859d0ea20ae41c9824d1e92233446a87e9291a209c13682d907951f9e1d683ab16610b6e16d87e69e773cec5e083d906be0dac1ce83d7074a2cbc6268beb15d61c549cf92d1285552d6163948ca96713f479e4f3b873a3cea584c703175a4322543ca87161152c6325811ca94b185c3804bad975a2f02a43c35f06ca0b52a24d487294a17baa19c075286602da593d4a72891)))) (q (q (ReplayFast.packedGroup 6 0x65c55a54e7847e08c411d8895264220aca698d5929ce41b468354e7847e3614a698d590462341c3ab87550512360438f830f116153963ac875703e20f9430c85ee87e717ec271848707e5534e11f823104761d642c0857b0aea07c41f3946d1a8e534c6c29281026a17c430986171ae635fc6c184e307e6121c6b354d3847e08c411d83e71a6a1d643ab8389071a07c4385833b083a17bc30b87371b052a5e14384b5193910766838315071e0e2431e82a91b020a245bb841d016a116c5bc8a971ae613ec0cf8cd126ba32d2a36c3e71a0e34d43ac838f0b021d5c2bd83890aea0e340f8861908ae4a042f78d85067618f418a82a91b020a245bb53218eb216042bd857503e24c841f394d30c324a04a3654d3a9a633f4696862526621b3c69854d387ce1d642c087570af615d40f894d3250217bc31e94e50e763542a72d3130e763662a69c6130c2e533431287411a1953363d694658e823632990d465299a5344990828129a6340467f94db8bee04dc68154d3a0da350499886cf1aa94c86a6893211a5e34b42fb81371a61534631186251a014c863ac87550f5a534431d86b90d764cc46a493211aa5534639d8d511ac217dc09b8d6ea99b1d643ab81f107ca18642f7863b28d9530e67e94bf8e76343aa36d46d297b1d1439c8d3ca8db51b46998d3d2686520e3998d3aa8db1d04a3694758e7635eaa36d3430e763672a32d4651a5e357498987410e8a35046af93431aad5196a328d390e82365ca368d4b26861d146bb546d8bee04dc6b554658c461b14989864d0bea51947508cfea8cb3a8467e8d0d0e8a4d0c68254559ab2351c2168c68a89717dc2fa8d4ea3c318c43a991e1267d0876039821ca883098c938541d80d60a1c10e51b7a36e0b0a9f8ca710cea297a31fc6330c7e091a9edc07109fa105210ec6250439044e0268112a65f00f4311932f26614ef63639298a4fb49f48ae91250876459294bc0730512192494b82bca4fb49f489f842722f949f6205842f24f94e2607384a4a6cb01cc94c5349a3be3a9a97fc075016d4abe22a87bca37700ec049489f8c624aba021c48d008646ec44f5293a1be10a4867527da26610a48ae527985c2098c0fd488b8c52222a909c2e1225d297652b84c514b947761cc94e107a529462658a50a04f163c0eb4c0f981e0f627e4c2b907953ede1a88b309f0f0ee47f448198ea2093440c8f488a0b1c4c2824eafa8aa12f209fc13f28953a062cd94409c6f0d8c9de432380ce0c8a58bc03b242529de1d891dc93d30d8ca36420986d20822359c04525fd0b4e16994828cdb1acc33649c98076001249bc5a51f0d24be2cc8fb687670ecc8134911884e3aba455c07d25f5203e0398fc8828f0eb4455413f86ca051ca5f813f028e03ec2d581190f021b6ca6d46f3876e24ba327c51329cd149e0ef8936827f512c1cc813f0dba5394293452f87ce07cc7404527827e1b740a3852f020a041c40782f108da046c529937b271211dc25c85a52692531c08e43079c0e10f4719413f828e1ff4370865b028e1b8409f86370a5e0f9c0808105020e03cc1cc880f05e203ec08d83d114a60e141d294bd28ca0c1c46194752996530c0a6811d0a92083c2938aff161a2a241a786f28a4f165c0ef81db0f8221fc2d884c515b504fe370865b028e4b5c370852f020204140838399101e0bc407d864f07a2294c1c2946527760504910821100664fc4328813f0e56488c49381df125e149c0d086f2901f203c36e82f10b564d142b0855b08d650e423b93da920f078c483488d83c22442407c6e105e216ac32d85608c9f046c0a342f185e21b6c07d85ab0a5e0da4124880f03cd14d61f492928a5f04640a3413f827e269c29789a4827f14d429f89c8802304fc00842f18b5603ec3c0814707320d9c08d8a530232030408282f1038e49e410894d313d10bc61cc814702360d9c1e88385023204140608a5305e216ac3278477042222349118b170b4a155494184b913d229da58bc559299a11dc370845f08b24b5c250464f828e0d9c08c810514a60bc42d5864f1c6d223610885df0bc227a4a0846798b2a165c2c98b2c828f03ec2d5878124fa051c36d8b170cf216ac9b29345111a156a9b2c3650b560e841e893450ac24e5c23593bb12724d7ca70527d81f616ac3c081470d5a1b6c33c836723d6294ca689396828f051c58b86790b564d1425e414781f616ac0a383670f01051e07d85ab0f02051c124867907320f44a5e84bc9def404c25e4147962e19e42d594e926d611649b2927d037e051c09f855911863bda9b2c36924fb2c5c33c94e908b216ac2b04ef787ce4ed4210927c962f507477b93651dee0e7ca0e94ed07a20e1c36e8b16a9db5074a6f8212a9d715ec2c084bea9d31b6c25e506f8b4a148a77bd06f1dee537aa73c085084550ee32285eea7b7184449c840926a24f6a837d4e728761a9435686db0db23bdc33c80fb0b5653a43c0839907a211dc2c893f720de1714a7054e98b5609241d0878114a60fe4911939700420752a73d43b0d5a1b6c77b846d2896294ca68543b9dee19e425e943b04260e64a72c3d1297a0922a2ad3b5084550ee33c948504260e649dd81d500a6196ca2a847728755156a4281d5097a515401093b520213bde1b28ef6a98f531470394c71c65538e2e98422a9c30e141be8304a9bf) (q (ReplayFast.packedGroup 6 0xa245bc4abb8146013c11d8abb087a2a5c30c8528957735bc39d8d30952f354439d8d2c883b34fc39d8da28437013c212823b04620e241c6821b0f7a0ceca77841c87e752f41f9441d8476013c212821b0f7a028c1f9821b009e109411d87bd297a028a10dc2310476013c05184250436171403b838307120e3420e81b30a2a0cec1e89221157610ac6978d171a02358454b8cb295770e0c1c483d1071a0cec6a88cff1a5a34546588a97862a53b245fc8bf086210f46a048bf9aaa10ac6a1465f8cbe355c2238d548cbf10d41f9d4751a65086e10d83f2883b107421584351a8910766ab84411a810fce1f98435086235921f9d34f1a5d086e212927e8147013c11d8231047e1d5469a8d071a3a028c6ac80730c62086c1f9830f062a361420e863b1b0219243f1883f10ae1caa20ec7570eaa539432f873087e734d43ab8755083a0fcc4588d850e6e50346c143f39a3a341c1c783890552360414483f2883b341c6ac863100e60e241c6833b117e18ec6c08d1d1a6a0e0c1c483d10792107245fc7570eaa5394393865f9a8e14542148d72883b1d5414493730d761dfc6c3421b847e08c4683823b1a6a0e241c6833919a20c4c68e8d3507060e241e883c91799028e11f8d1d0462341c11d821b0146341c69a8cd106260e341c48339071e107425a82a907e510766838d3519a20c4c1c6838906720e3c32f421b847e08c4683823b1a6a013c212838f07120e343de8d8506760c5410d841d0cbf0a9c1f9cd1d1a6a0e0c1c483f2883b086c11f82311a0e08ec69a804f084a1ef46c28315071a0e2419d8d1d071e0e0c25a82a907e70f441e48b74843708fc68e82311a0e028e14480a2809f08ec118823f07120e34a6991df009e34d46838d1d07e6334432f8d59043604d422d8d8506761074327465f809e08fca6982310f4e341a10dc04f047e534c8ef823b1a6a08c46838d1d07e633443ab875504363274143806b0ea6086495f861d061e4d746c2421b847e08c411d804f1a3a51b41f394d323be34d46838759071e16042bd83890aea07c425a82a91b0218ac144821b0cbe0c549408d848cbf36046a38d731a3a184c30b8d7f1b06138c36086e117290fce0378885062619246ac821901472a5c6c0404fa9a649cc8ef823b04620e241c680a32642225c908804f067222fc312933915760fcc03787c90c92324c69c8d330cbe12d469743f38eae15ec3aa857f198e322c6678b7719ba0fcc665852300e61cc4324863b19ad0fce3ac85810af615d40f883e70c824a04a7286130c2e332466a8cdb07e633325bbcccf062a4f8c6474abba672189455d8cc719162ddc66e83151d4e323e10d8ccb051212d466b4b77826a243c6654abb8c4a1f2499d8d3d026a243c69748bf8462013ca69927319862aeca688d0100e24442027c2310476534c0519321112e484445f861d0c4a013ca6848bf846208eca6980a323be1d5c3aa88bf16ee4ce49df830f191e325c320935d8a3e1cc264bd27323be19249df830f192e1d5c3aa935d0e6218ec4878d5ca6bb13d428a8413269f1d146ab4c978eae1d5469c863b0e6213d428f84131a5d323ea6991df0c9208ec6478c931a7212d43d38d2e991f534c8ef864924e64afc6528d99096a243c6b04b77917e08c4a699273157644446804abb846208ec67e94d301464c8444b9211157652fa027c23107ce013c3ac875703e253942f78cff0c2e082c68680bb195a06ac9754abb87ce1d642c0857b0aea07c432081352502539468286130c2e33fc6818d0907e6343245fc23f046208eca6980a32642225c90891df0eb216043ab857b0aea1d540f88001117e2aec1f38641026a147c3de928129ca1cc405986130c2e081c1878b771a0a33fc9a78d0c96ef4ce410d828116ee326c64a934f19452dde1c1838929461b841e88a32957722fc00082310476534c0519321112e48448ef8c8f00e6325ca538b770512357431d94e51a824c9455d84811d3a39846ad8c7d04ea4caa5bbc07316ee0e0c1c4821b061e0f441e494c3034a065c6ab8cb30a2a4d72a53c38f0eae0e243aa82810552086c31d830f29ca1cc46a085151aae0fdc9a78cb31abe06ac3ec4c8f846208ec5bb94d301464c8444c87f324e6323c14083c905821b3c6814c8f9a020474a79806d191e01dc05994a729e205d2a79c0b50239530e5c180b5153122fe118823b117e530a64bd33900e6325aa61cb77298652faa78c4f50819530e039925d8e7635825bbcd2f00e633f255dcd0300e6355245fc23104762aec1c4838d067653bc5bb88be9af716e49714b77a9de2ddca788d3c96ef53bc18a87451af52aee118823b29a6028c8ef8abb29864ce4652873b19252aee1c68389046208ec19d94d323be0e3ca79821b19fa497455d8b76a9e708c411d94d3014653cc6878289096a3662a79c38d071208c411d833b29de53c255dd4ef1a0a15ec2ba80b51a0616e42d781a5157553c639d87391a65028e8ef80a319f553be2899205836605da051cd13014633143aa873b1a521d1468d81350a2a345c902872aa9a708ec11f94d31a3a344c3a08d270c2e1cec3ff8d28a9cf1b0c68b863d1a45534e44a882b047608c411f8389071a4c8469a8d0729a6356403994e70e164f8c4478315257e0cec6b98cd10fc606cc41f889f09ea4d7465a8d3507060e241e894ed8792) (ReplayFast.packedGroup 6 0x1943248625277e07bc95b879b265a484499284732789198e3ab87551aa222c46a544738eaa1bf437d887708e6198c466875d181a0d945e24ab78c4a01949df830f0eae1d544c48d270e661cfc6948d1b0e524d5455b8d1693131d5c4634707851e001c3ac85810eae15ec2ba81f107ca18644c48707250234a439988c71a4d1c1ea7280651a2e2adc3838d26956f17d43998d290c76348c28e8d188e0f18643ab82f90e0d2626032828f0c4a001c3248ab71ad61b3c4c482f905ee365c65c85f500722b063269239256d262603286492672328430c83e50c4a4efc18787590b0215ec2ba875503e226246cc92811aba2dd434c8097190a4d846c492b5112a49cc44f815519ae01f45604b758f3249cc9ee889e9313019432487570e662622560c06526c203046c4923b256a048444d8cb9265a00e40494ab7851e4ce4a72862500ca4efc00387570c762adc9dc869915822dd4484873317462eac9b094a5190d2eae3ab94a51b192e8e30c875905f2080c6c68c87093e1a325bac28f000e01949ac8ab69583019434c830f194a35bc64486cf0126025c01c817f197e0bdc9b0800d256a2254939889f09ea055466e807d24792adea72863b0c7a1d5c6b08733118e357a4c4d4a51b2d242636592b4918f0be4a5245358c7a3562147c8c7000e08f40278c691a0e019468e87570eaa359c29a89091b0212d46ac871f270a0c3c01e8037007222c46a38c81196a36140608319051e3342484c7550c560a2432486c726e61f7c1e3885509aa16ac3c08d868a6b001c11e8d1d1a0e359c3ac838f0b021d5c2bd83890aea07c41538c9d29d612ec29a82870c7a53942f78d470c2635fc80184871725231e003823d009e31a46478c971a8d215e0bf92ea800f001c02782488a47013c049821b884a2622003cccf0a46013c1c1857b07120e342bf81f10c1a4f6c00386510c6a194c19d821b121214845bb83d310ae231c3ab8383071a06bca08490987060e243aa8b7707a624245ec8bd1131f1c4c6d149098eaa0d345fd87151b45231e93b8ab7069a2b0242bcba3178e0d2c5d5421b83e218349ed85c516ee197c6b1400783e218349ed8857199e148c02787590eae53942f7821b1a8200f4003843f1aa9001e6808d17029a1d5c3aa88c70e161c9c394851502da0c3c6ab81a7000e24a44848987a73e245e2ce8ee0918f34040328d6127961f8c41fd32d0125086e1c4838d043600f421689170676231c1c6838906761d5441f898f0cb626cc38a8986931f2ddc688483f862a263c389883e918f34a46878631118e196c8368ea11b31231e32e8987069e231c6d182890db6366248bc21b085a1d5c1c183890eaa1c9c39484f50a2a05b4187883f1a0a069c48b865b111e344241fd305113d086e3ab875519fe18c441f8d510e4e1ca427a8515061e086c7539363243120fe67f863107120e3438593cb062a0cec3f1883f0eaa263c0338713082610cc6a14857998e333c291804f03e231a430693db18c6215ca7293e318c1215e62b863100e631741c783890eaa0e3431a8633067631c41548c6d257e0c5414487e316ea20fc42b53e387da4f6c6318c570eae1d549f18c710132086ca36c5150e4d026631880730eae1d5439380990e514f8e6318c57062a1c7c631842718c94f6e3ac875707ce51ca9aec3e725014d3e3a287411af14cee3a08d6ca64318643ab86fea5bb1d04637527f8e66104469d4ccf999e34b4a728cc71a6a194467ecb771a7d333e0278249009e317c6678d2f085a33f4689927f0c664b7293fcd1319fa49fc96ecea11a7149fe83686db1a7d41b63ac87550d720a048364ccf8eb21d5c0f883e7198e34d43069472998f013c3238248992f10fc6b34c8f884a1712142c4450509322e21c84451a812fa621284450b8a35024c4c5c528a9148e1c683890672013c2bd857f0492028c291861d0ca218cc31b852b13122ddc6d1498985460e241c6833913122fa41c7838905521d5468b8d011aba0c541448b7497d30e3c1c482a90eaa322c6618d0b062e13f45ba8be90d2e2f92645c755257e0c543f1883f27b6335c5ba828919892dd65bc8713170126261c7838905520e3419c8d1319fa331c6978d39063213f45ba465f9aa610b4639452383e20e341c48339009e092430680a30eb21d5ca7285ef049215ec2bf83e70a560e341c483390cbe148c645898918e235842168d5093131d544c483150632331a645cc571a0210b467f465f87ce0e341c48339084a196c32f8b771a2215ec2bf83e70a561d546d183151313263c389898896ef0e0c1c48755111f0f443bf465f99fa331c697888f1a79148e2bd857f07ce14ac1c6838906721d544c389a713661c6469e8d0f0626337210dc21b18ce355c2168d448437086c63084371a81086e214844318c5028e3ab87552869013e3ab83890eaa0e34118823b009e028c10d83390cbe510c2914a9796ee351421e8d648a472a5c1c68389067215ec3aa857f0a461caa5cacd33086a34ba54bc425026a171454b4abb972a34ba54bc38d07120ce454b842b1a5a1d5c3aa87410e524b746a74a97871a0e2419c87570eaa34bc3a0872925ba357a32fc0a3009e08ec55d865f1916323c54b873b1a5d2a5e2158a96991f35842158d5099174d0c6458d3d0e823672645c73b29052e563a08d5e96ef11042238d4296eb))) (q (ReplayFast.packedGroup 6 0x13ba42bc7570eaa190c1958728905f361c3998da08fb31cd46934613a4e6475a291c523086610b46a1452398ca109c63044d798c6357468b8d5b06470194953428f9916318c2158c608437084c4fe8a4b03ba284a106d28b18ca10e46aa419b9ab2351c2138d66809f1b140359298800f013c00382330336083432294e504360a3c64b8c68851f111421e8c64843731846a3844b1a8508360cd821b000e08cc0278c6317d235620cdc19b043635540f880070d62185c0cd822f0466359c99d8d3084174d3c69d873f1a65066e10d8007045e08cc0f8820b0c2e1ac46978d5903363504a72864324b9066e0f880070416185c358821b0336356c1198d591a2e1b3c147822f1a5e013c3ac83ed08d6083424084890d1a09d463e420d8bee00f493a882f106a21543d184d7012e16ac0bf81a70ac2355a0cdc0070466086c0f8820b0c2e1ac46ac8d170d9e013c3ac85810eae15d4337819b094211ac6a084871342304495686e083370a3c003821b03e2082c30b86b11a2e08cc6ac822f1a5e539430e87ad11364cb49648097199605fc0cd87d91965082e1478007045e08cc02781f10646082c10686450d6253942f8861310ae1b2432688971136484499685231a5a4b2466448579a8e334401e848700c646fa309c0870c2620fe1c1857503a5184e309846f0239184e28981af25f50836105866f06460a3c10d8007045e08cc6978d591a2e0834a664523807a3a72105c21b000e08bc0f885230416186441f420d91364cb491b420b8a460c8c1478007045e221c309820d041634dc6a48d211b1a533444b889b24224cb405d92c9012e32dc42b8cd4910f148c10d8007045e07c441fcabb0d631d643ab83e72875148e10d800704661d643ab81f11ab235fc1f386450d610c8e147821b000e08bc11987590eae07c430e94e50646148c6ac8d7f07ce1ac630985ee8a47001c119822f04360a3c30e94e5009e07c419185230eb21d5c30f86b10c2617bc1f3846b1aba26ac36c8d628d63519469b452384361d642c0857b0aea07c429186cf0c42345c6948d2107ce184c94045238436001c11987571a3a35646bf86c707ce184c90a8d8086470c8c36686c91a390c8e1918d2d1a8e1d046a743238b8600f42438e50851f086c003822f0466013c3ac875703e231a462f8c6307ce191414785ee8437086c0278007046631a41178c5f0eae0c8c3a086ff18dd0c8e0038233009e086c634822f18be0a3e30b92dc8437102c0038233009e0a3c10d800704660a3c68e87590eae0c8c1f28619255a3604291883b10aa359c49c84812485148e19194e50c3a4a3a191c00704660a3c033840b1a8e00f419180070466148a191c0670f3249cc1918d850c5a4442191c067050a13d4207428f800e0a3ca72864306461d0439d93211b3911ce36786c31a450c8e003828f29ca190c117927f1a790a3e21c862300ce001c11783231a5a11cc147933088e700f441f889a864711cc003822f0d620c8c4438d79118e063c66d873b1b3a145414248c78872019c99786bb16ee3682443c75728191ac62398d4f0d6205fc0cd818f19621f6466446b18872188c03392c088e7001c11784730e8234b2239c007045e10e4311806725de11ca142c7570eaa0a12239c62326621d04147c6bb19f90a163218726800f001c147847319f61ac467f88871a02536c44b921108e60a3c0278c570d6233fc2228007110e34041918d051312343405d8cad00b206ec17b814b0242330c033889b265a06241424887910e34144c48d0d0df61ccc68746fb8eae1d5437d488787ce1d642c0857b0aea07c439c8d0f2502185c44346b188e6001c14786b11a0215ec1f281f10c3215d43ac85812502343c4c488b18e663432358c04f08e6315c0038cfb0d620a3a443c73f1a191ac668189891a1a17d421c806729ca017428e81371a16225444d863b24e64cb468788870126025c661803902fe1ac46564877a6c2046a331c7570eaa510a239c663112a477c027800708e63174147898918de1ccc39f8c7118ce21dc187832d2646314a43bc7570eaa4d544588c63115231b2331c04f000e11cc62e828f0c4a1d642c0857b0aea07c43318c6107ca186443b898918de17d4399864d18e24a049458c6490ef1b3c632469998ca111c6334663809e001c2398c5d051e18943318c6f0e7e319c3ab87550e6631c463986990856318c37dc6410a221c9a34cc7570eaa4cc498986bb18da1dfc1af88b08cc726240034473851e11cc331843900ca4e92331c47323be22543f1932d051e189400387570d32198c46394e50c320f943ac85810af615d40f889090bea357c6bc92810e723672331c9890cc51a6623991df112a1f8c996828f0c4a001c0f8898910ee0f9430c94e5121201942f985f50df6357c6c6844b0d32114c9bd8c8692132424225864d0d9e539a484c7590b0215ec2ba8d551ada4a049464877800e262423991df112a1f8c996828f0cc7512c331844b088a350a331c6250c9a198c68a86cf1a8511ce032828f08e6112c21c875d9a324ce432487079ad6355425a8c988df717d46b64473800e1d5c4638007051e1c1c55b847311364cb43318065000e0a3c3838ab7112a192499c8d4b192a12d43d38d408cc700f495b4473a89601943248625277e0c3c484864d0d9e35b43998663007a0f7499b82b70506) (q (ReplayFast.packedGroup 6 0x471439d91b091bf463c3e6c9df12ca19d44e042d58442247c52e88f711be15842ac8221073a0efc3aa85e7005a1f3412c82d507211f3611085a711ee0f9c1f587cd25761d9482948df84420efc4738e510eaa0a7e1ce80310bd602cc9fe91d30232521c14f88de9ca30dac9fe42d5806217ac77791d105a929761108e51077e1d542f385d90b5248e43428e8714b940063d387cf212d3a1e072811b04f608ec9fe4e518442247c3c283e5226603bc2f385d914ba03943428e87231e12344e049bba90e0e42473ca5d0443239c11085e70bb20fa41f2868727ed239e07782218bc2179c35c83e707d208842d084bb020e2402206c00704f108862f085e70d7223dc4dd822113b2239c083811d08ca0462110c9bb13b217842f386b9044223b43be8c6f0819279e0588118881b27641f383e5023a400429342219376179c2f086b911ee0f9c3be915d230e188c11089e7232d08861f3915d050217841f485eb0e4e1ca427a85a50a2a0c3c20684bb1f2a2104152807126de088483549e78bb217ac39986ff232926ee4ec84cb1ca21df41f383e52266457421591868997132c26289ba851f0a3ca2a491390fe47544a3868f13cd03be1f483e50b2203bc25148e791b62d1447348f18b2a1a3c4788aa691cf490c47348f791ee4b544ec83e707ca11a405980b511b523b647d84c911d9237e2f3802d072244e412c45278a4e40b4489452783c6149a46dc8df03be236a93ec94703c2267252ec5a907ce009c1f4802d250e12e2528ca5d0992294292ec3e707ca4974817842b24ef10e4702525d87ce0f9488b8d9722a5490e0f088dea47b03eca0a523b8ab20af291cc59123e548de1ac83d4998f0f9c1f485a9198d246e2a5853712353ef61dd839d1f79459637e91f0a27300c400f83a32271458e1f483e50b22039c251513981ca052c0e750e186ca0f62829c1b50a554006058846a97a716445e94d9d898e44aa6abc0b1038d22769ba889c9a170b241ac83bb067132fe2ab811c931f1c9c4c74aa7a4a616c24e8c3e707ca342a48fc58f197d23de15e811c8e0b426c7e382691cd50af66ce83e7057a400421484410876454a15ecd9d13a20f9c1f288f7085210ec11f8241154e4a4c3028049057a1a540ff915905ae1c1215ec42513a2367482988f7085210ec11f8aa707ce42541f2823920b217842ec87d30fe6197493e8d570d761b748ab91550512098c15e48f787ce0f94870911720a636744e884250482421448f91390b5e447c47388f70d8e493447d491f93a202bc1f390e107ca274412090cd222e414c6ce84250bc217642d781a5123e244c926865ca2731764473831107b143861f383e524fa0f946ce842f1ca21b7489586db225a1aec4e8908720a608fc11c8aa720a2098c94b50539b3a4384217905320020f941f389d104824a4c1e49086a1cf0f2484250e187ca414c1f389d11b3a4004842824107924332829cd9d085210ec1f3905307924252829cd9d0876110421489d107ce454c12090dea0030f9c1f290012236111c88b5001886a10bc8944d9d93a20f9c1f29001246e08e491c8d9d20a6438493e86bb246e1b6c36e913926ae44da870d00107ca394491b4d9d87ca400491b84250bc2176432e9001084e36748ba83e5246e0f9c36e927c9b3b40044e883e5246e08e4213906100e60904870823f154e48e421285e10bd6425c3e791df0c923a9c95f9177061e45ec6ce86a90e514386868842721cd425e131933ea0b7098c8f0480b8c52202a800c9d107ce0f9488c900120b608e491d500187ce0f9488c89d120024384120923aa003490c1f3923d212e0d141f39001042e09141f383e52232181402491650d761b6c36e916322c20a2413192a92881490e1f383e5223210942f085d922a210f432e915ea47b0f9c1f2911913a208fc91dd15f087a454291cd09f084e4222553c3e707ca2a9c0024a9b87362a6a91bd237224e10ac8b952378862109c89a5139a2ee109c89c5215a98a10dc2268443223532e621484351c11274665c921492ff274437e897ea433110470c521587ce0f9490a8e071c2e109c712521587ce0f9490a8433087e446290ac3e707ca449c2169150a3af518434e4485890a205a8c6c5d90bd61bfa836c5a125053b862d08582901701cc144880b0c9139462128d9d8bc2176432e4d5787ce0f9488b844122a614b493e84250bb20c4265cccb907ce0f946ab4d97888a50f26abcd571c0610bc7024d57887610a470a4cb9888632e269ec20304f5342e058846899fb152c4904cdb87ce0f948c64ccf8b6a16cc8f94ccb87320f5a663c6a9097132fe3aa85a323e532e61f383e5089210dc88b4cb789d20fea659c04b27d132c622585f7007a49d494e8ca180c2112c0494c8b80c6322a64bc06700764a7a647c5f90c99322e01d818f012932262ff922f03f60b5c3804c6f873a1f32397c60f0e5d0106244804098bf1b8413d8b5e8c07180c17083c9236e07ea5fdc5ff28812fa62fc8136978f1994a3d8684975701249e14ba38c8222425bacd3f0e8a361a560c57b0aea35ea55dc41d1b0d2ade0748938942718943678ac093571afc33b49a18b0215ec944498998de1ccc39f8c710df6319a13ec66f071e0e0c13e8c7b0916099c5b249098e661cfc6b786fb1ac9231e2c092f480db01b411648878dfe353a277c4d90a36) (ReplayFast.packedGroup 6 0xe34114830f0cc61c7c688833902e202146b18ea70fba48bc34a8da10f66237ca2f8d868e3f089c114466387120e3419d8083067908a669f83d318e61d643ab857b0afe198c04380831ac6337c38f8da30a560c5c27e8bd10452197c21c92b10c16361a38fc7570eaa50fa331c71f1b461cc43318d628e63344469f85810af6102c31887310fc61f2466f807d09751cc668886310e3e368c69f800719f20f4c639803b0eae1d549968b171afa1eb46d086950f9e477c10f87c919be01f428a8ca70e620a4c31d8d9a8f5b1d54a29471f9a22017c69f800719f20f4c639803b062a4afc3ee922f0d2a368447b80851ac61eb438f48f79a7e001c67c83d318e600ec688805f257e1f8c9968cdf11db063c04747ada3c6197a1e9cd3f071e15ec1c4838d0afe34ac1e9807500f201ec03b8ca7054e34446b18cdf06720a1c18988fb1b4614ac27e8b7887a70f4c3d688ed04721d5c1c48755071a0cec19c863528d923c63ab93a091db1eb43ab93a10146368c69f87371b411eb669f87ad11bf001c67c82d705c21c0c6d047ad9b0e0f4c55d81351ac6188c0038cf90bf234ac46f93431aa6012421581ff0fae48bc419889724ea19343d684810d764d4c6ca48df9b0e34fc3a08da087a70f4c688823916ea35f21e9cd7d1a7e0f4c66f88ed1ac6237c9ad48ed87120e3410b83390cc6085c003857b0afe1494808824487a735f469f83d30f7a23c21e9cd3f1a5635f410b838307120f4c1c78d6311ee23b46cd82a90512237c1e48b8291f7001c3ab8755286a4b7a47bcd7d1a7e23c639e8da291db18ec04c88df885e35c246dc04d00ee06ac05b48398ba61c9a40cc58f01ce2f4c23b87cd894e4db49134769877e515a37fc41f20610c0e1c5838106051bce13092aa8d7b1d543bf4689803e036c9614649803e03849364113803e044c93645eb80364c622f3c737231502ee05d85e71cfa121c73a45e78916123489340bba2ea3a242449136803f02ec00f45e18e26051a00fc9d9003e49f22ecc85f10950fae2d1876c87d308f413d43e78efa19a214fc3bb053d0f962ca8f4885e347048398289218d007e00f8900857b02bc178425981ca09da013caa71f71007e00f802707ce039412c429f86b22c62147c5a50a5503c67dc9253109d024e1db88188087041c155401f803e024c01385e70bc217641f385eb073a295402140938176276446d801f8ffa007a021d4490979007e05d801f07d2009c1f384b90b4a48ec08e402da5e638a200fc5e70bb20f9c00f83e5005a1094147829f0d12024c23582bd000a08c405980f10c920fac35e91291cfe010c85043eb804e3a0c852826707d51af635e88fa8c93009c1f383e522aa4624895917f20ca52ec85143eb804e0f94896801f005a256424680b301e23a0a15ec3e507ce024c23585e70bb20a7c344828f084a009c2f587cd22aa4624895917f0c0a0af437f918a857b1d048758235214620b48324093853e0a3c05d89d901260f941f38469047e00142f385d90d121094013801f005a02d405980f107d633f48e482bd0a4f09a413090a289970ef41e9440d8cea22ba049c29f0bb210341ce84650bce1a2414784250176009c1f383e50f9a1df48aa9189225638a485183bf007a019c04983d10f3208dc8ef864920c910362f385d9053e1a2414788de87d7009c1f2912722ea427c8bb80431cf90af62a5890c853f196c14f40438bfa010a147c94707ce009c96b82bd07d212e42d4828f19b63b8c05d89d903be0fac48c84c912410fae0dd8d8e857b0f9c01392d7003e00b40789208853f009c2f385d920350a3e1f283e708d2009c25e932b004e0f9c12cd2d724110736003800504c634620b9c38f08190436218844b1c0502ee013906c806310fc08e40278176009c4ec858f141600c44ce892703ba251a018c031004e27645eb92d50aae154c48f852d132226cc4d28979134e1c4c2cc8146806300c401389d90b1e4b5405d83e707ca1b6c6678383051e06e40e94031804e40344ec402781761ab40e689b70d221da412c80310b2a0f9c01383e9005a1bcc08688d30976218c2d285b111e22c82018c0311072149a018c1cd136e20e43b482590b2a02ec34883e70062009c1f283eb053e1bcc46988630b620af429684cb20de119c0b986db28d50a7e05d81cd0ed209642ca8cc70d2231bc36d89b707ce0f9448985b1053e0af241cc1cd136e02ec356876904b2165434886f311a6218c2d882bd0a5a2742379c68f0de61d8215ec5b1023a14b415e4769920202ec3b484c519b604723b4c1cd1381132e29689d112350b561b383d8853f14b4233425984b202ec66d80bb198e241212cc0bb198e07344e289b3098a096405d83e707ca497436d913322ba10b471842598176331c12c892903be252a12cc0bb198e02bc48242218bee01244f741cda2c6240205dc221123e08844ec82d50eaa02ec3b587690f0a48e447684cb023a394414f40ef837a046a05dc9d90bce176405d868701de1a1205dc2d504421d541f483e527ee463447684cb0b521adc8f980bb01ca07345828526839b0efc74340bb87d20f949fb85e70bc20f9c013802d0f9a09648a69171237a25fc1d088c5244641c44878839242202ec79c81cd1d1a12244e042d584420b5448f927d13b1239e47388f723661cdc88348f78e661d0488a48e7a226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b842f7863f18f64ab49958cff283a3252114c8bf152e1bec3998d50844b15d42c084a1012a001c11283d30c3614942998535000a35b41148909117d14d600f85330d96001c3ac8757090e10f46088229133e1b8467a85ef0c761ccc67b4533803e001c1c7838304f21d643ab8cef1ace098c24386cd16ae2d944ab84270dc214d42f74525803e15d42c084a1000e0e3c1c182790eb21d5c30e85ef0a4a33bc6b38263090e255a292c1f30c4218942998d03090e267a1e9c095044a15d42c084a1000e0e3c1c182790a4a0f4c31086250a6618ac2438b5704c633dc42b8ce08c5735bc42b8d028a6710f445f8a970df635ba292c6f9000e0e3c1c18279012a0d143aa8cef1ace098c24386cd16ae2d945b4843b0dc21d3c34888b923aa1a3c57b43d38bfa15d42c084a1000e0e3c1c182790d960f4c215843d088a00140e68c65009221ec3e787d323be2284292848d18fe4cac64c8753046a340a292c1cd0cee08d438387531a050f4e36585fd000e08a40028487000e27bc02393c9195508a636585fd0092098c3c34225800e35a46788d7f0d9e0124302843d04520f4c9988897245e08921e9c6210c4a003442b8d088453007c6bf80070eb21d5c30d8d8d0452187431285ef03e63422114c00719e218140249331112e48449178bab0dfa07fa04ac2370129028e1338c74812b02643ac838f07121d5411480a301290586221811c814718dc25a86db054e1ae204ac161000e0e3c1c1857b071215d43aa824107a60aa413c8095014631b46bb8d6b1b12107422486cd12aa197c5af40a3800e14940518ced1a0a319c1918d748a4b001c0028d031ad2098c14486c10a49028e00386c70146315c62a8c6b0512098c292cb3b129a197a051c0070892028c6848cf1051218ac26bc06514fe46ea051c6c70b0215d405193db0c16195c250949509ad028e003895512da098c1448ce0812b090400387551a3633ec68c8ce31a463174690862b00ca112401d86610bfe2a346488081202202543de8d290146149439a87151a4e26bc30493da8a4b07bc9df898517b21f7438693d281471d5c1ad94670fb102560038ce30076019468d857b0afe149466280a303220c3c299809482c3001c1c783890df64dac12082a902c233ec6718d29198a1c7c62e4161871a0e249b583430eae198c3498d031986315c08e80630076062421f808f19fe1e6c305937702c248bc36e8cad1a121acc1318c891a191a4e39886931b3231c401d92b28e634dac66b8ccd18a6047401d843f0f4233240ca860b02c232a2349c1ed0d2631b438fc03b1df11a4e317806f06324efc9b78755051225a44b38b8127b61c342f886570ba21a4c5be4663871a0e241a1800719e600146708cf719820a24363831912ce2df432fc65727b5148e13192a689af001c67f8d4918c2339c6a5832384c60c8a114c099048208a42c0857b09720c443058523023910760038cf304c636221e9c6dd0b721df2114cd010eb235541208c631a2e019411486070dba0c443438d5d04b64ef2114cd551a2e001c6748759071e0e0c3aa82791ab61b3413184d70db618cc35c8a27020e231a04cc41d1ac60f4c04c8d870452090463984331ae10f4e04c8d870452197c00f841d1ac602646c383d30eb21d5c3aa86631b3618cc695871f0bde26bc27a87570eaa263a38fc00719f2182c3038d5320023652331c41d1ac63a84695465f846e34421e9c0991b0e10746b18229000e33e411b82411a2231cc44f803b10821e8c95b409987a610746b18099086235c227dc2891675026611484fb10ae34440038cf90bf210746b180990c76366c4168d2a89f710746b184fb18e616de21c811c89f7368c08e841d1ac6191c215865f1aa5107600f87590eae16dc20e8d870c6e182c2f7801d281110762db84fb1afa10746d18647023a35c42258c730cbf4d0c41745b7823a354c2db8d87087a35c22dbcd530b6e31cc21f8d708b6f090411444fb883a368c2bd8389071a15fc296865f1aa616dc66f852509f6404c688834306322f4422084431b0e079463945b78cbe354c20e8da304521ce46c385b70886090463945b7803e021420e8da30e72361c80886370a5a1d643ab857b0aea1c7c2f785b70cc51c7e30487351b41197e20e865f0c6e1c7c6d1465f883a368c32f871f8e72361a32fc01f0a5a10746d182290eb21d5c2bd857f0c164ac42f7938f08464ec429286630482197a331c755135e26a438a854b130605b448a441d823a1bec6be841d0cbf31cc2248d70883b08a420e82411b0d107637d83d39afa04742238d70845308a469f83d30146368c39b88f11b410f4e69f87551b0e1d0420e94531b4108a6331865f1ac6404c1148d8716ea10742888d7c8453198c0f9865f1ac61ac432282291a7e001c67c83d318e600ec1c4838d0c12182c6d08d530d2a1f5c41993a71afa491c327833c8cbf007c33181f307a634fc0038cf90eb20e3c3ab8383071a1c7c6c386390bde182430586072982368432f8d951a5609e41708263167d1c7e69f800719f20f4c639803b087217e438f8cdf19161e6c91788df03fd1c7e33183370839198e1878d3f000e33e41e98c7300760e243aa838d1a220cec19c87bd1ac63a9c3ee87e3245e4cb434a8b171b4235f446f851503fe1ecc2fc8d86845334fc0038cf907a631cc01d83890eaa) (ReplayFast.packedGroup 6 0x6c40b9838f071208d400a8d671afe341c13186cd036e12d43708d81055213ea0dbcd671afe1b342ff82631a0e3274143806b057e1fc43f7922f27ea4f449384015846a005468184471a0a1bec9a188b11a1d00560d8823502e61d641c783890eaa06dc15394eb0c7a4c9c35c86bb002a07a41438c99088e326c37d9343194a1ccc65141e9803e1d643ab894d0bde18540f48c991946111c64d86fb0e6632920f4d3e5267100560e68263088e327c6ba82872672144c3ef801519a906de1c78389096a1b8415481e9036e11cc3658d6883d3043c97441b78b0215d425380a316ca2cec1448d891ad6122c64241b182e6001c2c0857b0aea15fc0028cef036e4eb40d8844719da1bec9a18cf70e6633d20d8c57f0b02001c2bd857519de06dc9d68cf10be60014814838f071208d4670941d191a12d40d886e1083a0aa41448b8e836f001c002843119e217cc09b8895046a1e9c67041b180ea001c67880050b0215d44aa81b1094e31d42458b56806b013c0b980950132001c0db81e9044a08a4002902919de33c462a8ce900ce171c01a8a108453001c3aa8229041a2d8c123827d112e2254917927310f6000401d822d18c509f613e8d691aaa1b2c156c623191d09f63678be9191e1c4442b8d608453359c6bf8c691ab217fc2198c96844b05cc3ac86110d0e1b64a6b41e982e6001c3ac81e90c224dec34386bb0db208940028c5519d231d45a38cf2844b09846408c5108ea31f20f4c007039a08a40f48cf11afe4ca46ad41e98452028c02b800704c61b346778ce900ce28420dbc04f012a026400381b703d208a41128cef04c635fa114c00718aa098c63542258132025402781b703d208740e6c1cd1ad107a62058007044a08a40028c65007607a443d4229844a001c0b981b70d9e08a404084b50dc2289c12386450d7a041c1af9222845308940b981b704fa08a400f94eb0eb21d5c9568615131109f6367844b16be28849d586e0844b08940db800719de359c6bf8c690d9a17fc01d92710fa61fcc42a82c3078e1bbc24084d30b564b8a112c1b702e616042ba84a7014608946b38d7f19021b342458b65144648943704225836e028c2ba8581094e05cc003822504fa31ac628848b055a255c30a86b1048d09f6367844b04f90ab636780a3000e09f422589888147001c15680a319e10ab61318261190509f662f9225144108962058007000a319463f89fb03d31f3c8ef81e91a0607cc35886150a6907a6032875c836f05cc00387590eae1844343868d0a5e091a0b9c007071e0e0c13b937b02e5013e00f8095000e1d5c112804f19de359c6a3860504fa096c0db8c69087e4b2c64b805f00c2018c0328d59193a334468384b5065207cc32292231b023fac08386c714ad06de1c78383000e09dc12d8cef0c0a012411a8d0724e21f3c3eb91df10660f4c6ac82ad037a06dc6b98cb5087607a21e9c4270f4d0ab6025807b016e043c64e811d0ea610ec3178d730df6361213ec095009e351c6b3822501320e0c2ba8755023a109c21f843b1ab231a46b981bd04fa0ab4a759433021e0752156c6d9291509f61c7838904fa0ab461386d907a6149213ec38f071212d496c404f844a02640038759009e00146a180490c0a09f46b5861f0d8a111429993130442225c240922f0d1a07fc3078b071ad914ce45f87571212498c6b644458d8a001c0028d430092096c43d87d3245e1fcc44b9313088a319411a8d0305120afa13ecd43000e00143ac87550db209f463284450c42096c345948b118212041408d6d1d6220ac8ef93370a65188622286d9000e001402487590eaa481c43d84810f9e2f1c34291df0502183c99b85359ada14ce399862a84fb14943ac838904fa0f4c2ed8c2724061a1425a825b090222fc9034525800e0e3c2c083830aea128c52643d387a60e3c1c4827d0a4a06c600f804b071a15fc08780c1036202da13ec75504fa522a1e9c07b1341013e04c8095044a4d2c0274229800e091a027c6cf000e339c2fc804f04c231ec1148cff07a63184225803b14250f4e67f800719ce17e41c1857500960f4ca0e8c9500ea043c05b81b703a50f4e0258cff000e22fc54b807b268e043c64a8163078e1af436c94ea8453087411a8c60843b112c08e404f800e339c367804f18c2112c01d887b0fa61f5c3f98855265a0b0c04b81e309a9013e1c78383000e08a413b8ce70bf21b3c025821d1a9608d467f86e91a8201ec0279347152e0472027c10f009e325210ec38f0706001c13b86d904fa08d410e427d8eb215ec3aa86b9178e18f438480e900ea4ba210eccff000e339c2fc838f07120a0415384b51a8222fc10e42298d9e1d641c783890eaa08a4630827d117e0f4c31e86d9096a1ae4292c235054d0f4e11a8d4b000e339c1c7838919fe0aa4144804f14361bcc64a810f18f509f61c7838916be1b6411a8d4b19fe0aa41448b368453001c673844b00762d7c43d86d9245e352c44b861f191d089604a8007071e0e0c13c822519ce35241318b610452174c6a380071a92350c36785750b0212841c7838304f2112c45f8a9718c21bec3278d51199218841e98c95096a4cac370827c87a7076498e823519fd08a66a3875707a608a444343d3803e351c0038ce71a92098c2ff8d430d9e15d42c084a1071e0e0c13c87590eae2d5c5af89550916)) (q (ReplayFast.packedGroup 6 0x44a0fbc1f7062e11147ab431786320c5c81c41f7a1020c5c7b2411383e2044c1be81f705950f5e38a82f08597250c08983bf13c6044c1de897305961d440e4811307760e944bd8961296a262a165c11307760e944c588cd1cc908864c0871512ed07364f1897b1286262c4b983970392167412683b28227176c2f685ef0eaa0e0c8e9870112c207341eb877d0d76180c00a84250bd207cc0f88cf51a1a349c1308263190e363416581130902127c6c18d4f0c4a08820e6c5ef07060f5c4b091d30bb617b42f787010bd21dec343869913b6073436686031a4d1a662ed85ed0e02180c6c6469392c2276c33a89bc8cc7432413190368cbf10f44f746439fc641f41308e728c5718ac0cc81a3034a36aa315c62b1bf6065c6d9462b8342065478a4621a39e22f230ac5e90bb647341d186852991184e05788c28c0725ec37e89cc8bdf0e748fc431f858e0c7a2f2c6ab0ee5171e9f88a288b7732e470145818b4a105c384457f82b60d2c38b83b123c915ee248856909d915d62a183ef0b1613ca29ac3931f6d14ce15988bc8a5f0ef48e945258e421c6c0d844fba85e006c47544d1882e41ba253c5a70ed9128e2c785ba8943217c3e144738076019498193be84e709c4139839080c301840d0808e862f0c5c1899042888b3d9418a8f4e845b10c426692950459107601e843f00ca46fa1ffc5fd087e4c5493a43f38182014c00f43d387fe03b4251403f82ca05a4344401f803e00fa1c6c01f29950e2600f85e4867b007c9224305803e503a171c01f0d690b7e00f8b5a857f007c351427d803e1aba13cc01f266508a600f93fa841b007c9e3420b803e3aa20f4c01f1fd5075e00f910c8363007c2f74033803e00ca0d7c43f2889028e03188ec81330f7c445406d88623bcc036404f8c261e6201ac1af161d005600a80a3006a001c15f404180e2147201ac11d01320054051804103d2191c0eb804f268600d45bb86bb00f2001c463820b021e06c411484311a5e33a41068d5e8453001c69880051ada0836130860284174fbc41f41e9813200540518041041a075e0f490130a22191c0f986b1041618440eb811c84171b845bb41e9871a404c28883890c8a193c19e83f90d5a2dda0ebc1d70e7634b421e8d3083af354421e8d6e8083028c00a875905be07cc02083f304162e8c0f4404185c60b7c0f980a3002a01046a281e90d62075c4298d1b1aca1b3c268820b090e183c6ba41d7800e33b402485f9242248bc0ff81d70c1e08a20f4c7570af61d542bf8f4507e501060518015000e01043a28ce480830b7c17180a3002a02643ac8755060a34b468981e9008209e435d86c50ee234e213ccd131a5a09f413c8d3907a6232c63c42799a2634b4003838f0b020e0c2ba86d91a6234dc13c84a104c6121c5ab427d8eb21d543b88b8f1a720a3430f88cb19263eec63c40419a260e0c1c485750eaa34c4367804118f20f4c356827c87a734e4a75861f1f7507a632381e8860b1d1405142e3802a028c16f82e30df2082a171c1f305c634cc5ca8d3b08821ac430a8d2c85c71d146bc8a97003e07cc3ac87570c2a17bc32183f285bf005400380a3057f191c122427d87a249843c142299aea3a746b241d79a660b846bc40b797722d0c33a8bc2814702dc0518099002a0e0c1c4875503ae195c44741d7803e001c3ac8757118617bc31c8242814702dc00a800707060e3405188f10609028e05b8099002a0e241c183d101462b020b9c6070d09028e9e08099002a05cc1c4838307a21af436e85750b02128436d857b0972001c1c7838301321af436e82790db61d543c085810c6e01ec0f285531d5e4cac0518a8b167a0774579417387120e0c1e8875705ae519c0eb86bd003e0b5c0b981b9009a1d643ab86510cae17bc017814a844b013497541d787120e0c1e88ac082e7001c0b98ce519ea0b8c6554173997a0b841728cae8227181c08940a3800e028c6718c7704d23482089c6dd0d0d02de00a883f022607a4003824519de34d468e838307120f441e480b7037202bc08e8d7303ae05cc1318d7f26f608a20b9cd1d079208940b9822984fa351a112c57523d62cf20ebcd1d000e33bc1c78383190209dc1308a1e816f013403c80b703ae351c68e8d3507920e241c183d1000e33bc1c785810aea359c112810f190209dc251826109122d2a112cd671a8e34d41c4838d193a0474027843b202635cc28885131b0a0cf466883171405075e68e8d3507920e241c183d1000e33bc1c681730f620c1459e822904c6075a089c00719de34d40f4947d048a01e416f8cb5044a351c08e838307120f4408981b91ae609f621d8d66822734741e4800719de0b7c65a804d016e08a40878c9d02260484668818b03b229f2114c3830aea0752112c00719de0b8416f8d830f6232d20f4c0070495075e9bd8d7e836f02dc02681d6812b0d943814015823a025400a8d1d002a02540db8d19088e346a0dbcd19006a10f437d8d151a5206dc3ab8dd2836f1ccc693419b8d32112c2268d64809f22fc0cd40359a3a34642188d16802b013c01a80511df600520d8cc8118fe10c463e4015823a00d42c0857b24d2026404a804f006a005411a81b100a2001c9a385810af612ec02885810aea043c25384028363005402881b1016e15d41c181d50af616049a041b18af615d41b58d7a802b) (q (ReplayFast.packedGroup 6 0x146c27646038efe4032227c6130c06273c32583dd07be162c2a185ed089e2114425461389e60472301c4f30df517b627989ad098e0f741f0848f092219d4066921f12c517a638b90f0875b0eb42f1c3e307be1c4c7f4859928a112de25b88690a0113ce27989448bb7163c2de4563882e501ca1c45278162046a292d4390eca4c3a279d2d50aae24942a8852513aa14b42cd84f303ba483446785270b0a158c4c990191f0e274a2b1c58b133626fc3fe88fe8a4f077442e83dd07c6273c4cd87cb09d914962a885250b362752292c8690a5a2754279c3e307be054c28044f189e2158c2794473863211ca26bc5a9284912de1f083e3102500261e08008893f0d341a7834b154911160409010883b370c2934405827a0b8a1ffc05108c64eda1f9c3951f910f5e2c7939085630e14158438d8b42501210cc28700d6086219ec44b012d007600e87c2860b00741f9403f803a00fa178c01d0a490b8e00e864885bf0074344401f803a007a165c01d27b50afe00e838c854f0074182427d803a4d7213cc01d05c5088600e82de8423007415f420d803a09f2105c01d04f107d600e820c83d300740f441d7803a075a0f9c01d041507c600e8890836300740d84033803a00ca0e6c06f26f904e600e86650c7612dc9eb411388b64e5a07cc04501f100be1db91da8057196c8b740258f0a430200ec5db0bd207d40f881cd0422088412c802b0b1e4e4434385a3004a178c0f985b90e3600bc07386931f9e40fc851801d0cba221c1208425213604e46f6401d8bb607cc00e81f1048e42cc0598405023a10f4846402f842200ac2c7801d005e479a015c211005500960e682110226009435a402b82261ad2012c1f503e2088412c87550226178c2ed81f3003a0094015858f0b464e4422283c505520cf4153871b06da0bc4123865d0b7a1c3416542f18b1e0074017810f23cd0b2e3b286f08443044c3d64211839a0884165877502261c1c0e682210596084430185db0bda1c043ba86af02fe044c0f9801d03e202bc123865b0dba50241788fd3217a37c485390910076121c1ff42f18eba2664159883e8597044c2f185db03e617b40f88615293e1e1410883630b1e1c0430182cb093e1a6479b42cb93162ae40f990410bc6009401785ed02fa1cb47b18319218d08862ed85ed04221c042f481f10c06088430a8687237a40dc3d390c88443084430185db0bda1c040bf811303e607c48068707015e0f5c12341cd8226073411082cb0c261ec2165c5db0596073411085ed04221c04089817f03e607c41788707015e091c30183d783e607c483a90372192392c3ae803b0f42198c8e186d723790bc60e682210bb617b410887010bd207cc0f8860320ea40dc864875d04b6198c13091bd1d1e1a3499a8481229e16fc8ca81bd083a392a110c11310ad073608981cd09ae184c47e41cd82260b2c43d87810b1e3a9447e811310f60da430183a306fa1e042c785e30bda0d8c39485db0e020d140f98025005e07c40578b05048e2ae40e586470cb61b6c0be81c1023a516429683d70eda0bc40e682208edb259c4ba859d23ad07360e6876c87af178c2f6872903e62524499893112760f5c496487b8226135e4cc892303ba250a165c1130efe044c0f981f10596091c26b80af10af403435ac87b10ad135e2ed85e90c2a1a1c089849f0e0e430480a86928597044c2f185db0cba0b2c05a80b308ca16fc35a42cb884a176c2f486150d0e044c16590c10d26135c379c0e70235135e80a87068597176c2f486150d0e044c2f181f30bda07c43ae82cb088a127c379837d078241243948693001a40d48388e490c5e135a3d3c2630eb9044e0fa81f10f4e044a43dc87b1282215c44681dd1239227e1d09048911f0334924488b81ce4a6a443c5e30bb6116432e487b911a241a42bc935111a265241fc92d03c225ba108c3a1042120be1039386905b0ccc197839089f706cc27d443989ea468a156c439055903e608f80f881a300f422180d08a4f149c73645058b32141214ec3c3053909ce003827287a716441e94047808e32da3efc43719711f7621e8d968bcb0f142f24229870e08a23ecc00719e11f260038ce284db072413642df8b4a0b7a1c6c3a107191bc60f994a086ef0d3c378436f86de0dda177c00705dd0e3e1d8942a84fb0f0c13e4229871e08a23e1c5a70a4a1dba3b8c34b0ee11eb647288d903ba237235ac6b511c91d763d6875c8f6703a4a1147b1a01a1c1a3d6c1f103ea1e9e12c88fc8f0f0f141c8421186d2084212cc3a304b11db64a8895b0e2e14ec3a688b9100215fc495475d8eba044c4a9876d12a224ac0f081dd11c22574485858f17ae253c16382d9157203cc749895a8ee30b1c969476d9256044c4a981dd11c2242c1b186128ebb044c1e489528e630efc96347218aae498238fc2c729391076302841c8d33178c2ed81f303e202bc2ab86988e37178c2ed947d118602cc32e4711868e0b1ca4d46af83e607d4357470d8aa249821ebc6fd07ad1c1e46e88f503c22392357c3c50d5d1bee263811c8de707cc0fa84451fc2127a374c5a3153d1ad646c81e311e91ac629e87170e911abe35582a88d470a4c146903c8d33197412345ef8a2a157a24fc8e511c20ae447c4445888a25344b582b912e111161658953056e257a165c2b3056a265a089c2cb06ca) (ReplayFast.packedGroup 6 0x23d611d861a919702d432d88ca91e343ec8cd414f80c6060c0a748ef94e2285c3f68a7488e718bc23948ed8d96463a472cecb05123ada470c31916f9237e32b81b08617183c18548dd8c62105246cc4170a55232e1b58248918f169c3b2852a91872c0c37e8b2485df0bbc13b48c18c0e51a245fc5a7284d22c62b8852a9143175c8ff4891882e4e5a446c46908da015c32c8408907f092441f82428c7f091c31f9222819f110c0674207840e091a0cfc60f0b590676a5c819d034e067c6d448878ba63ab20c9cde9032636ea43dd2e110ea45fc362918890eb1b0436591808b5b16b413d46678cce4ed2439c20327f247d2435c58915b514862b8826514c21482432c44d0882381242bc5a713e90846108841f280918d6320863508d9129e17884a6908f1c9419f48458b8a09ea41fc60d0cb912ae255828a903346548798737232d1e1e3aa824f0f0d205e4f889f28f970d5496847c38746074a3d8c62f0c0a11ca24fc7b1093e1f0a0b7c17102de00ca3e1c35506a22a8a3d8c49f156a0d4c5d047ada60e2eba132c57104c90d0e164834285e7001c17947a7a05e1f7493b91168def136c37b47a18d4214aa3b0c16b0ec103ae1d1857109ba472c0e980eb02951e5e72380328edf0784527476d898a495a3b0c16700651d7650a81df13fd1c1e50281df13d903c607893f28b5f285c0ef89f88a3727dc0ef8a0c859b077c50b40f18e0e0e8c28d80f123d605141b380110f4a15c42b780dd006605ac0df807900f6342c295944d070a0b345c592cf25ad03c607887070b5e174453a45af8b562ec2078ca650e0e285c5ac8a9b0b2e03c453a85af0e0e2d6451c8a430e531bf438dcfb90e2a0d2c47140f194ea03c45214707949e1c060f08a168a1b09dc13d86070a191bc62a08c008d6b12d437046af8046005c0a5469985ea30e457246938a861bf43a746898046108a1b7c7e906dd09ae3f4839307520934135948c8d0f301c38a8bc88cef311c38a8be486630cc437a945a8cc7159c427464ba85a233a30ac5571f4517b61a6937e8143195c050914a8bc70e8ca5642ed85da19da076c0ed241517461df921c8b031ddc4fa4563878a48f20e1c1450385146e0a180eb28011406092923e85db2284176887489e70bb42e844d7a7523bec91444b78ef24052250c23f0dcd0f8e3ba941487c31bbc4569248853f513414f41478e2a051a1efc2e329550f4e1e1872506f10bb6176851a86f316a41bc40ab8b2211dc2d2858107a6160c080810509ba00ca050c0ab13d2028401942ed87be0bb2076c0df01da00ca1efc541139d0f760a280110f4a0b8c0b5809b03810dd63af87610e161a442b142ed87ba0dd428d82ed13aa25141ef812d0b2a1d440e484f3139d0f7e2ca875107c60f844cd8ee3128a15cc2c2859103920ee44df8813119a22043b085b10d221314a1c89ac87bb0f7428d43ad8e2a0e3e1c788050d110dd61ba89d7075a161c4e743ad93ca0eb430a43dd83c225121d6c3dd07c60f844a2859711fe3ad43fe89dd137e273c264884f1102212442e849109da033480543798ede1dcc354878485db0bb447f437182ca05a417142ed928a0eb432583dd07c60f7c1f081c90b36146c33185ed0942273c4df82ed280203341b88501096e21a44f288490922132475a89dc86e3056c5ac898c85db0f741f183df07c204b40a284ed09e625f442d886110ca1d441b8837910ce21343cb89e5296e0efc38584d70dfa178c247826905d912864e7851b0cc60f741f18963015e03945ac811128022634079812d14ee128427646638b0e16244da45ed8bda146a26bc4c909ae2772325c37511fe1ff44eb8615928a17b60f0899a8a370dd44eb44f387ba0f8c1f085870a350eb649283ad1289113e0988662875b0dd40ef89d686eb17b422784f306ea1a4c1d686f10b1e101c77180cd025a1ad42f1c3dd07c60f8434c444f89e6405430a85e306ea1a4c1ee83e1137e101c06689450922072422788468c2b13cc1d6858b202a26fa2f6c4f30a5a16fa2f1c75109e60eb42f6864b0c2a162c2f146158bda1a4c49f81c9080e0334279837507ba0f8c1f08873109a12442f1d015137113ce34987790bda13cc4ea86af13c90dd62f684f306ea1abc4ea43758d260dd42c2901913c90dd634984f3201a1de41ba89b10d0e131c48187fd13850dd62f689d5075a14c430a83750bc51bc68108692889f0f8c1f087510b32205a1d6c3ad089e264a35ad0151385113e22785ed09e6274c3bc8c130aba128a227c5ed138e13cc4d1844f12791abe4d68945089f0ee42274689919e4e7a325c5ed0b32167449f46498c961d1a30ac75107c60f7c1f085990e2621aa25bc7510b3212da2f6c69311fe17b43fe89be8bdb185434986890a5a167c279858f1dc616f4096877b0bda268c26389ca8bdb0f741f1858b09da218442685ed13b9185632486930d1214b41ee83e307c2163c2038ee3019a04b430a88ef0d33162c2ecc4910bb213b230ac69309e612041ce861507ba29a4806877b0d1644ac4ee867512c51a4e1d6899a8d13167c98046878ef61de44f044b787c60f7c25b46638dfa13c21d6c3ad0c9326fc279881911fd185645686ef204d113e29d85e2875b4b5422789dd075a0f5c4f243ad875a154c30a8944875b14b41d689d48c2b077449246138806100400b94e28a37)))) (q (q (ReplayFast.packedGroup 6 0xaac08c852d00f21fec8128ab1157e051c570402f85b62bc40178a9315122afc1ca82b30e2a0d34310939e805f163c930852d05b62bc45498a89049a0acc1358ab10ff62b84102859d023a1574a0b83ef11d205c4348802f03b23d62135ca890b3a072415983950ea20ea41a885331662207440f8ae923aa21741ba8ae1023a1bf41f784f1025a223c13543e390361fea16dc77527223aac1f186a9157a52141e192d7020a1444923945d27b21a3436f414195d605045348a0084db3e1c389853b119e1e4c32442278e1a15442b885730a4a16fa0bdc1c90b3614c426c865e8283280457581410eb6180a0a0c14115e22a842c79261020e1f6c35b84bd026a04620a0cadb140205045768acb15262a2448483950b3a09b416d901715610506578814115da2b2c3458a93157e242415b83a9072a0d3483e83cb06da207c1d087e90fee0ff20a0c28102822b2c57682b702f62ac20a0c3c30b461d54164835b0b1e0e849dd87fb07fa0e440a082271f7e3f04168866b117e1384459417b95da2b2c549890902f60d4445e881f10461fa442e87950b1e401c36a80cd023a4924096870d15c21fac57448c782ee3d9a45bc0cd0929206e0828fdc902b1c4c57443758aa20dd23fdc3a12776050417181d48fd7162c8b24443a25245cc2218e268b77531c90a85ba861716b41c5830a8edb077c2b58b1e89df0e6491b4483890613ba3aec2b714e115ae0f181df162a16049bc856a8cbf3bf440a456b820616042b581df1d6a197c2648b328cbf14e42c981df0b12197a336c15502a6281a32fc5b1110221745928b030dfa523a181c0e506b6080c8fa830304a20a9c04e82271e8516060f185808b2b4a843a4458191ee077c08185ab0ad614e47de872b02ee156c59a8b0d0e2605547cb456b83be2caa28dc55b1f2d027e082809f02290816082866c820703ac10281030cbe2b0a102c0eb040a146a290c10715b9048e33a8c0a81d703ac0818a8881d703ac2b585210b564e2c0818a010ad603ac1e28521020616ac09193fd0d162bb448481070d6e0abc2c08235023a152c2b081110dde2b841f791368ad7040c3d780eb077a14842d585948a43040c50081e1020603ac2b58521159519b604f81188ad703ac081866d098a15aa336c0eb020616242068af1157e244c57045958efa485a2b5c56b15a9132e1b284ca8207040c166424f820e3d1a081c1e303be081458a40ff81fe040c019420581d60ef49fe836501d616542d583bd242e1df4102868b27fa1c0c08387db0d6e0abc33682f10b0208bc11b82350c361bbc0884205877a485c3be8123873a093c07282ef0f0e0964a008123040a052a2cac0eb077a4ff408386ad023208d41554581820e507a177c0e505dd15ae08386ad283d14862d38580881b041ca3742eb877a093c60e40eb81d62b6c2ca80eba7e603ac55081df15fd03ae0758a8911fa10341df91d311fa10340758fbd0b2e3ad42d38aed09920bac3458a93056a19d485143af8daa0472175cab1157e0d2c1638eb515da13241df80e528022b84357812d109e150437e88b71102220c3fc885d0f260bac278874f03f20fbc323916f023903ae47e840d077e474c0ef88fd081a43e47de8b0d069e0ebc75a8b33099216242d58b03058e03ac345890715f609341cb8521019a50040968b250e061bf46c5856a8a43132424987eb200d03ae58183bf0b4e1fec2e580e501d6500459286af0e061bf445b9221214e1d748c88765118e4d14290475d851241a2369c2b5005d1036369840d15b51b4e206859583be2c7a206c595081a2a822cac1df15fe103640d8af10b2a206c3b686d301e227ac206875c8da7206c48684c907ca1a5c46887950da62a4c2c48595121a13241f288d310c616c447d854a921b206c3b68aec91f70394487481b91f62432249c58910c6206c249490d83be2cd247dc59503be162447d876d03be2cca47dc4c911f60f92206c4c908191db63b68aa103be2bfc3b6c91915e2246454488fd0eda243448a891903922a4c55f8fb9119a0edc8708ab09233077c59a891511fa1db41ec834503be43e45868fb90e2a233c3c9874921c2230a48ac76d28d623f2489c541004d1db6489890d11fa24547de8af10b2a2a4c5448abf03923ee446688d3076e218c558813f15c21db493749159402244e0ef8a171226077c59a81df0b122c3487c8fb90e2a0d3c01388cf098a1e4c08e8749164a1bf458180b3027d244e7de88fc921b23f44868fbd01e2039457880f1121e0474262854b0b12009c55f490f8166046a486c8fd1f7a077c07890f901ca162408d8b35121a1314937490d804e2c32485c4c514b10ede1db8751296920c632b82468d4720c43518ebd05123ae2439d3790ef9067e0cf8872921319d454949078cea2bea482c6751691240e56b83ef15c521d697c83109063429483382871db1152e2a585491599197e0f08a8087bf006c1ef43178e160c5a17ec6cd10e90bce17e82f283870d9c0e1444f8a8e113a300c58f0e4111ee22b93088857093c23d40478c02011a177c831049e0ef41cd82ee802710ac00942258bee197a0d5c1ab04491ac61a786b0920310cc91a48ff8d221b4e33a86d291fb3c2c81948fb91a6218c87c85b091f30d347dc91cf0a670e5429948f783be2c52369c2b50da5009e2ca80268d4b0fe491186a50979) (q (ReplayFast.packedGroup 6 0x43ac131907886b3291c40342d98ee22f82089cb9302262f6a109c3631829044e37e834b028d03ee07d85870b12044c109889f0b5d084e3b68ad88227506407dc02701f6084c07d889f0eda044c54440fb82263f6c58f8113004e3f6c1ac851b09de0d9c2d58b2505b20474a0b83ef0752156407d913e87530b5c2b183a885b3194c7ed82d90aaa0f721b3cfdb0d16009c0898afb163e16ac3c28b3306ce19d48c744ef8b5213bc8f585730ade0d64329802702260b5c59a8b0d162a23e47fd85848b53044c57d44ef86b2044c277851b8a5a0f7459044ef86b2194c7ed811310ca19e432a85b106cf2ccc2648b1e86b3044c50b42bd8c961e320e1c7150e99009e01382d70e0d009e2e48367057a009a089c1df03c2070c0898aca85b31aa407d8abd26d21b8a089c1c3022607845278653179a078460091eb05b20d6413580f30d5252121acc2d70ac6198a16cc1e1111e2ff45278c010b2e302c43284c90fbe30120e1c2d70e0e364c089c11303c2077c0e18aca853f03cc16c41c382261dbc0e1865303c221946008bcd0f4a30120e1c11303c23032089c1df05ae16ac08983e5038628043fe810305ea156c28d829e83870ef41ac85bb09dd044e2d580270da60f9a013c2d70b5614bc01384f5028a50047ed91eb06ce4b945ac85a9038606fc08985588fbf3a04907884e8f4b056c36a47078a5e0f92352cc0502b62f3232ac87f23aa2c3459a878d1655194e1ae87068b7753543c045638b56158c9c545a98f4a3f6ca6e802102f90d0e32a82f084570f0411583428b03531c2dd92150fbe48622b5c43322bd14e632986590361132e1cc84ca87cb0f940134493854e073a1f2c3e509263fe454484f505ea16ac2ad8a530a3705dc3958abf02b64f32260c8cd0fee234a249d379092607841f28aca89272a241f2c3e50926294c2c083e50ffa13d439581770a72077c2d58a19140e1c4c0aa851a89270f941df91d307cb078c0ef8213113e15ac58840a58eaa16a42604027902a009c05283e50da629b21f2ca6d053f1ff4075c76d15d1029601388150fd602940ef85c915d1029659480a5163a162441284c923a20efc33c8b2d07ca234c4318b210b6102963fe8a6c804f20543f580a5090203ac24986d301e212040758367073205143d2802125ca0a7c24080eb288e29d42c48a6514861504013890b0d4a232a249c8d1090203ac07891eb0f4a15cc06692e514e2132407884810b8e28a4532854109264ed445a88fe91a3120407588bd86ce0042052c815117a029214fc2c902da0a7a45ecfdb06ce004452f413f8a822992065c101003d004600881450f4a035c07082e30ec2026c0df40a5814a205446893e6814b205445e80cb163e0d9c0088399014a1722065cfdb1419029616a83d1070e04fc052809b00660b7c06548e3860a071245ec8bd102923463fe8102917b040c3fe8a16904b15ac54248158752198c0f08b2a8cc730141d4c3a903c2223c1d08103028a073c0088815149d0ea658a888f0fd604241d4810300222c7c50b83a1028a073c1ee938d019a0b8c592855515f6026c0b58b1b072a0acc0df84c507de0d141e5881f104a21244318663092122ce2c8888b01ce30b2457c0c1006515262a48bf8911f227c7ed821290cb00440a287a5102b038406b82e30ec2026c85f4809882e15540588527284211b407091ec8fd716145b94707828a1e941b88fb28da70d9c15ec2bd07b117262d588730cd11616369870706ce2bfc51a91eb0ffa0514a00858517262e5c06b80e10a8219a43f58eb5173e47442e48751070a2dfc5a08fb31f72009c37c8761119a234c5cc87f790ba05ea3f5c5ab10e51c1e57f81e117111b4e3698a9503be2bf2369c6d30e0e2a823e6caa71f0d1c1e38387fd0ed91b4e109889f0da61db40f08a788da72a642b58b848d2f1a5c12686d289e74dbc279450382aa1c5c28147c78a6e2fd2343c7130d0d1b7e38b8a448dab1c643c685cd23dd0bb633082ec8d6b15fc4048bca8d330594a3c4691820a108a055c59101550c1e32483068d1b01fc25e4325864a11aa32fcdfd032a3c5a324c64910ca110a324c43b088e112470446219c4e1c7421a8e14860f0c1c712460f8c1e48ca2f6cbad222500761c3825300390d1e0bf834684f3041c13c82aa8b7f18dc25e4525870e0e2c1b1833889e3196c35a846a80871ab402143db87b606840c58dc687b737fc0c48f7081eb0ad407a43758236206c16f43478a7a1a62173c5ed21ea15fa16dc5a9020e0b6a048c425012102ae073847701561f3216dc6b727c109ae74083db14ed051e38988e3286103fe1d185e301ca073c0a3813d01fd094608389e683d70d1c1734171a1820f248874147815e04420a0c35107e501ae12880ca805f2804017806b14d62baa035caed15b62bac5348147005e2bac0a0868b121205c40838119077a13d41e3858f27fa07ac930870d046a1f1c08e8015055649cc26384ab1dae41948aa806b11b905c6484858f080e1c34377811d098e44ac1f78a8315222a742ce88ae828f05040178aeb14d2051c8108aee828f2b6c34589090b1e101c810870d0dde2b5c4818d9c82832bac5348adb005e0504345875b102a2bb4484800d1f7a1caa0a0caeb005e4084578402f9596280456d8aeb14d2050457582db005e2a245508af10b1e1674356810724c2) (ReplayFast.packedGroup 6 0x1ea40968a65142e232452f41df804e29ba095c027181103ee0138f3a81e3009c52540ef949e03ae0138a75204229ba013c0eb27e60bbc1a1802701f6285c0ef8a0101de03c45328a6d16b204aa1a1ca4f068640ca19ac47725cd0bd615c8a2a81a7082c3ed86b701a50bae0558bd2859b04940a5413f85722892052d2270a02029207dc2cd027e03ea166c2cd05d60bbe1a1870085d704fc1a18a4e859b04fc7fc42b18f0a1a6a09fc2b1027e1ff416682b1804e28042e880ef1402009e3fe802681a7034c15841e38c720cfa0bdc7130e2e2f3a0adc6ad0086041c77b41598c821a42097c3ef0239040e02181070d5a12f44f3901281d7009c3fe80eb01f7078c47b40eb804e1ff41a18ff881b303a434087b30942046a013c343020604fc574813f068603640758ab1004e0e1206cc343027e036455880eb81d60d0c09f8ada81d703ac1a1813f02b20e141bc8aed09920cd47de8abe81d703ac75a838481d70d0c081813f15d216ac075877d068604fc0ac838506f231bc06c8adb02f62acc0978aae81d703ec075402785de009a075c343020603aa07dc385027e0d0c0ad82eb01f62ac40bdc343027e0de456d810302f63ef41c2415b86f204fc1a180d907160bd4551815b06e10bd61a1813f06f22b6c081817b85ea05ea1c5c34301b204fc558838507764ff41a28343027e14dc5508ae10dfa051c5784385868604fc3d78379868604fc5444371820604fc5548aab15661b545514359a4be0b4a1a1cfe501dd0cd62cb853706b215fa15ec71905790cc629885e0864b14f428142858eb61a1a069c28501a507ae1c981ea85b3166461142658a5a1922128c54b15a1083e0828c1a82b321ac01740d985ae0f92035c0d900d504fe0bf876c81ab16943d040d387160cc2001c0d50006034a097c4c9025d04262c0811c81df04240778a64825f165c29b87cc81df03ec077810904a204bc0ac855514721c0c09f92a1234e1ddc107415981de042453680fb142e28e4260815884a303ec381812f021203bc09f92a104a21554132868b0b8e467a132c39d0b22526490581d301be04f43cb4251821203ec9508a7114721c0c12880ef073a16ac53684c114860cd43be82650d16171c52f84c9231509961b0839d0b22526490581d301be04f4019816917660292128c109142d04be084854101de03ec0978a3925423ad4107ca750e3605665ac8a42825f03ec084854101de285c51c815901f64a842cb870301de16ac3be91a70ab204bc5289194825f0e7419a85912932482c06f81d30ec206ec7d483d5222607641de834b07522912095ca1714ea1e94521410981de0424296812b0162279c08d836b025d074647181c6825f02c44718d568257145c084c0ef073a0424728881b160a0e141ef82e301ae10143b0812a82471bf4617410981de03ec0848123025e3ad45ac81d102f630ec624872917cd05ee0bd8c4117c2056c16c417b8b2e162437e84c102f62fca0e8cbbd177e2f143d28ba882f71d447c388cd11a62174431817b0b6104be077812301f63ad45ac8b03166a2c943948b0c824703bc0ac85ab07ce03ba089cfbd17dd042607780fb0ffa044c35d8eb516b2042458f8c31041e30bc260812317b9044e07787fd025e044c618416ba37a04ce0ac877c822703bc3fe80fb026630bc07785ab0982044c0acc3bf1ca1044e1ce87fd0efa31bc19a811317b904ce3fe8bb8825f03bc3fe8b1e824713642c986fd07723e1c389892f119a233c469813310ba483443184eb184613fc4278159122104265d28b01176a2edc3d28bba81df04245a98109149e042428d80fb0b5604bc0b580ef0162155438187ad0de2469c09187810b4e1aa420b9439238e11b41a1940681df042458a859702d6162409780fb0b5604742a484c50b6222043fc884910ba30045d7839707de1bf438184eb0aea15a40968491091e033413481d1039e0dfc8048bcd02da09443c087250da203bc1324251a29e397c81b416b8212146c5fe412f8212146c07d812f17fa05ac1288b15180a300429b8baf016216242d586fd09b21c0c1ca86a909822f341e183790e160dc4096814323e2216c42e8867117613fc3a3840b0c8e0c9437043718162243c1b88363037d130637e834b0d690e562c485ab0f0230346cf919509823e1a128c0fb0a3604245fe85ab02471a2c3c281230e061eb48de41e1820a106c25d416b81f6146c0848bfd0b1204bc08e87c7098a16c4440885d175e3014600815f8dfa5242097c5930b2e2c4a084c1e115f6078450b81e10a66094408484f50a3603ec2d5816b164a1c0c37e8563015e04bc2aa865b290104be0578b250dfa05fc08e83ef160a033437783951c1e3dfc097813300c6057c047416b8212059c0b582e3160914ce07d8b02872b162426283ef0a7e09bc44085b10ace15942ec426f909221742bd42518a36078458f410983c2146c58f8b211656285c28d80fb160615bc59284c5023a042426c8251072a2bfc1a886fd05660934299881f0fd221742758487091209ba2b7c0fb0a362c0c3818593021216ac2d88b251102220c44484d90dfa0d4442e8793104e2f2c29984eb161a2bfc1f7811d1c6e158e3458b330f0a19d48de4525827a00ca28dcedf149e078476f8a1689df45fc894848d1cfd0f7629286f50e4e1a9c15443a9943a290434b8a2c86cf))) (q (ReplayFast.packedGroup 6 0xe060138bea86ff009c56f4379804e310a1b8c027158d0dbe0138aac8687009c5724339804e2baa192c02716dd0a5e0138af8851b009c5a7422b804e134a113c0270999078601389fc83ab009c5c3415b804e2cba0acc0271849050e0138c4c810b021403b846a826304fc013802f01a7293c052c1dd142d02863bf87a90ef9010e5278035806a010c5fc40798aa20a5a01ac027181200d40ac870c806b009c052812d06862b2c60283711812300458a807917fa162c0a984d90a5a02842c78a690456034c34583ed26be13b4430884d006a0e843fd81d503c222da01ac7ad006a3e82052c02706862b2c6048c0100f202840a18a6904560b44069868b259a2ebc3d681311e6901e65e98027181201e42c6834301ce227c0524159804e15c46048891044e1544268930f01e630340a6870b130e2c52050c0271812163c1eb870d00f32c5460680a11809010e0138c090b1e1094600807917fa010c5c48a6916a6050c20183ef064a302c930900d2722056455c80150a5a303458a83e3159616741da8c010f5a1c0c5d7909106a6113c098901d10b63c8c38591d502964bac34784dd051a03547664079884a050c4594043804e10946008c0914d22d4c0a1858f17fa100c1f7832518164e44606926102b6041c02186ad0aa6046403c84bd081a08d43fd8135179a127c38a90da864b1aec26386750d1644aa0accc05162a1dfc0ac855c8457009c604858f04560ce2050c3b90142234c7f4422b804e3024527858f0e1a30142ab8acb064a02cc1154325804e300458a859b181207241688bd3175e1eb43818bfd02623cbc65d836f1e4508ae0138c09149e163c386855715960de4357889f0456009c58a8c090b1e1c34602815314d21d4460683d701a60c941bf422b804e30242c7889f17fa0784600858b0742155c0a1802323ce1c3460284d9162a2b2c0a9859b14d20724409886904560c9603e811883c3009c60484710b420782115c02709b230247fb82d9064a1c2c6068bcd0b4608ac1e188c51f821dca1bfc027181229a43a88cd3181a0f5c3454379804e04b458a8c051596054c600859b1812293c0e4858f0ff64bec3d687031f223dfc66c811b01ce2ff41b7c58b0905050e00d801702862fe452780a985c602a408d4143949e009c1b8842506de005c00d8c0905c649240a1855c86e3009c96a8c0886df009c604858f0b3e16e40138c0906de0524168436f804e3024600855117f2154c5658baf0f5a1c0c098836f06e2009c604858f06f249240708a4e86f32fe402d804d00a6062470783ef244e2ff21b8ceeb1f22016c0268f7f087e37221b7c0271812154c5658c01175e04c438187ad0aa22fe42c785130a16005419a8bfd07c20fbc7919121225e01342198e0e869712bc3b94343804e18046044339804e498460443318c0e49ea050c86d18020284565815305b102860138c01181221b4058855705b230041dc859909ea053435281c506ba0d143d68713014105660138c091dbe2ff43008bf9180214c40ac8c0d0e26162c9cf88cd10ba057c1988bae82b3009c27a8c0927223aac3ba85570d522af4a42815925ad0cc60138bd718110c1e3ab875903610bd603d842285e3190c13182671cb10bbe80982e9895a0a2a168c58f27750aa615488f121f6440c39e91ae85531be443e90fb233a1d0c882429d9be242dc22590a684db099408e42578b4e0f142f282a904ae0bc2132c30704ca09b4221843f226909b622594ce84ab009c38185ec84530fe434692228427009ca3f41f38e821cfc83d413f83be163c0498ab914d903be0138b088127024c5eb81de8127024c51c40d398162d4c33a8bfc8127034c5a2809281a703bc0ef80d3027e2c5404986e9179a30341a5871e827f04fc077c0d30126077c37480ef166a16641988b2481df024c0ef86e90b3603ba09fc09303be034c3748b15181a166c7c383b9119e48346068713078213d460087ad0a620b6480e814d068a088c10983dd25f9034e0698a1714ca130452140d3942e08a4069859b027e298c1988a72827f08a40f980d304aa04fc29a8a6684ab08a40f983ab0b360d441c980d30dfa14c419882f5079620843c994710e9e1c2c323877f0e060d8c473422998162c5460080d303be1bf4298877f181a1c0c8d3826d197d07ce0ef809303e6042c21540d383be034c5278a71142e28a41a883ab07e620843c9822909464e6c296870b0b2908a60698a4f142e0eac5388a2906a20fcc40e87c10b36024c27a822906fe0e041e0822306c60b4419c833b029a235c8fb81da8453077c50b83ab06a20fcc4108793103e1fe41c985a30eaa024c1e0858f03a64a84532812d05d251c4162870b0722493c1b1829c81a7077c04984f5074607cc2f187870046034a050c5312039002635583c504460d8c00482d105521c8c12a80a10451024e0ef8bd7012628e2173c0271781051e0138c3c81bf1c4c36f409383be037c0498a170b360f5c077ca750662299206fca350126285c538839305ce290c3ae835105ae4a843818ffe8127293c0498a6b03bd024e52780ef05de164490594991dc6037c09e803303be024c5ce8b9715fe1bf4260826d16fe2e440b485571b71024e50b8a4f01de0bbc90580cd239a07242cc875b05ae29945388a2911de0e5c15a88cd254214c4049836f028d0bbe0778a4f03be) (q (ReplayFast.packedGroup 6 0x77a179c05d0c32001c00f80c7105a0bcc1d1821485ab04a435042a185420ccc1fc429f9bce37ac3618dee853b21ec36186c921750a66182862a852b043425a86e4850718dc1748422834f029c04e80328327064c0d3818f1ebd064636686c72211033e0c880cf1eed073e0e7811c84db14e4125426582f6057c33b425d89162f8a12bce2b032a3cb212ac48304aa1afc6f381951e1109566f781951e210936174855c845704640dc80b30ab9084e18885bf0cb9026e04d92b884233f940ef41f984561a7c6c841eb9e32065470040df81be29b20edc70503b639741318e7a83b709841339004839f08448158df5086643320b3c7cb102d058e2668e6f090e39c2086c46b021a04720a6d04907060baa041c083046e053411a816302ce076c08d81190182073c01941db827e058a0e7ccb300ae09b20b1c235029a08dca40816283371b3c8d64163865208d40a68237023a0cec13285192636058c20185910669058e0cd8d671ae6112463441598dc20eea0a6c329029a0fe480981590a4205760498a6c82b30ca40bb414d846e08d4236811d046e08d419d41479fca04fa07fc24d056a0572078c5011785036618c8e968023076c0958381069a03643c081df01e20ce41dd80af00220b9c0a38379053203fc0ac870307e61aac36d83c51fca0a741598324828f056c14f8b8c81ff0e0417382c7072602bc1a683a70b4e0a640ac814707e6150c07f83cb1fca0c9415983c50bca1c2c5fb88b9117620043fc8ac503d6085c0fc883104ad03fe2a185a7058e0d341d3881d103e208440087f90f261c440f586930e9204b40fc86470e16091c2f28773042e0fe41be831b03a6053445840d983be03c419c80d900230e040ad80af06d20044a6f8379028e1564220826a81b3076c0ef80f106720eec0b183790256084c1c080d902b6050c2ce81c905ce0b1c0958393074e1c547f383b3119a233c46a87f9100a209c18e83cb05060f1407f832507e6097206cc12b04260e0442b83c504aa073c10b83f30e06056c17382c707260364192824d0566349414a41cf853202bc0ad81c905ce0e4c1d3825501b20c9412682b3039d0a6648780e71011073e17382c702b2051c38183f30a86349482090af0f1e0dec0da88bb03f23d8c12383190e9503661d180d901ca1c0c1d48809028e0fcc0e784c102b2150c0dd848e82c70e04173815b0afe201c436816283b703c419c838103be0dac0ad81c903b60b9c7f28325072e0f64275859d0766093414c83c483b70b548e884eb074a056c2ce87150ebe233c90681db117a0de20edc15b02c73a040a340f182b60eec078816303be07241c083b102a2438417382c706920f6463792171d6a0f141c381430b3a0c7c18d8803100e0edc3e2832503b6039412c80f30476044218fc59d078a0e040a883b10e2a0c7c40388050f8a233c0ed82930ec5058e0f983e481e305fc0b1832101e10f960bf80f08643058c0f9c1dd0069058e0bf83bb078e1ddc1f28143070216740a8834f0e2a0e3c9cf81df05ce233c46988050f261f140a3832103b6151c07987490e9a058c1b28add210207cc2f78f56899f0efc9fe435d86a62f0a07ec35d01f9112e78686c91e1d0cee267844b0676134470b40bf814e02fa29fc00d098b131436086bf215114de1258f4b048514ce0c481951dc9146e77581891b6d145e0c48db48a17175c41c450395a63f32280c6fd187d13fe36d877c89db42cc35f90b489d713ac3bd8779189d13ae0a1877707750bc61788e6682eb1bdc169817489b3163423b8ee089ab18dc811432b848e092c1959370885b194446f4211a19e437c2168df883af19f410881d6805f1394017430b8f02095213bc39f04f60c2c13b44d3a5ee134c88486c92201134e97b84d30d8643fa269c6bf25ed134622584311c65112e267833b088e10bc70c433b889611242b541f583ea0cea267c6210e3a113421b9152884f230c0ee87ac821b109c3d387dd0219106e210841b0ab9133686a90eb091239ca21fc28b0f15109e3d384cd087e109c70c44cd9c1210cc88d44858ae629ea1f7c1dd0085057e59982b70776166c0e483c715da2f5c5348bc3187e1c0c26685571852057c76f8c3482bf1bf429884d90902162c1f7868b07c2057c6a69149225e121442d44cd8b1e3cda247c3ef22750f565eb848e856f0774599428d89ba052a0eac1d5051a0adc1ea44c982560adc1e244c78efa332a0eac2b505720752142d0c1295e42e20bdc28502f6301a262d0c30d9a464a260d31f1089074608781d085b3054c7c385cd05b1128e2c6900289432dc46278675186d12464838b1e83c3054c0aa8b0a81e303c40ee81e088df11bc13644839e1e06546f643719c5606247c7436f8cbe06840cb8db48593120c1b8835106de0b24247c89f004d0b26241813f03c103f61648093028a0e8453680fd289a05b419f8231037d120e1aa812a8887182c30886e687bf1e141ef8254888303cc4f342fd85fa21ec36386cf235110ae11e86e0882f0054a2743f7887e504a017c44107ee21bc1ca4027804e00ba116c027045901b6013806c881b009c54343f3804e2eb21f3c0270fcd0f960138bec87c7009ca4443df804e2e9a1eec02710510f560138b38878b009c5cd43c1804e133a1ddc02718950ea60138c32872b009c2a7438b804e13521c2c02716f5) (ReplayFast.packedGroup 6 0x3f4c7ea86650361003e0008dcd00ca013c7e6862500d2003c7e384531f8a17dc01e83a111364cb4988400f8002013c6e680651f9a1894034840b021a4cd47e785f307421e2444a400180d2016c2a88557000a013c7e6846108b6003c7e28fc70bee188c00983a1112e225490892730001004e034805b0aa2003c03a845b1f8e11847e28041000a013c7e687c905fa1b247eb8fcf0b6616d405980ad046a29b47d680131cae030401981151faa13f479e81292589045646b84af0bae04e2009c0131cc101060278fcd00d204542308fc50bee116c7e3805b0aa23f0c00282450e761d047eb8fd51fa643f47268f3d00823f4208ac04f0495031e569822c80b7016c7e28069022a3f1c22d8dcd007a013c7e68005018e225c44d9211265a499424081f902fe0cf20fcc06908b637340c78f3d0a26156a0c7c189004d056630f84b51fa1031e06381151f8e013c7e6805b1f8a17dc0028069096a2b4c7e8861f0741031e03481151f8e116c063400186ee398472b800100e201cc9328f3d1f5a12041828235004e3bc40cb8fc2822b016c027840b021a01a405981de80b701a402784610496056403484611b9a114c7e38067009e3f34311818f09ea0dec41e830d03f2045412382a503ce0cac187832906b63cf48d18ef100b60a341474115800a3a7c0ef806d022a1b2499a8fce83f301a42308dcd08a63f1c033804f1f9a188c27a837b107621540028ad30715063e2ad815980d211846e684531f8e019c0278fcd0c4605fc2aa815903763bc401c818e82b300147e68fc30e761d047eb8fd51fa6393452d8ad302b101a60278fcd00d2373410e800480d3013c7e6800526960c747e28fc7268604d47e987331fa9013e0348fc7009e3734232800523fa0ffc7e2404f800a01a47e38067063e117c7e2803d03f2155c02785c30c623eb411b8fc305aa0df441a87a30342024216ac4810342009a149c37710821e8c988404f80d23f1c18f845f1f8a00f4033804f262107e67eb80691f8e0c7c22f8fc5007a019c98889010f323f4493982d51faa18b41bb418f81221e243cc4069800a4dac79e845903f20a4c0c782371f5a0b7432b83171faa07343f0830d063218bc6e6803100d23f1474f8357088a10e477843178526373422c9247002e001401894091f890b761498dcd0c6e116443c8fc5006200120c7cdcd0f923f0c121818f2026154c28384d9004d0a4e0fc81e50aa61f2428384d9004e4dac79e82410f6d07e69b5845907e20c5c74f81f903ca0b741f2829285bb07e41f88fd50c6e116416e82411fa61cdc7e141f9862e3a7c002936b1e7a11646e683f5006212047e2835726ee3bc435d81f8862f00149b58f3d08b20c5c6e680311f8a0d5c9bb8ef10d760fac3f2431787e23f5422c84b51fa2189c22284f526d63cf42b081bd03723f0c77882390b9e3eb2149cfd11faa3cf40798ff107ea090411c8317067e3eb4155829307090fd607980051b9a00c47e281df0ada015c08a43f1800a4dac79e8459026a491c6e6801700623f141ab93770ada3bc435d83eb890207e21f2c6db1fad01a69b58f3d00d211649df87e3265a09046e680311b223f141ab8ef087971e147eb43c18aae4c021dbce3d23060c7c8b440ff858e0e5c07f43b380f612f21d7c675075d0ec60ad81dd0ca60ce214bc1dd052d0d0e60f8331068506c631d81f0823b04bc08e81b110850e9e42a8226874b0c7492d912e874310943264395884a0f021c8c42507290e2e212838a871f10941fa437d884a49d21bdc4250825025e212809686ef1094888433b884a103a113c425044d0476228811c866b153408e433387e20472046c08d02390cc629d811c865f10dc08e4321886a047218fc43302390c76218811c863710bc08e431588520472189c44d02390bfe223811c85fb4c5c28141f5878607d2179c6db10e90b563b284fe83af16940eb42c5887a3eba07ec65301f90af61d08492855300f41fb42a18dae0cc214fc77507d50a760c081971ed50a6e2c79249009a479a139c43b023909be2e2810c81b309bc06c8e9b06263b1206cc31501b109be74a8eba842f151408e420b978622745a841a9922e1a3a061c07d185502260bf80c3011229b2061d00d0ffa163c2e59021061e1cac0bf81770ef61a2c0a88715069e0e3c0068f7306ca02da044c19302a61c6427a830f02ee40843958cdd07621ea4096858f073a101c3c68fab119e234c3df8805241a1e4c3e28a7701e614f41a783770a0a1ac40d482bd1ee60b14205808b042e0f341c880892542030c15f41b18b1609ba0c9c407004e039c500408789222cca02ec0870c3214a402e80c78232077a02ec61900ba17142d085c108a616e2043c0870c32017400382a5018e0a6c49c84790c8a064c0d8419d85fa21ec14e84ec8327082c08384df09b2077a043c087018f4cd42e2890f0b8a24e40c984b308a616e40ef40878c3208cc2e2822f1272021c0c9848108a6109429480c7096616e20c9c58d093a0c6a063c4b50dc20eec26982fd10f60a7c0c980c6810f0fe449c8481000e17142298425045e1864294823305420bcc0438129096a0b5426c849b0dc20eec17e887b053e0674063c3c10d3e025a043c05d07f20a8419793b31272001c2e28453045e021c1198033018e20b41398e5f05fe0aa2139c0c104e613dc2c6831b921e))))) (q (q (q (ReplayFast.packedGroup 6 0x52ca00405f8c521b1c02f40918d9e087404b869f044d021670891fd1c41020e898915b25e638ba038ce1f23fa38b2036d3d9240101a6124824b202609ba02dc7170e262fc2027c04f23b209cc6f1404f9bce058484340418c6201cc0f685ff03fa19843e791df01321c3c9df402f80023f2c0178dcd00d2003e020802f1b9a00047e581a3001d01060178dcd0002018c0328f3d1f5a01040418fc2808300bc6e680651f5a019c7e3864500c63cf40008fcb0e861cf47e992511fa9003e0178dcd00023f2c0368fcd00823f5439e87351f863f4c0078fc508aa3f1c2bb88410f46016a007c00f090201c40008fcb00823f5439a8fd30e7a3f0c0178dcd007a0014048879d10aa089c35d870306ca0f2a007c02700da3f340178dcd001e3f1c22a8fc501623cf401e80011f9601047ea87351fa61cf47e1804f01221e7c43880ad27923bc2038c06d1f9a00047e580411faa1cd47e9873d1f8601c47e384551f8a021401380b12792000401781c0816300bc6e6803d00023f2c0208fd50e7a3f0c02781ad1de213941c8924b012102160178dcd00da3f3422a8fc5007a00047e580411faa1cf47e18481046e02447d6879b0f3218bc90891df071e07349df84e51e7a0c3c77881ad024201e40bc407180023f2c0208fd5005e37342bb88410f4600bc04b8dcc808300bc6e680711f8e013c020407180da3f340178dcd00023f2c22a8fc501a20452036c0011f961cfc7e987391faa1bb4323802f1ba611ba02fc06d06ed00be03880011f960214058805f005e118c7e680011f961cfc39c8fd30f763f52058c07100023f2c0d28fc280e3017c01784631f9a00047e58f3f00e23cf402f802f08ae3f1c2318fcd000a00047e580b50106009c7d6848100e6031c39f8fd71fa61ce47ea832d25d901c602f802f08ae3f1c2318fcd00a200140008fcb00e21cfc7e987391faa296c9668fcf09021b24116402f809e001402f80011f963f14058845d1f9a1d142fb873f0e723f0c7e98fd504fe08d479e8fad0c4a00bc77882fb0e5e3f3c24386c907420e9c44c402f830e00ba058c00100be119c7e587670cb23f0c39e87431faa1ffc7e940ad89ca061c1c8408583323bc202fc0011f96017c7e3831b0009017e00280011f9609cc17f8fc5031a3f32027c4f500023f2c198853d009e3f347eb80ad0e721cfc3a28fd51fa63f0c02f80b527d63eb47268027090200140428fc700e6031a042c58d0c82115c916900306b61cba02fc001009e3f2c7e687391faa14f4298808506fd013e0008fcb0a7a0cc4298804f02720dfc0588092809f00047e5833109ea055c0ac804f1e7a13e47e3845d1b9a017c7e18743022b4e8c7e9404f809e04520acc15700023f2c7ea873d0e6a3f0c7e983690e05055e0008fcb0a7a4b6c013413980023f2c29e853106fe02b46e680011f9614f4198800f1f8e11547e28005007a04e47ea87b50e7a3cf47e18fd701063eb4032809103be1e7408c8855096a12cc1c586bb095104e600080ad1b9a13d4027805f038902b60008fcb09ea3f3439c873f0e8a3f547e98fc327d6091a042c0011f96021479e84f91f8e19047e684f50e7e1d147e98fc306c648b2042cfcd015a02143208fc7001e045605a8dcc815b00047e587bd06423f1a042c4f51f9a00047e5873f0e8a3f4c9208fc280bf003c7e380011f96017c7e2845500d34764002405f809e3cf4031800f1f8e18dc0bf80011f960d8c068922d1fa5013e0078fc70f7a013c0078fc7255e3f1401e87bd011605fc0008fcb035a017c048879b24224e9c7e981570485003e0008fcb001e0cba02fc12100be01947d6833702f9013e0078fc708aa3f1401e8637011605fc0008fcb038e490411b8fd31f5a4e9c032804e801f05fc0008fcb001e3cf427c804180ce0cec9488096801f05fc0008fcb001e06b47e1809700821d0c7e9400f800a01a4033817f00023f2c778803901221e643cf91df10e2021400780411fa6139c1c884f50e563f5c3b289011fa10216033817f1de200e4048879924e600047e58f3d09f20cea020c0690002022c31a80411f8a07c43cc927323be019c007945d09ea0cea007c30f066e003a036d295071501a6033817f00023f2c7ea857710821cf439a87a31f863f4c02dc0910e0600e417d8ef0808300f4033817f0082013e41a87a3012101060008fcb274e3f4c01e806702fe02443cc92730aee3f547eb8377067618a427a8f40801f3a9c7d6400180023734034804f1f9a001400786c91f9e010408693351cae00dc7e380670c460a4a020c0050002373402d804f1f9a003c17e80690aa2155c22984b51f8a3a7c6588481004e06540c48ef11e7a021497d400f800237340348005009e3f340078e9f00da3f1c2298fc5007a004e1c588590f463282007c0011b9a0104034805b0aa2155c002804f1f9a003c7d680131f8e114c56781591f8a3cf401e818f09020892009c0ad1cae003c7d680011b9a01040348005009e3f34205862300ce043499a8fcf0be60e8428e889500263f42056c00f1f5a00046e68041000a01a40278fcd006e0b147e284531f8e188c0338b4726223f443cc8013854a079c939832b06520deca598fd4801f00046e6800500d2013c7e6862500ca003c72b8037030a4c447e2879d265a114c42a889b1f8e089c1d08b47091617d44078fd11f9e) (q (ReplayFast.packedGroup 6 0x2ec06582411c6a39240c2c5b50232206c14140cb877629c4139848723fa122419980bb025e06140578239016a032c885919f069e4dac09a833f17bd032e0658fe3203e1cdc0c3c135001906160188273002a38d4724883f0b6a0bbc08c40cb83ca02bc05a818503161cdc0658f610a3e00320c2d0f702c64dac0878f6f1d86076459140cb87920b841358bfe8177426c802814122da39ec1208239021e439482e8ed107921a5414388370fa501be0be86570cb2074461a8a710c1a182c303860900de069405d80b5015e0504065820b063e3fb484282a52199032e1b48bc30196373c70182e5063636b40dd8e068197476418f8fed22320b940dd8f1a81771964303860b02fa195c538806f002a18342eb80bb048208dc0a0822d0232046c065831f032a062478d83051ee9032e0bf83bb1b9e380c6f18dd704c60c6c03992991c0e38342da85b3095e160c701831b1c0e01cc318855d19d613d42848dbd082a0214420936f039902ee037817d0cae19640e88c350c16032c05d83bb14e20614087900e8177182c30380ba830b29c408c811b030e0cd40c240cb8cb21824303860b02fa195c0e88c3514e201bc0d2860d019608e40a0820b063e0684866420b9b9e378c1528df4819705f432b865903a230d4538860d0486029c30486070c1601bc0d285f10196043c160829907b245348498ffd06a60f24131820a85330eec2da82988197182c303811702c6065c0c5860b0c0e0b142458e530196393a162cf2101963df214cca710486043c1608299223a3b2484690550c6201cc77a42c1a19a41dc8228ebf0c6201cc143931d03ba4dca14cc29920763ec4152c3c904c60b84105826b84d62f0a14cca710486043c04e819703160a647ac8f0502420b8a14cc3c905320b043f887ef245e477c10f92791fd90a661dd8281050e3a8c472826305c20bcc80c820a834b452484880712242122c12082391cf2436482b810f079218c403992551d9901be0be86570cb229c41dd80150c1a182c3038609053202bc1208239016a0cd40d281e500de43440c287370a3e44f2037d36b0a220a9486a907721ba41147ec8f690b6a098c03784ab2532435a152c18b0e6e3e020d2d0d9034a062c89d936b1efd0a6632b817d14e2046432b817d07764b5432b817d0776196422280150b1e0ba20e8c60b0cae05f40e883ba84571b3435f822a84d753848e94209827e009a0e8c607094505f632c86fb0c16181c0be820903bd05f632c86fb04d60ea4135817d0cb2005430586070cae17542e9881b0532009c33480af06d61de408d8119275e074435c85b505060a3a14cc6590df609ac0be881b163e40841228fbd186e2ee41d68bda84d7182c303938882fb196437d860b0c0e05f40ef9389075105f632c86fb0c16181c0be82098946297a0bec6070c16128c32c86fb02fa00d415c8a6916cd05f680680351036181c30584a30cb21bec30486570efe2c7c0ee8027015e30bc08c817d01e604042a98c31202209ac147807117b61dac3b286fd06c61a645dc820900650a3e0a086cd0d7e423c0188dee8457423c8fe909c828305048fe831f1c15050688e80311c35044e20a86311bb64bcc828408181024b545eb828f0489020615282990b1e172c08986bb01021a2c96a85a12412038477181410e0608ac087810505c610142ae81251f7a1cac1698007058a525c29c42c58c7e0672003c0071cbe3084350810c84570a942c78ee304564b5214cd2d50b1e3b8c9d7810703720a62040c0810ffa00d2152c1130d76050430141138102044c535803485332b742ae42939f2a0624718408181020774595428d8166518a089cb290282311c04081dd18060224089408195d202040a0858f201a026c3bf80a1080a4822040c3d5160a039c2c785cb015e1c845df870318761bf408c818d00e2020425a84d50845050614690210b46163c2e5803516562db41d582b9052630c40ee83d5004e2efc0a088230f2a0f041d74293a04200d459585a301ce2f4c7d1811b03720774574428f840a1572146c3d7188902ee19a80ba84df0874137427f802a0baa137c08b021a144c0c48f8b00623dea12ed2f30062455a122c58f0ff5079e9798f828213042495281e6845b08b48fe831f1c2508b67118031224901c603891591c5a4bcc8974227a6964c3471642258e06462c4618ed703b2064a0fed17f006238ea0fcd34b261a38a20f8c0312309079e0f381f1064216dc71a41f19c360c4c8b041e79c7646641979166838f07647b541c597de24145ed41a38b3a068a0e0c03123b244da0d8c081020214920d6c00513920124702407180e2448418f8e0e80e300c4038405b80b619da0d1c34d0e2a2f520b1c4cd04ba058a0cdc19b032a06046e2419b8a2e3ba20c9d17522aa193c7c6418f831e44fc8be80311c71063e0c7913323b2384a0c7c27302c238c20c6c6ef1fe6046a0c3c10f053106167bc818b21a105f60279089213e00c46f4417987760f8c34581d52181057e34583e32181056687490cf24b6437a0a8c15b02a20e020abc7fd01ca143209cce3125e6457208ac193067103460408282818f3f7c0bb40b5804e0eec05a8af1096e2b2405a8af10eaa009c538815f17a602ac57340b594e20eec0c9875b004e0eec564858d0efe057c7f78ae681631b340cd40ada44e4d34942811a8133) (ReplayFast.packedGroup 6 0x1403085d7219e023483c8239212e411c3e7863100e6477c9398415277e13d4187872d0bd1013e32c86070c1601bc0178187039a128c02790df26d604fc09ccf6b004e062414e8df91e2601ec9f6404f8cb2181c305806f002a061c0e685b50946013c068813f004e06840cb8e151e4a013497f404f8c0e182c0378187039a128c0278ecf26d606b474c404f830e073405186590c12181c305806f005e183425187790272013c0e881a1041107469b58dc1035b062c104404f835a023c0278e14827308e41578139212a41641e492bc82734dac0f2807b0aa6211c9f78309093d0186251852d21d644ac8c580490d2a1f5c996813922aa064c068818b1dae009c030855303ca38a209cd12b00921a543e7927323be102c016823920ca04e44428ea709ea3e3418784fa839b4b540c3c02f0cae1e1426780a2827716448014139808e1cdc0c3915481470734303806f0276174c32c802f21d6182c895860d000a18248c580490d2a1f5c99687cf24e6477c32b81390e86074471492f30146064a0e8c23920ca45d40e88885008e3a9c7c684f5061e48120e8d1750b6a00548aa80d1044904ee32b813b0efd063e897818f1d0904ee1ce813a838b1b04065413b8c0e183401786570efa1dfc51b860b0946128409d85d50ba60f447ef87311142071438a84c4839b195c3be418f891a053e1348b66827700bc30686090cae04ec0a781391785053e32b802f00de182416b80f121dd04ee32b86090c0e182c306806f005e001409c8bc305c244bc85380bb04c60f248db4139a9c2474c3bf40b5816a38aa098cec11db61cdc76e4113839a376a07cd079210e40f484a831500e62214753909f257e3d7418790a90a2a4f6207bc0bb03f6484c86740cb8196421a067c139226502ee024933f06ce1a5485382632315023e00281ad00e21a54046d0cf21be4bcc6fc404f8fa20182023c07311b900be0178237048201bc306860b0c0e182432c8005035a0234027808f00e200b45fd87cf0fae477c939883301f203dc70a8ddb1b62033c0e8821f20b6011c0da830f0502369405d8b2681ef1964305806f048208dc017860d000a0234027808f0c1201c40d68607005a2fec3e791df24e603e43eb883325e63c9407b804681f33814828911700ca3a9c187811309ea4f6438b8082811f0234027860d00de0014120860b0c124dac0478e05225e3c740a78f76811f02349b5840b009e14b4306806f000a181c30486590ba6033c047918b032603e4795408f80de08dc046936b019e047c027860d0482182c0d68005005e182432c85f117f6098c3eb932d1066023c0bf80f707f61574288813109d20a1a098cf011dce11cc798411f80ca018c7a940cf811a013c306806f0482182c0d68005005e181c3048e291c5a36c46e08bfb05ca13a408f87d50f7204ea046c60d00de090430581ad000a00bc11b86070c1219642eb85f1019e0a0c0468e291c4a2fec27187d710660fec07bc0bb0262077a046c0cf011a0584830917517f61f3c8ef91ab22ee12d476982190ea60c3c317917b259e063a067c08d224e44ac702905117f6098c3e787d723be4cb48d5912d096a3b1c3a980f70c5e085c89887bd019d023604691271c0a0cbc88b408d811a05849799150811b385418a8e24809f06ec02781ed0c1a01bc002802f0482182c0d686590c0e00b45fd87cf24e6477c0138561011a1572016c02d2255023627a8237048201bc3058659011a38546ed80730225023627a865900de0054120860b005e08dc04681cd235602d4089915d0b6a06247c185150a1e020c257862f11263b3a0f6c6070c1606ec32c84a30ac1073682892f320b102d612e912c809f06ec120806f0c16181c32c936b009e15cc05a83410ac1013e30586072006196400a804e816b06ec01385610b6a0a4a027c1bb004e4dac03782410c1600bc11b86070cae196406881a50d460aac08c817d009e29c4360912c809f090408c81df026228c2017c237048201bc306860b0c0e182432b86590be200bc84390a7009e427c81e8de701964dac7ae80f91e1206ec0c480b4834b12ac2ae40b5a6d63d74851908703da02d40d290a90dd618bc3d881cd0ce613ca0d2c41b248d03e6274818301f104c60d280bb04d604c2143c1831f210a0e716816122f104c6240813084d7168411b806f0c0e195c2ea85d306d60d9413588c1073620bc81086b926ce12b43518a3484d7120420387a929ba02f20d2c60d00de001432c812f0482181c01680cb034a098c5b541a58cb201bc12082370c1a001412d933f0f9e477c06581a50176181c240812f0cae17542e983a3105e1ae4810813f004e2c940ee8a48834b069470a8ddb115238aa0d2d2f304ba46ac82c40cb9bce4bcc84a40bb834a09ac32c806f0c0e032c09780bb0cea2daa135c6590cae09ac1b280150c0e032c037860d0f0a12048c790ab07c613249c093ce84d7032c32c824100de182c303860904d60fcc853918b00e21b049d5919084d701bc0658659025e181c05d867514d22daa105c2570d82095205dc2411c5200b40b080ba805b00b48aa41d1a5e63a9c6ed41a581ca23020c2c81b202105f67c681891c51032e32c812f0cae30fa05dc0150482463c0c2917480df183430586070c12195c32c85d3002a05f41dd81d1186a29c40378273090e00c48fe84890666))) (q (ReplayFast.packedGroup 6 0x77c76f80f5013200241dd802504220f8c3458785218246e436291ac804b077c7f280090d160f8c07a8025001203d41dd81d50d6e023a07ac1df0ffa009c00480f523a205141df80a10cd103d600481df0ffa009c0a3868b07c61c0c1f9816a813303f407a8099046e073207ec09901ea08dc26740f581ea044404c823700120f7a07ac0f502a2026411b80fd0012077c44f83e30d160b243c2910e82a3026411b81a2822302641118fbd01ea002404c823903da07ea07ac099046603d207ec0990c7200240888133044603f2099c00b0cb903f60888b5900120eec07e821103a903f604c823700121e1411980fd02fe18e41e58df3210600ec04b879b242248bc34a90c90266424c43c90b127461cf48654133801218141be933f0902096c0bc41118012044409986690223023c088814383da486a088c099042208e431c80090776488c0ea807f0012077c08880e707c61a2c012410383a203ea07ac00903be0e8c07291cd0a19026604c824102ae002c00481df013202cc32e86330bba064c057824102a2157c1a18103028603d40fa4103881a05dc7b681030591055e004877d07b2023a0a8c009094e1da43c241438012077c0058241016606b207ac2cf1d21026600483bb03be050c0f18171078a1ff41ce823d06be0d941b58157004e0f8c345815b064a08341c082e702a207241da84831a3e0b1c1cb8f61024203d498d80cd0131083600483bb064a082615a83c482e3078c00481ed02e207ee0bc86f303bd05c60a181fb0c0e08f40b841fb83be03941f441ed80121e120f1d3af03bd0746004877c839b00246c741718012077c935825304b1050e12181df02863acc0ef8143113e05c20d1c00910e60f620b8c1430c1a077c10a801b06e9050e306800903be050c0b883d90efa0efc1e88399017e08520b8c14300121e140bc921b011d050e306810300121e147a1808f041a0f7a081c009181e4ff2008c877048d002600486bb002100267de800881ef1c2c46c40098012023a049c6e70232024c08d40ef881a231a075c2b9052d023e0ef803502b6050c1f381cd05ce023c07580110702077419c8fe5064a0ae40d140eb839a0b9c0a181df006a05c40758fe501de0de408180f70a6903ae0ef815b01d600d20b8c78303be00d40ad81dd06723f9476f868b07c60d8c0b841cd83be00d41d880110d761e0c0ad81df006a077444f8339271a1a2c1f1836902e1061e9db805180a2061a0e3d1fd1b7d05560aa81531619016603f824304920164610416d8b1a11dc2d0820f0e1a105c16f41318df629c2095d183225e4a8c8bc40f9826203e2077c0ef01fb02bc0ef40ef83be03bc1b0816d1dde06fc0e5811a81df0d8c1e9878101fa0c2c07783c9025506de1b1800b035b064c0f1865c8327002c90040cf845a033a0c3c057023505067f988f4826304c413992a3214104c684382ff211503e684490ad2696427a07bc32505660f1205dd437036d028e073890e81274cd414a40098012024c05d815b1fca03aa049c0930175002635d80110786002404983dd2829024e05183c714da024c10d4009801202ee75a812a8013056c19286bb002202ec35d801105660f1400480eb83ba0ce205dc1dd0672194c1f9870305ce0d447ff40a38d7650a4008408980160c42010ca1703be2f5c013808901d629ac53887a9080e163c1cc82d914da1c34a588a5300420e641b291d3040653849a98a368043077c2c7870d27be1a2c01085c72442204400592010cba18cc37f408983be2f5c0138a6b14e203ac507808914a628fa044c59d0b1e0d3c38a80890d3a1c3446783352962506a047c393025502361b78dfd060a06247b7402d828200b2037c06f0342065c6d4406f9bc2065478140618a2a19c2027c6e1033a0eea023c03b262100be017804722ce47f48bf4047a696496c8aa402fa282447418e912a8017011c027860d00de0014005802f0c0e18240ef918f21e6098c03082c91fca0c92030d1dd01f5013e037800b2155011e2d085db001700bc037860d0c16181c30486570cb2174c2f880150146061c3bc81cd0a5a16d400284a3009e018411c80af004e011c07b800b0f9e41e48ef818b01f24dac7ae4047a1d644ac83280bb032e062c3e78f2b1f1a064c939829109ea011a005c4a3015e009c11c881b000a03dc13187cf0fa6477c93993f50fe60234047936b01a2061492384ab02621a8c00582bb06aa071a046c027011a411c7538047061e055427a81771ed5023e86f808d879200d2030c81b000a005408c883f020e0344911802d0196023c038808d061e1f3c3ea82e1114e20340308e1503424e72030c75b03d9013e306806f030e073400285b501461d6c32c8015005e182c30386090ba60184027840b035a074404780710f9e229c06581ed83da02d43b28737010507b63308629272907460d6804f0816174c32c86090c0e182c037802f002a061c0e685b50c1a001403080a30ef217c411c80f70f9e477c07c81ed03a2154c392816681ef02ec07b8263210d07b611c804f081607340518609005e01bc306860b0cb203e40e8876527b212f418780751d4e4fbc83483092541074611c81ad0c0e061c0e680a30ef200bc30486570cb21f6c519889d1182012c475833f027e127a0d6c04f0816174c32c86090c0e182c037802f002a061c0e685b50c1a) (q (ReplayFast.packedGroup 6 0x54350801f020a4e6403bc179028a02848f481d2803f04140bc8145002a007c2be8125087e12e200fc8ad039204040bc8145003a005406a804d021e06e400f86a1004e01dc01781cd010d03564568101020a046c1828053006604f4350855d021a064c06a40778326499a011c28f016a00b414781c4803b0054027814502f2008c06b801d254a221c0f9864f021a01dc0bf847f00660484103417f8366160c28781291d210076011804f003a05c40d9815d01ae008c027888703e6193c07a401d82fe035c011804f044e12c402993ff021a0074479422781ae013c0a282078f861a2a0eec1971b6106b6794819721d105fe025804d0359035e011804f028a005436e86d901ae05fc0ee850f263e043403b820711b650dc0d64207a63e043425e847f014e4c7c086810f003e06b20eec04f01ae15720bfc04f00464ffc06bc6dd0046013c12c81b3036a4c7c066c10d20260922011c0cd004e09640ae80cd004e008c12c86dd01ae404c04d842323f602bc99e811a81af03340138023263e1b7413840cd844e008c0ab804f028a05e436e86d9263e09bc06b80cd03924d4409c87ad11d2091209cc20702724d2c8fe91688273448418e914281af0334086817f11d204e4014c02901ae09aa09cc1dd049e12e4592857d0a56296c58f8aff025e072415f8afb11860acc84840cd802a0a2c238847f08420ba408b80cd0cde0afc09c8285025e0fbc592413982720a161f78b1e8273010c0ee8b2502722c0a13ec27d1e510a0e18e8f7a84df4e4c0274227809e05fc2ae802302fe1b7498f804f002a051436c8283050a0434145842108fe0afc38192a1044e09bc0c48f90844f38f41138e0e850b01349f792ff07650a0e0bf8223035a1f0c3079493254209dc7978f23006236da13bc19503023722011d31f004607243454271815e04320b9d09524b6421a011c68b004605cc25e8089004a09c4a588a7084e33e2c76a912903b208a6592812f14bd081e8c183a522b105ce027814502e601d49f787c282e7013c0118179280605cc08641a5a252454c850906323c23b52011c88700461a2a09cc58b092a212c42f844e81bb1bf4097912e8047072409f81c9004a008c099804f028a005400e80dd04ea06943bf8283084222fc15f836d093e04e2011c1c909320e6c099804f028a00547de8285040e404c21182470492008c13883cd1375081e17484ab04ee49641148206850b0e6c027814500f60bd412c80ba85070bd480982468503439c866427d9e4a496c78e42778d0a49ec33341f38dba221c099408184ee0202043c08703e6171a13bc27d05fe09da13ec27d063609cc88d427da2520c548a9427781020c84951911680bb092402e824a810302048939119063a44d2040c08122a2496c8b94081a3fa4d2c8af400981020022122c245001101e603c800884d70a6c0044269853e002212ec4b70011096660b800884a713640044251a6020022112c4850011088e168800884370f840044219a042002210bc7210011084630a8008841f135c004420d87ae0022104c38d0011080e8d2800883f71c3400441f594d600220f8d015001107b63d4800883c74e0c00441df97ae00220ead24d001107461fe8008839b101c00441c994d200220d6d2490011068e2e08008833f48a400441998b3e00220bcc5b3001105c62a9800882db1544004416b8b4200220afc5570011056e3ba800882af1dec00441518ef200220a4c5bd0011051e2dc8008828b16d400441438b1e0022098c58d001102c614280b111da461a095d1d92331044613e835881570024073811b20920e0c5e9858d244e4b6c05580ac82130024013858d01ce046c0849227015a4b6a084c14d004d040e96d8008815b00242c6847b234a043c05640fd804e03ee004858d02da489a07cc0f901f638bc9a58e3e81f74c340f840f9a28a384410e913081eb014408640ef8332065471a40eb86ca1dfa072c2cd0b05027e930800881333a2c0044095a6160022047d00d001101ae7bb8f8324b63e2a027d2d5001100960988a5e803b487c004c009004a00740814025811e00260278fbd009e0074012817f00121e14158870307e6156c1a391a6809f0074012817f0012013c1b683de809f0efc9fe801d004a05fc027809900120eec0ef80e50ffa50049e483f3023602cc2b0818d04a2466c09586cf01f1007600e804f03be080c07280ea803b00740358095009e0e7c04c800903be0394101835b1a7a09dc2d6866f02920a9c04e820707f2027c012817f0132158408440eb803a013c1cf8009033e09ea00ec04f03be03a48fa838723a6023c02781df01d247d434180eb009e00940bf809900120eec3c2801d081a05dc0778f9d0d9e3e52075c04f0606077a035c04f00d6077a04ac04f03be3d44047804f03be3d4407a404f812a0024027877d01d6132c07d40f5877a002426340eb81d6010a027c09503be026400486b705b61a2c027409581ea0c9404c800903be1ff41f1868b01fa4304859877d077e4ff40278765001a1ccc04a90bc81fb002410483ba81eb00241dd81d501e903ae00483c701fa03ac07ac78501ea05e2075c0eb078e050a07ec0eb078e00241dd938b03a903ae0128009077603ac00483c70f06057c1e380090f0603d60ef80e70b22026400490b90776222c91390ab25e21b0c86240258672) (ReplayFast.packedGroup 6 0x4640a5812502860724003404782be017c0848057008e003c03080950bfe00ec08c8255096a023403393110f36484491792710cea0df40ca8f091e0a117c2254061808e018408c815f021206240af816d11561c0c7b1406382f212bc072404780c2046408d805f00ae05b40af80b71156016c36686cb000a011c03180671f1611647c1405b82be05b400481cb02120adc38180351fbe08640f0805b0e563e9a05bc15f00be042402b8195016e02560f682b70069018608c811b02be017c084805702da018404a8195021203c405bc1190d9a00141058047096a019c792409582be017c0848057001e03c401d811904aa12d4046806726221e6c908922f0d663c2422581af08be3c12046c1951e0d018602988ab029604940a181c901ce02dc0788061001e00ec04687d7265a4c4403180671eb63314350408d8bf649c433a812280c31b34365800505c2011c031811f1ed608dc7c5405f80ae057c030809502320234063845308be014437386e102f205140ab870300be0a34015836d065212bc06480e981ca109c51e40c98e0614cc0338047084e0322023c03b17f61f4402340c9832a3bfa063c4f1023103060ca81a11e250256074811902360254073865b051a1b8425a94d8814707ac0cb8db6812b046404686bb00ae057c1b6865b28ee0c3c3708179028a056c25a8703021a03d404a84271c3e38f405186230be60ca41d08ddf26922252051c2771b6d025608c816d096a046c0af88ab0012039c257840901ca142c6318c5309fa31c2030c16d02be01840048119011a22ac38180951b7637c40a988c2812b196c030815f0232046c047817900a6028c0a186bb0dc212d425794d901ca003c68b84751a39018635d805700c236a478482a91e0a114c22f8f071e1a11d4007805f80be5362030d47702ae0234381813b084e37c202fceb31cbd015e0af80b300ae042402f811a80af050c04a80c1018e057c35780b302360b8c09281cb023207240a1817900ae1dfc3aa858300c20db41e1922b0cd6041c7df406182be0304059811b023205e435782e3024a050c06380570efe1d542c184af011a05b4455817d00c20f6c363835c818f02cc08d80530232023c2bc81790d76057c0a184b50db612bc0728c6b1ab635fc23a87d881830234059811b018e07b406480b302be04641b7819b01820db4a54807d00660c9c09480eb028a1dfc0bc86bd0696160a075ce49032a3ce2064c0c901d3055ca3b40c98166057c08c836f03360db4194865b00561b8425a810d29b203a472f40c7816605b40af85eb0335017e6f681890906017c7b0408d82be0422030c15f02360464046810880af1c0c0af810902da046c02b806101e2230c064836f03360f3c06340c98232046c0a2817900a64bac004817d02a633547b080e50d8e12bc7cf4061832a062479a8fa100bf014c975405782321c0c722805f01e205440a28179005a057c08c811b1bda38a463586cf0d8e38ec721845901d6015c6da84af00a6039202fc02d02be04246fe802d02da057c1b7818b1156371202bc0c90256050402b812d1c9200b40af802702da37b47148c6b02f2051408c819b06de01f409382371bba01cc02f8e43095e01842c18fb502ea33aa02bc141005a11a430580ef004e149c02b81a3042d05060818131005a117c80140c981920654098802d042e0422064c0c9005a057c29384690c16015c0b0412b805a04ac0a084690c1605860d1809e8283386c016813b82be0654084412b9c3600b408d805701c611a40af80c9832a009a016c13b02560324016413b825604ec70d8e29063a38ea09dc13b043a0c7c8b3413ba2fe16dc8aa412b827604ac0fc81fc827704ac0a0813b02c238a41398e35028a39220b0c12b028204ec0b0803122ea05148c7414198d600c46b4413b8256027c9b583ed027603440a08dc51b4e076408c82288283027c068812b00624dac1f6813b02fa009c0b8811902b904ae0b981d302fe050494d813b00ae060c9db812a830704ec23b8131051606ca0bfcd7f1a92182c165414183a605cc0bf912b228207049b5818303a644ac0e0817322824dac0a081732282009c0c2813e830705c40a0802682ff184c0e98173083e07cc32788ad02fe1f9479981831f3107ce3f2812b825645fa0e9c1731c1638ec064c60b0802182c064929a82e705cc70581d31c6a0bfc71441d383a6144c0f988ad033605fa0f9c1d30a0e31ac12941d398d607160d9861282e708740b981f303a6071430941d383a60874289817c83e70874189917483a70c4c10e9175043a05fc6b481d30a0e094a0e9c17f038b35a40d9d29b04a6015ca0485d70ba61a24270417f804e05c43094173843a44aa0a0cf7d0312382a082c105063a4d2c78d41059e4e47f478f4083810602160428031063e448a06cc1732141035e38180f1027103566f28e1b04c63742062d16b043a388a050c6c72341021e8aa8e1522ae0c8c82c40778c6e04ca025c6330265007e00f8119022e12f4025885100ee002c1094077803a067400f84bd023201ec0bc84bf022e03140258033026a091403b8703178606e409082d3004e157407882210c360504118833f17de07dc1a480d921b2412c8778e632205007e00e81c9003e028406b802701aa063401781ed010d035600f80d481af02bc0c6810d01ab064c03b40a1828a)))) (q (q (ReplayFast.packedGroup 6 0x1bc00881b70266012c0c9800b00ee177c31c82090fca04fc01a8887005e09e4011808300e6044c05a828911c1004602a8011021a0174379813e80bb057c10d4011827e00440b5815f02e201bc04d93270129004609f813102be00540b8816b0126489c0c1901300aa036c04d8389002101660278259028605740ef81ed039a172c09e81b903760b8c02c811880ab0964057815c80130024536403b89ba157201cc55d009d00de13d82f100bd004e10e803700723d3404b809100263a6a01cc08b00ba3e9c2fa821d012e0e843a086251ee608bc7aa40378c8e00dc01e803b007239547c08f4d1dda186449c825f05ee015204bc89910aa0e2c10e40918bf20ab41d08f890c3e12d47d2405d9b96191c02e82f90e0501767cd821d02be3dcc0d08027090202447b240559f363dcc3a08fa70c2e015402e82150602088a02ecf9b1ee61d147cb8f931eca0f2436787411f4e096c13a82c3001a1fd43f985f3265a226409b8f89017e372c02e80f90342025a05fd34308b64d2c7c040bba6c2001c2378ab71cbd02e62528005031e462a038c071276e0edc05c85b7063a38b205cce1f043a4562037c04f02e20574057811b01ce01ba044c1f101120822037c15f02e206340378185017201c40ef87028173077c37c815f031a05c40378185005e046c01a80cf0dba00b40e480e1184200141318b6b16ce03745a1408580d606040424093826206cc1b98efb0126006c00b843e816f005405c81c5016d02e6018934b1c8102de709821d228d028e8fe8dac80d701ac05b80a31ee901ce0398f7703ce3702039c073063e00c47ba40b1828602c205bd34b23fa3e12058c1ed073a1abc05d40ad9e3a36c49798f2481470a0c035408d81820232050c16b0971024e24b931e810b041413e4073838e36f2036c073018a01b418f8e4080e7461c8ae85b71c6101b618e80c4808b01140ac402f805e032a031c48b04ce2d9a030cff523fa401202fc16316cd016e73b91fd1cf50126024805b0916053a024ce6923fa39aa022c09323fa4d2c8714035815e018403181d502be05c40228185030e00d401780490792017c042820d0e55017e02f807280c7057c0b88045030a061c01a806100da04cc0578049010a1cdc2088070807f375c18f904e806b01840af8063006a02bc12585c502be046408d806f021a038c01f81b1037d024e869831d219900d6057815f030e05c40c2802f00c201241e4806303aa00d2031c06102be01140db800b015e05a40b285370236046402a88ae808b057c031818d0de6057c022406380c202bc0b8815f019901860af81bd036a0464030818d00c6024c0db80a08127018c0af8061031a06f408c83690126028608684b502d6025600f804c8127018c1b5815f00c206340de8171030a012c0368133010a221c023800327aa0992031c15f00c206340de817100de06141b4806280e71c2c134817a80df04640868093096a0074370406380c6011c1164063803a08b2030c1bb17a5017e044822c809b050c0a44049809247f40188df6809337d418f90cc808f001c0a28015023203440038187011200b4001802f008e47f418f8e0d0cc20224706880b1bae18e411b81331bea055c1e487030f5a01c2023c187005e02240168047223e380c0248fed017e08cc610904f04b60282024c03b04c62fec8d087d3209e1fcc16182370501011e0c3802f011200b42fe8031090e387402381570e0601c43d683c91bee10ac06a8dd11356012445188a510661e441fd86fd0401011e0c3811b005a064c0998c35010a187431c907f0172038c6ec8071184207bc37580d505d900be01791fd00623792017cde3063e4212001c007000600bc0ce8119096a04342e28047048e092c2ae836316b9011e0a6818c805f001c00186bb009604cc31b81870045000e35d80070006011c026802f0482064c09990eb001a41fc2f3402f805e067403d932700be463a026c0470006001c026802f033a01ec99380b100bf051400a84aa809b011c00186bb000e09040c9804b0266003431b907f009a016e84d91fd2119013636381910e6e46d2001c003008f001c022cff3029a02b2007c14d0ab9000e0038703008a067400186cd0d92347484580b123fa051402b90988007001c3818045002a02bc00380470d9602c40a2819d0212003c003823b000a098c02b9129046a069484b810f0fa639fc27787ab0005003e0d6804d001d015e03d84ab264d011e0ce80d900f64c9c05881450955011635d82410326012c099853f0c6e08ac02286c120f21cdc8534045a1da1cdc8c8400fa1d206b40c592eb1f15001e05981190236017c02b816d02be011c00380531156050c00780f100b5003e00786cd0d7e31746f980631bdd003e6f38c650d8238c40318e2a800f057c02b805f008e001c08c810900c2003c6f38005041636c404680b7008a12d411b8bfb1c2a376c3e7863100e61e22007c11901e61b3435f86c9001e36a462d8c5904aa37ac03785ff008a08dc25a845f1baa37946f18487183220ac41a91df0f223a9c10f927101fe07fa030c15f012a0422003c109017e001c0518060818f120424389391b5902de36586cd1c4d028e11e8703014603c404686cd00dd02360ee8df8808f011c05f808d03923082046c15f008e02fc003805f0212018608c8bd3012a536425a819c800f) (q (ReplayFast.packedGroup 5 0x914003400f800a014405580010812110c0a2860b0c221b84059890f15ba12d4446400581560004102816b0286072412887fb0d16001a001d2310dc10006001808f002a00140d38011009e00ec129801d028a02442c1847d0002015c09a809d0ff61c0c00f82d3085a1b82002c003011e0054027814500020244080847f00ae12fa001c001009e00440a18015049a0462000c005009e0004001804b01224b5c00f8148800b000401180038006013c007810d011e051404e80a700ba004401482bf02de06ac0f680888007013c007810d011e051404e801100020424042806b0316011401482bf2792035c09c8003003a1ff404940018002003c086808f013a00140878157012200443848027012604e41228702800b0004007808f00ba001407d801c800b003c000810d009e023c08b8015028a017404880110dc212bca27826a8003004401c808f02ae1b740ad804f0c8e003c2968011005a022c11c809d048208fc0008005005e045c252827b006e1074079802716ce062c0cb84c301260f2405c8b4d16aa2bd49d1812f023a06a4898912b20a2010488b402f805a02540474005805a023c04a802d000208fc120809d011e055c36e800f094a09ec01b804907920014131826100b50016008800f094a009c08b8353167a040415e4001847e023c36e800f009e0004002806129d2043c01784a504f62d9c03184871cb500be030826703b647f472d402d811e1b74007802f02360464016803f00e6011c0e7823d04fe07245b38263000a00c418f91fd1b9d01ce007801101f900fe08c811b001e00442408027007e08dc0e780478342062c0cb8073060a36bc05180ac807f00442408027011e1b74016800f005e1b6c02380730546062c0c481cf047a00fc1b881130a46001201fc487007e373c2918e0c808f00442408027011e1b74016804f0232046c007807d060a021c0e7823d0106091402340878022120401383450342065c04680c70485020e007802f011e1b7436d80050106021a04ac10f29d1024e1228426801f003c0c640918022066401c400f809e004400740319ba200c47f64037894a00da040c0590229017602e808081130204005849f06da0112041c40b0d761b6c36e8257011a00b411e8237000a044c131936480db01bc01c406982ae078a02fca6d01be4a843368fa680bb002c2ae4055809e2f0c51c87fd03921a2c001403584ee146a011c04b04110046027800b801600440b8815f00de01540da813f00d2012c03b8089003d0046112801100aa057c037816b0972012c0364011801606d402a815f02e201bc9b5864f0f7a07c42088887016e2062005c05502be) (ReplayFast.packedGroup 4 0x1640bb80810e563d947c9816b14da000c2408131000a372c003839510a6216490887a3001a3e0401e8c1924ca4c447a681471f36019403384590466417a006c53d1f2e117c7cd86cf0025001e19a855d1f2d0016000872b00b205dc7b2800302d63e4c00293e10406079431e807b1f36108c367845b00d229c2002c0010e5601640bb8003026229b40408005033e4d34942853d1f2d0016000807500b205dc040872b25d214bc000870300bd000e000805902ee1cac7b28f9300063e6c36781f514e1000e395805902ee3e4c001865b00d9000e000805902ee1cac5388f650d8e1b347d282a1001900060a1800102d600141028149028e000c36e8006800705ac0a3800f00020814001801b0151003e0b58001020211fca0581188007000400180b3001e000408c84ad08d5000e0008205006600140b5801d01421b8420c801f0ff600a42ea816b028e0004050845b023602ec00286e101564d4400184191ff605240ab8011004e0814015826d24460ca4074800502d605240ab8001002202ac0138205004500a60b581470002028422d80050dc202ac20c801f26a205240ab8011004e0814183858301ca04a4011c0930069007e0f4867f0cf6044200ec001001e02cc0008119096a11aa007c0ab000205ac1028051081218440078147000f))) (q (ReplayFast.packedGroup 3 0x5ac00081310026000c5048005042207ec4f9800905b22922002c0070002004c0018a2f14e228243f688cf0f2628ec081852d0016059ca5881c280071d6c02c800300f20054000800702d601e423b8103002e006497f820f26ce4ba482684b5000a030a00bc477026224da009c75b0206004c0018079002a05ac23b8131289e03b408589368027001c0f8875b0efd003e0008a008007000406f8002801b026405e81d0800f05ac00381570099001e000806f14020004069400588ee05ac25d807f002e136c0b6820f000a17145478246800b05b4104810d0c6611dc9fb810d03ae04ca001c0030102055400440038002) (q (ReplayFast.packedGroup 2 0x15450b92a1024204941a983b90b3a0b6480e80f714d9003e000800714e252c40018025000a01640f681cd0042014c38192a10162460c03b80708017000453a8219000b001402140098a5a027a002c01100020012001c1030002000c0058005814a003a001c0031f7a010a001c0030086000412e8a748007) (ReplayFast.packedGroup 1 0x102860022000c007000205ac002800f00060164013800b14ca07b41ce8021001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39372 : (runProg 6 (evenMask 217) (s39372,get4 s39372 0) p39372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6275 := (m.poolC false [10, 53] [60] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h62 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7532,(R u1 Z3 1)⟩,⟨Z908,(R (R (R Z4749 u8 8) u62 62) u126 126),Z908,Z908⟩,⟨(R Z1759 u106 106),(R (R (R Z5736 u62 62) u106 106) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2530 49),Z6836,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3759,(R Z7641 u88 88),(R u65 Z127 65)⟩,⟨Z1148,(R Z4928 u79 79),Z1148,Z1148⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨Z2776,(R Z7011 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4044 u8 8) u62 62) u126 126),Z7719,(R u103 Z330 103)⟩,⟨Z1353,(R Z5238 u79 79),Z1353,Z1353⟩,⟨Z2211,Z6416,Z2211,Z2211⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7219 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z566 16),Z4466,(R Z7804 u104 104),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z5531,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6660,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7360,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3616,Z7548,(R u65 Z24 65)⟩,⟨Z962,(R Z4803 u8 8),Z962,Z962⟩,⟨(R u103 Z1809 103),(R (R Z5777 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z6854,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3813,(R (R Z7661 u88 88) u104 104),(R u84 Z175 84)⟩,⟨Z1191,(R (R Z4977 u62 62) u126 126),Z1191,Z1191⟩,⟨(R Z1971 u104 104),Z6156,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2812 u39 39),Z7084,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4108,Z7738,(R u65 Z434 65)⟩,⟨Z1384,(R (R Z5292 u79 79) u106 106),Z1384,Z1384⟩,⟨Z2236,(R Z6476 u88 88),Z2236,Z2236⟩,⟨Z3042,Z7252,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z582 16),Z4556,Z7825,(R u16 Z582 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5587,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,Z7389,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R Z7575 u88 88),(R u1 Z41 1)⟩,⟨(R u84 Z1035 84),(R Z4845 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1832,(R (R (R Z5852 u62 62) u106 106) u126 126),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z6873 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R (R Z7681 u64 64) u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5002,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6240,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2844,(R Z7120 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z491 78),(R Z4234 u79 79),Z7754,(R u78 Z491 78)⟩,⟨Z1411,Z5434,Z1411,Z1411⟩,⟨(R u60 Z2254 60),Z6536,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3067 60),Z7310,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4616 u62 62) u126 126),Z7849,(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6771 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3460,(R Z7500 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z7605 u104 104),(R u1 Z89 1)⟩,⟨Z1107,(R (R Z4883 u8 8) u106 106),Z1107,Z1107⟩,⟨Z1859,Z5992,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6952,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z284 78),(R Z3990 u8 8),Z7698,(R u78 Z284 78)⟩,⟨Z1322,(R (R (R Z5040 u62 62) u106 106) u126 126),Z1322,Z1322⟩,⟨(R Z2133 u106 106),Z6352,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7165,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z536,(R (R Z4362 u62 62) u126 126),Z7777,Z536⟩,⟨Z1445,(R (R Z5471 u62 62) u126 126),Z1445,Z1445⟩,⟨(R (R Z2294 u106 106) u124 124),Z6596,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3235 u64 64),(R Z7338 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z787 16),Z4719,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6818 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z7516,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7536,(R u1 Z7 1)⟩,⟨(R u84 Z923 84),(R (R Z4773 u8 8) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1763 u106 106),(R (R Z5745 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2550 113),Z6842,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z139,Z3764,(R Z7645 u88 88),Z139⟩,⟨Z1155,(R (R (R Z4935 u62 62) u79 79) u126 126),Z1155,Z1155⟩,⟨Z1937,Z6096,Z1937,Z1937⟩,⟨Z2783,Z7017,Z2783,Z2783⟩⟩,⟨⟨(R u103 Z342 103),(R Z4056 u79 79),Z7723,(R u103 Z342 103)⟩,⟨Z1357,(R Z5253 u79 79),Z1357,Z1357⟩,⟨Z2218,Z6432,Z2218,Z2218⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7230 u88 88) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z570 16),Z4492,(R Z7808 u104 104),(R u16 Z570 16)⟩,⟨(R u93 Z1492 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,Z7368,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7552,(R u65 Z28 65)⟩,⟨(R u84 Z972 84),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1820,(R (R Z5784 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R Z6858 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z180,Z3821,(R (R Z7665 u88 88) u104 104),Z180⟩,⟨(R Z1196 u88 88),(R Z4984 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1976 u104 104),Z6172,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2821 103),Z7088,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4120,(R Z7742 u104 104),(R u65 Z447 65)⟩,⟨Z1394,(R Z5299 u79 79),Z1394,Z1394⟩,⟨Z2240,(R Z6488 u88 88),Z2240,Z2240⟩,⟨(R Z3047 u124 124),(R Z7266 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z589,Z4570,Z7833,Z589⟩,⟨(R u29 Z1555 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6752 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3373,(R Z7396 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7581,(R u1 Z45 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4852 u8 8) u106 106),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1836,(R (R Z5862 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u60 Z2636 60),(R Z6877 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R (R Z7686 u64 64) u88 88),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5008,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z6256,Z2044,Z2044⟩,⟨Z2852,Z7132,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z502 78),(R Z4250 u79 79),Z7760,(R u78 Z502 78)⟩,⟨Z1416,(R (R Z5452 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u60 Z2259 60),Z6552,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7314,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4652 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u16 Z1623 16),Z5657,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),Z6776,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3470,(R (R Z7504 u88 88) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R Z7609 u104 104),(R u1 Z99 1)⟩,⟨Z1114,(R Z4889 u8 8),Z1114,Z1114⟩,⟨(R Z1866 u104 104),Z6008,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6972 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,(R Z4010 u8 8),(R Z7706 u104 104),Z289⟩,⟨Z1330,(R (R Z5045 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2156,Z6368,Z2156,Z2156⟩,⟨Z2893,Z7183,Z2893,Z2893⟩⟩,⟨⟨Z546,Z4375,Z7784,Z546⟩,⟨(R u84 Z1453 84),Z5480,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2306 45),(R Z6612 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3245,Z7343,Z3245,Z3245⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4734 u8 8) u79 79),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5697,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6822 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,Z7520,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z7540 u104 104),(R u1 Z15 1)⟩,⟨Z927,(R (R Z4778 u8 8) u79 79),Z927,Z927⟩,⟨(R Z1788 u39 39),Z5757,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z6846,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3773,(R Z7649 u88 88),(R Z163 u8 8)⟩,⟨Z1165,(R Z4959 u106 106),Z1165,Z1165⟩,⟨Z1946,(R Z6124 u88 88),Z1946,Z1946⟩,⟨Z2787,Z7039,Z2787,Z2787⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4078,Z7730,(R (R Z400 u80 80) u88 88)⟩,⟨Z1363,(R Z5259 u79 79),Z1363,Z1363⟩,⟨Z2223,(R Z6448 u64 64),Z2223,Z2223⟩,⟨(R u60 Z3004 60),(R Z7234 u88 88),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z574,Z4516,(R Z7812 u104 104),Z574⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5549 u62 62) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6683,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3328,(R Z7374 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7556 u64 64),(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),(R Z4817 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,(R (R Z5805 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,Z3829,(R (R Z7672 u64 64) u88 88),Z185⟩,⟨Z1200,(R (R Z4989 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u103 Z2020 103),Z6196,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2828,Z7093,Z2828,Z2828⟩⟩,⟨⟨Z475,(R Z4202 u79 79),(R Z7746 u104 104),Z475⟩,⟨Z1401,(R Z5306 u79 79),Z1401,Z1401⟩,⟨(R u60 Z2245 60),(R Z6504 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3051,(R Z7270 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z599,Z4587,(R Z7841 u64 64),Z599⟩,⟨(R u29 Z1565 29),Z5613,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),(R Z6756 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3385,Z7491,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R Z7589 u104 104),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R Z4859 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1844,Z5956,Z1844,Z1844⟩,⟨(R u84 Z2661 84),Z6918,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3884,Z7690,(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1293 93),Z5016,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6272,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2862 u64 64),Z7140,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z518,Z4322,(R Z7769 u104 104),Z518⟩,⟨(R u60 Z1426 60),Z5460,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2273,Z6564,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7323,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z4668 u62 62) u106 106) u126 126),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5666,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6797,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R Z7508 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R Z7626 u64 64),(R u1 Z103 1)⟩,⟨Z1128,(R (R (R Z4899 u8 8) u62 62) u126 126),Z1128,Z1128⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨Z2737,(R Z6984 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z296,(R (R Z4024 u8 8) u106 106),(R Z7710 u104 104),Z296⟩,⟨Z1336,(R (R Z5056 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2160,Z6384,Z2160,Z2160⟩,⟨(R u113 Z2928 113),(R Z7203 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,Z4406,(R Z7790 u64 64),Z558⟩,⟨(R u29 Z1472 29),(R (R Z5508 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,Z7349,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4739 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,Z5704,Z1725,Z1725⟩,⟨Z2522,(R Z6826 u88 88),Z2522,Z2522⟩,⟨Z3546,Z7524,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z7544 u104 104),(R u65 Z20 65)⟩,⟨(R Z957 u20 20),(R (R Z4783 u8 8) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1797 103),(R Z5769 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),Z6850,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3795,(R Z7654 u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨Z1172,Z4968,Z1172,Z1172⟩,⟨Z1957,(R Z6140 u104 104),Z1957,Z1957⟩,⟨(R Z2808 u39 39),(R Z7060 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4088,Z7734,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1380,(R Z5272 u79 79),Z1380,Z1380⟩,⟨Z2230,(R (R Z6464 u88 88) u104 104),Z2230,Z2230⟩,⟨Z3018,Z7245,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4546 u62 62) u126 126),Z7818,(R u16 Z578 16)⟩,⟨(R u93 Z1527 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z6696,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,Z7383,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7567 u88 88),(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4836 u8 8) u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,(R Z5838 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6868 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3858,(R (R Z7677 u64 64) u88 88),Z194⟩,⟨Z1216,Z4996,Z1216,Z1216⟩,⟨(R (R u103 Z2024 103) u104 104),Z6220,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2835,(R Z7099 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z483,(R Z4213 u79 79),Z7750,Z483⟩,⟨Z1407,Z5426,Z1407,Z1407⟩,⟨Z2249,Z6520,Z2249,Z2249⟩,⟨(R u60 Z3060 60),(R Z7286 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z606,Z4599,(R Z7845 u64 64),Z606⟩,⟨(R u29 Z1569 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6766,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3417,Z7495,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R Z7597 u104 104),(R u65 Z69 65)⟩,⟨Z1091,(R (R (R Z4866 u8 8) u62 62) u126 126),Z1091,Z1091⟩,⟨Z1852,(R Z5981 u88 88),Z1852,Z1852⟩,⟨(R u84 Z2670 84),Z6948,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z276,(R Z3974 u8 8),Z7694,Z276⟩,⟨Z1309,(R Z5022 u106 106),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z6283,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R Z7148 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z530,Z4336,(R Z7773 u104 104),Z530⟩,⟨Z1440,(R Z5466 u106 106),Z1440,Z1440⟩,⟨(R (R Z2289 u106 106) u124 124),Z6580,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7333 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4704 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5671,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7512,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R (R Z7635 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),(R Z4923 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z6998,Z2763,Z2763⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4034 u8 8),Z7714,(R (R Z323 u8 8) u39 39)⟩,⟨Z1348,(R Z5217 u79 79),Z1348,Z1348⟩,⟨Z2198,(R Z6400 u64 64),Z2198,Z2198⟩,⟨Z2946,(R Z7207 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z562,Z4432,(R Z7800 u104 104),Z562⟩,⟨(R u29 Z1479 29),Z5526,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2319 109),Z6644,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3300,Z7355,Z3300,Z3300⟩⟩,⟨⟨Z883,(R (R Z4744 u8 8) u106 106),Z883,Z883⟩,⟨Z1736,(R (R Z5715 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R Z6831 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3564,Z7528,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7533,(R u1 Z4 1)⟩,⟨(R u84 Z920 84),(R (R Z4769 u8 8) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1760 u106 106),Z5739,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3760,(R (R Z7642 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1149,(R (R Z4930 u79 79) u106 106),Z1149,Z1149⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨Z2779,(R Z7012 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z332,(R Z4047 u8 8),Z7720,Z332⟩,⟨Z1354,(R (R (R Z5245 u62 62) u79 79) u126 126),Z1354,Z1354⟩,⟨Z2212,(R Z6420 u104 104),Z2212,Z2212⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7227 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z567,Z4474,(R Z7805 u104 104),Z567⟩,⟨(R u93 Z1488 93),Z5532,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6664,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3314 u126 126),(R Z7362 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,Z7549,(R u65 Z25 65)⟩,⟨(R u84 Z967 84),(R Z4804 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1815,Z5779,Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z6855 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3816,(R (R Z7662 u88 88) u104 104),(R u84 Z177 84)⟩,⟨Z1192,Z4979,Z1192,Z1192⟩,⟨(R Z1972 u104 104),Z6160,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2816 103),Z7085,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4114 u62 62) u126 126),Z7739,(R u65 Z440 65)⟩,⟨Z1385,(R (R Z5294 u79 79) u106 106),Z1385,Z1385⟩,⟨Z2237,(R Z6480 u88 88),Z2237,Z2237⟩,⟨Z3043,Z7254,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z583 16),(R Z4563 u106 106),(R Z7826 u64 64),(R u16 Z583 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5588,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2411 109),(R Z6712 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,Z7390,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R Z7576 u88 88),(R u1 Z42 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R (R Z4847 u8 8) u62 62) u126 126),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1833,(R (R Z5855 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6874,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7683 u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5003,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2029 103),Z6244,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,Z7123,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4246 u62 62) u79 79) u126 126),Z7756,(R u78 Z496 78)⟩,⟨Z1412,(R (R Z5441 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u60 Z2256 60),(R Z6540 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),Z7311,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4619,(R Z7850 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6772,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,(R Z7501 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R Z7606 u104 104),(R u1 Z90 1)⟩,⟨Z1108,(R (R Z4885 u8 8) u106 106),Z1108,Z1108⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨Z2705,Z6953,Z2705,Z2705⟩⟩,⟨⟨Z286,(R Z3991 u8 8),Z7699,Z286⟩,⟨Z1323,(R Z5041 u106 106),Z1323,Z1323⟩,⟨Z2150,(R Z6356 u88 88),Z2150,Z2150⟩,⟨(R (R Z2890 u88 88) u104 104),Z7174,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z537,(R (R Z4363 u62 62) u126 126),Z7778,Z537⟩,⟨(R u84 Z1447 84),Z5472,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2298 45),(R Z6600 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3237,(R Z7340 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4730 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6819 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z7517,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3581,Z7537,(R u1 Z8 1)⟩,⟨(R u84 Z924 84),(R (R Z4774 u8 8) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,(R (R Z5748 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6843,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z141,Z3765,(R Z7646 u88 88),Z141⟩,⟨Z1157,Z4953,Z1157,Z1157⟩,⟨Z1940,Z6108,Z1940,Z1940⟩,⟨(R Z2784 u126 126),Z7029,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4062,Z7724,(R u103 Z345 103)⟩,⟨Z1358,(R Z5254 u79 79),Z1358,Z1358⟩,⟨Z2219,Z6436,Z2219,Z2219⟩,⟨Z2999,(R Z7231 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4506 u62 62) u126 126),(R Z7809 u104 104),(R u16 Z571 16)⟩,⟨(R u93 Z1493 93),Z5542,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6679,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z7371 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7553,(R u65 Z29 65)⟩,⟨Z979,(R Z4812 u8 8),Z979,Z979⟩,⟨Z1821,Z5785,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z6859 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u84 Z181 84)⟩,⟨(R Z1197 u88 88),Z4985,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2015 103),Z6180,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2822,Z7089,Z2822,Z2822⟩⟩,⟨⟨(R Z455 u77 77),(R Z4194 u79 79),(R Z7743 u104 104),(R Z455 u77 77)⟩,⟨Z1395,(R (R (R Z5301 u62 62) u79 79) u126 126),Z1395,Z1395⟩,⟨Z2241,(R (R Z6492 u64 64) u88 88),Z2241,Z2241⟩,⟨(R Z3048 u124 124),(R Z7267 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z593,Z4576,Z7835,Z593⟩,⟨(R u29 Z1556 29),Z5598,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6753,Z2435,Z2435⟩,⟨Z3375,(R Z7397 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7585,(R u65 Z62 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4854 u8 8),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1837,(R (R Z5864 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u60 Z2645 60),(R Z6882 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z244 u77 77),Z3881,(R (R Z7687 u64 64) u88 88),(R Z244 u77 77)⟩,⟨(R u93 Z1286 93),(R (R Z5010 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z6260,Z2047,Z2047⟩,⟨Z2853,Z7133,Z2853,Z2853⟩⟩,⟨⟨(R Z509 u106 106),(R Z4252 u79 79),Z7761,(R Z509 u106 106)⟩,⟨(R u60 Z1417 60),Z5455,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),Z6556,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3076 60),Z7316,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4659 u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1628 u64 64),Z5658,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2495 49),Z6777,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3471,(R Z7505 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R (R Z7611 u64 64) u104 104),(R u1 Z100 1)⟩,⟨Z1116,(R Z4890 u8 8),Z1116,Z1116⟩,⟨(R Z1867 u104 104),Z6012,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2726 113),(R Z6973 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4013 u8 8),(R Z7707 u104 104),(R u78 Z290 78)⟩,⟨Z1331,(R (R Z5049 u62 62) u126 126),Z1331,Z1331⟩,⟨Z2157,(R Z6372 u104 104),Z2157,Z2157⟩,⟨(R u49 Z2895 49),Z7185,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,Z4378,(R Z7786 u64 64),Z547⟩,⟨(R u84 Z1456 84),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2308 45),(R Z6616 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3246,(R Z7345 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4736 u8 8),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5700 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6823 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,(R Z7521 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7541 u104 104),(R u1 Z16 1)⟩,⟨Z929,(R (R Z4779 u8 8) u79 79),Z929,Z929⟩,⟨Z1789,(R (R Z5759 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3774,(R (R Z7651 u64 64) u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1167,(R (R Z4964 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1948,Z6128,Z1948,Z1948⟩,⟨Z2789,Z7054,Z2789,Z2789⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4080,(R Z7731 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨Z1368,(R Z5262 u79 79),Z1368,Z1368⟩,⟨Z2224,(R Z6452 u88 88),Z2224,Z2224⟩,⟨(R u60 Z3005 60),(R Z7240 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z575,(R Z4527 u106 106),(R Z7813 u104 104),Z575⟩,⟨(R u29 Z1501 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6684,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R Z7375 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7559,(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),(R Z4822 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,(R (R Z5809 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3830,(R Z7673 u88 88),(R u84 Z186 84)⟩,⟨Z1203,Z4990,Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z6200,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),(R Z7094 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z479,(R Z4206 u79 79),(R (R Z7747 u64 64) u104 104),Z479⟩,⟨Z1403,(R (R (R Z5308 u62 62) u79 79) u126 126),Z1403,Z1403⟩,⟨Z2246,Z6508,Z2246,Z2246⟩,⟨(R u60 Z3054 60),Z7278,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z600,Z4588,(R Z7842 u64 64),Z600⟩,⟨(R u29 Z1566 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2467,Z6757,Z2467,Z2467⟩,⟨Z3386,Z7492,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7590,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R Z4862 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z5968,Z1846,Z1846⟩,⟨(R u84 Z2664 84),Z6922,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3885,Z7691,(R (R Z271 u8 8) u14 14)⟩,⟨(R u93 Z1299 93),Z5017,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6275,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2864 u64 64),(R Z7145 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z519,Z4326,(R Z7770 u104 104),Z519⟩,⟨(R u60 Z1429 60),(R (R Z5462 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,(R Z6568 u64 64),Z2275,Z2275⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7324 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4671 u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1654 u88 88),Z5667,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2506 113),(R Z6798 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R Z7509 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7630,(R u1 Z104 1)⟩,⟨Z1139,(R Z4900 u8 8),Z1139,Z1139⟩,⟨(R u45 Z1879 45),(R Z6028 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2738,Z6987,Z2738,Z2738⟩⟩,⟨⟨Z300,(R Z4028 u8 8),(R (R Z7711 u64 64) u104 104),Z300⟩,⟨Z1341,(R Z5209 u79 79),Z1341,Z1341⟩,⟨Z2162,Z6388,Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z7204,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4414 u62 62) u126 126),(R Z7797 u104 104),(R Z559 u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6632,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,Z7351,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4740 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R (R Z5707 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,Z7525,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R Z7545 u64 64) u104 104),(R u65 Z21 65)⟩,⟨(R Z958 u20 20),(R Z4799 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1798 103),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2574,Z6851,Z2574,Z2574⟩⟩,⟨⟨Z172,Z3799,(R Z7655 u88 88),Z172⟩,⟨Z1186,Z4969,Z1186,Z1186⟩,⟨Z1967,Z6144,Z1967,Z1967⟩,⟨Z2809,Z7066,Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4100,Z7735,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1381,(R (R (R Z5275 u62 62) u79 79) u126 126),Z1381,Z1381⟩,⟨Z2232,(R Z6468 u88 88),Z2232,Z2232⟩,⟨Z3037,Z7248,Z3037,Z3037⟩⟩,⟨⟨Z579,(R (R Z4547 u62 62) u126 126),Z7820,Z579⟩,⟨(R u93 Z1528 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z6700 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3352,Z7386,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R Z7568 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z1029 84),(R Z4838 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1829,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R Z7678 u88 88),(R u1 Z195 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4997,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6223,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2840,Z7105,Z2840,Z2840⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4226 u79 79) u106 106),Z7751,(R Z484 u14 14)⟩,⟨Z1408,Z5427,Z1408,Z1408⟩,⟨(R u60 Z2250 60),Z6524,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),Z7307,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z607,Z4608,Z7846,Z607⟩,⟨(R u93 Z1580 93),Z5624,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2484 u80 80),(R Z6767 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3422,Z7497,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7598,(R u65 Z70 65)⟩,⟨Z1095,(R Z4867 u8 8),Z1095,Z1095⟩,⟨Z1853,(R Z5983 u88 88),Z1853,Z1853⟩,⟨(R u84 Z2673 84),Z6949,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z277,(R Z3976 u8 8),Z7695,Z277⟩,⟨Z1315,(R (R Z5027 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z6284,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,(R Z7149 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z531,Z4346,(R Z7774 u104 104),Z531⟩,⟨(R u84 Z1441 84),Z5467,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6584,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3211,(R Z7334 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z750,(R (R Z4714 u62 62) u126 126),Z750,Z750⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5678 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z6810 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7636 u88 88),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),(R Z4925 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z7004,Z2764,Z2764⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4036 u8 8),Z7715,(R (R Z324 u8 8) u39 39)⟩,⟨Z1349,(R (R (R Z5220 u62 62) u79 79) u126 126),Z1349,Z1349⟩,⟨Z2199,(R Z6404 u88 88),Z2199,Z2199⟩,⟨(R u60 Z2949 60),Z7208,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4462 u62 62) u126 126),(R Z7801 u104 104),(R Z563 u79 79)⟩,⟨(R u29 Z1483 29),Z5527,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z6648,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,Z7356,Z3310,Z3310⟩⟩,⟨⟨(R Z905 u20 20),(R Z4745 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1737,Z5716,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z6832,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,Z7529,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7534,(R u1 Z5 1)⟩,⟨(R u84 Z921 84),(R (R Z4770 u8 8) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1761,(R (R Z5741 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R Z6840 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3762,(R Z7643 u88 88),(R u65 Z129 65)⟩,⟨Z1152,(R Z4931 u79 79),Z1152,Z1152⟩,⟨Z1927,Z6088,Z1927,Z1927⟩,⟨(R Z2781 u126 126),(R Z7013 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4048 u8 8),Z7721,(R u103 Z333 103)⟩,⟨Z1355,(R Z5247 u79 79),Z1355,Z1355⟩,⟨Z2214,Z6424,Z2214,Z2214⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7228 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z568,Z4475,(R Z7806 u104 104),Z568⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6668,Z2329,Z2329⟩,⟨(R (R Z3316 u124 124) u126 126),Z7364,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,Z7550,(R u65 Z26 65)⟩,⟨(R u84 Z969 84),(R (R Z4806 u8 8) u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,(R (R Z5781 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z6856 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z3817,(R (R Z7663 u88 88) u104 104),Z178⟩,⟨Z1193,Z4980,Z1193,Z1193⟩,⟨(R Z1973 u104 104),Z6164,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2819 103),Z7086,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4115 u62 62) u126 126),(R Z7740 u64 64),(R u65 Z441 65)⟩,⟨Z1389,(R (R (R (R Z5296 u62 62) u79 79) u106 106) u126 126),Z1389,Z1389⟩,⟨Z2238,(R Z6483 u88 88),Z2238,Z2238⟩,⟨Z3044,(R Z7257 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z584 16),(R Z4564 u106 106),Z7830,(R u16 Z584 16)⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6740 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3370,Z7393,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7578,(R u1 Z43 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4848 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1834,(R (R Z5858 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6875,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R (R Z7684 u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1254,(R Z5005 u106 106),Z1254,Z1254⟩,⟨Z2041,(R Z6248 u88 88),Z2041,Z2041⟩,⟨Z2847,Z7126,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z497 78),(R (R (R Z4247 u62 62) u79 79) u126 126),Z7757,(R u78 Z497 78)⟩,⟨Z1413,Z5444,Z1413,Z1413⟩,⟨Z2257,Z6544,Z2257,Z2257⟩,⟨(R u60 Z3072 60),(R Z7312 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4620,(R Z7852 u64 64),(R Z616 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z6774,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3465,(R Z7502 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7607 u104 104),(R u1 Z91 1)⟩,⟨Z1109,(R (R (R (R Z4887 u8 8) u62 62) u106 106) u126 126),Z1109,Z1109⟩,⟨Z1864,(R Z6000 u104 104),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z6957,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4006 u8 8),Z7700,(R u78 Z287 78)⟩,⟨Z1327,Z5042,Z1327,Z1327⟩,⟨Z2151,Z6360,Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u104 104),Z7179,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z541,(R (R Z4364 u62 62) u126 126),(R Z7781 u64 64),Z541⟩,⟨(R u84 Z1450 84),Z5477,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2302 45),(R Z6604 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3242,(R Z7341 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R Z4731 u62 62) u126 126),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5694,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6820 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R Z7538 u64 64),(R u1 Z9 1)⟩,⟨(R u84 Z925 84),(R (R Z4775 u8 8) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1786 u39 39),(R (R Z5752 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),Z6844,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z150,Z3767,(R Z7647 u88 88),Z150⟩,⟨Z1158,Z4956,Z1158,Z1158⟩,⟨Z1943,Z6116,Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R Z7030 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z347 u79 79),Z4064,Z7725,(R Z347 u79 79)⟩,⟨Z1359,(R (R (R Z5256 u62 62) u79 79) u126 126),Z1359,Z1359⟩,⟨Z2220,Z6440,Z2220,Z2220⟩,⟨(R u60 Z3000 60),(R Z7232 u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4507 u62 62) u126 126),(R Z7810 u104 104),(R u16 Z572 16)⟩,⟨(R u93 Z1495 93),Z5546,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6680,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R Z7372 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7554,(R u65 Z30 65)⟩,⟨Z988,(R Z4814 u8 8),Z988,Z988⟩,⟨Z1822,(R (R Z5788 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z6860 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3825,(R Z7667 u88 88),(R u84 Z183 84)⟩,⟨(R Z1198 u88 88),Z4986,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2016 103),Z6184,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),Z7091,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z459,(R Z4198 u79 79),(R Z7744 u104 104),Z459⟩,⟨Z1396,(R Z5302 u79 79),Z1396,Z1396⟩,⟨Z2242,Z6496,Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R Z7268 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z594,(R (R Z4583 u62 62) u126 126),(R Z7836 u64 64),Z594⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2444 16),Z6754,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3382,(R Z7489 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z7586,(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z4855 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,(R (R Z5868 u62 62) u126 126),Z1838,Z1838⟩,⟨(R Z2651 u20 20),Z6887,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z247,Z3882,Z7688,Z247⟩,⟨(R u93 Z1287 93),(R Z5014 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u39 39),(R Z6264 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2856,Z7134,Z2856,Z2856⟩⟩,⟨⟨Z512,Z4314,(R Z7762 u64 64),Z512⟩,⟨(R u60 Z1420 60),(R Z5457 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2262 60),Z6559,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7318,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1639,(R (R Z5661 u62 62) u126 126),Z1639,Z1639⟩,⟨(R u49 Z2497 49),(R Z6794 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3472,(R Z7506 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z7616,(R u1 Z101 1)⟩,⟨Z1117,(R (R (R Z4892 u8 8) u62 62) u126 126),Z1117,Z1117⟩,⟨(R Z1869 u104 104),Z6016,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,(R (R Z6974 u88 88) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z291 78),(R Z4016 u8 8),(R Z7708 u104 104),(R u78 Z291 78)⟩,⟨Z1332,(R (R Z5052 u62 62) u126 126),Z1332,Z1332⟩,⟨Z2158,Z6376,Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z7186,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4382,Z7788,Z548⟩,⟨(R Z1462 u124 124),(R (R Z5497 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),(R Z6620 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3258,Z7346,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4737 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z6824 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,Z7522,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7542 u104 104),(R u1 Z18 1)⟩,⟨Z934,(R (R Z4780 u8 8) u79 79),Z934,Z934⟩,⟨(R Z1791 u39 39),Z5760,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),(R Z6848 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3793,(R (R Z7652 u88 88) u104 104),(R Z165 u20 20)⟩,⟨Z1169,Z4966,Z1169,Z1169⟩,⟨Z1949,Z6132,Z1949,Z1949⟩,⟨Z2792,Z7055,Z2792,Z2792⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4082,(R Z7732 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,(R (R (R Z5266 u62 62) u79 79) u126 126),Z1369,Z1369⟩,⟨Z2225,(R Z6456 u88 88),Z2225,Z2225⟩,⟨(R u60 Z3006 60),Z7241,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4534,(R (R Z7816 u64 64) u104 104),(R u16 Z576 16)⟩,⟨(R u29 Z1502 29),(R Z5568 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R Z6688 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3335,(R (R Z7376 u64 64) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7560 u64 64),Z35⟩,⟨(R u84 Z1023 84),(R (R (R Z4824 u8 8) u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1826,(R (R Z5812 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6864,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3831,(R Z7674 u88 88),(R u84 Z187 84)⟩,⟨Z1205,Z4991,Z1205,Z1205⟩,⟨(R u103 Z2022 103),Z6212,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),Z7096,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4210 u79 79),Z7748,(R Z480 u14 14)⟩,⟨Z1404,(R (R (R Z5312 u62 62) u79 79) u126 126),Z1404,Z1404⟩,⟨Z2247,Z6512,Z2247,Z2247⟩,⟨(R u60 Z3055 60),Z7284,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z601,(R Z4595 u106 106),Z7843,Z601⟩,⟨(R u29 Z1567 29),(R Z5618 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2473,Z6759,Z2473,Z2473⟩,⟨Z3390,(R Z7493 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,Z7592,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z4863 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5976,Z1847,Z1847⟩,⟨Z2666,Z6930,Z2666,Z2666⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3886,Z7692,(R (R Z273 u8 8) u14 14)⟩,⟨Z1304,(R (R Z5019 u62 62) u126 126),Z1304,Z1304⟩,⟨(R (R Z2055 u8 8) u39 39),Z6276,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2866 u64 64),(R Z7146 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z522,Z4330,(R Z7771 u104 104),Z522⟩,⟨(R u60 Z1432 60),Z5463,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2277,(R Z6572 u104 104),Z2277,Z2277⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7330,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4687 u62 62) u126 126),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1655 u80 80),Z5668,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6806 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R Z7510 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7631 u64 64),(R u65 Z115 65)⟩,⟨Z1140,(R (R (R Z4903 u8 8) u62 62) u126 126),Z1140,Z1140⟩,⟨(R u45 Z1880 45),Z6048,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2750,Z6994,Z2750,Z2750⟩⟩,⟨⟨Z314,(R Z4030 u8 8),Z7712,Z314⟩,⟨Z1344,(R Z5211 u79 79),Z1344,Z1344⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7205,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4418,(R Z7798 u104 104),(R Z560 u79 79)⟩,⟨(R u29 Z1475 29),Z5521,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6636,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3298,Z7353,Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4741 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5711,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6829,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3550,Z7526,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7546,(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R Z4801 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1799,(R Z5773 u106 106),Z1799,Z1799⟩,⟨Z2575,Z6852,Z2575,Z2575⟩⟩,⟨⟨(R u84 Z173 84),Z3800,(R Z7656 u88 88),(R u84 Z173 84)⟩,⟨Z1187,(R Z4972 u106 106),Z1187,Z1187⟩,⟨Z1968,Z6148,Z1968,Z1968⟩,⟨(R Z2810 u39 39),Z7082,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z406,Z4102,Z7736,Z406⟩,⟨Z1382,(R Z5279 u79 79),Z1382,Z1382⟩,⟨Z2233,(R Z6472 u88 88),Z2233,Z2233⟩,⟨Z3038,(R Z7249 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z580,(R (R Z4548 u62 62) u126 126),Z7821,Z580⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5582 u62 62) u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2398 45),Z6704,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R (R Z7570 u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z1030 84),(R Z4839 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1830,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6871,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R Z7679 u88 88),(R u1 Z206 1)⟩,⟨(R Z1223 u20 20),Z4998,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6224,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2841,(R (R Z7110 u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4227 u79 79) u106 106),Z7752,(R u78 Z486 78)⟩,⟨Z1409,Z5432,Z1409,Z1409⟩,⟨(R u60 Z2252 60),Z6528,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R Z7308 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z611,(R (R Z4614 u62 62) u126 126),(R Z7847 u64 64),Z611⟩,⟨(R u93 Z1581 93),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6769,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3427,Z7498,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7600,(R u65 Z71 65)⟩,⟨Z1096,(R Z4872 u8 8),Z1096,Z1096⟩,⟨Z1854,(R Z5984 u88 88),Z1854,Z1854⟩,⟨(R Z2675 u124 124),Z6950,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z3982 u8 8) u79 79),(R Z7696 u64 64),(R u78 Z281 78)⟩,⟨Z1318,(R Z5036 u106 106),Z1318,Z1318⟩,⟨(R u109 Z2122 109),Z6288,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z7150 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z533,Z4350,(R (R Z7775 u64 64) u104 104),Z533⟩,⟨Z1442,Z5468,Z1442,Z1442⟩,⟨(R (R Z2292 u106 106) u124 124),Z6588,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),(R (R Z7335 u88 88) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4715 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7514 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7638 u88 88),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),(R Z4926 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6068,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,(R Z7009 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R (R Z4042 u8 8) u62 62) u126 126),Z7716,(R (R Z325 u8 8) u39 39)⟩,⟨Z1350,(R Z5222 u79 79),Z1350,Z1350⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨(R u60 Z2962 60),Z7209,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4463 u62 62) u126 126),(R (R Z7802 u64 64) u104 104),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z5528,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z6652 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7357,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4746 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1750,(R (R Z5723 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6834,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3569,(R Z7530 u64 64),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z7535,(R u1 Z6 1)⟩,⟨(R u84 Z922 84),(R (R Z4772 u8 8) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1762 u106 106),Z5742,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2549 113),Z6841,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3763,(R (R Z7644 u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1154,(R Z4932 u79 79),Z1154,Z1154⟩,⟨Z1936,Z6092,Z1936,Z1936⟩,⟨(R Z2782 u126 126),(R (R Z7015 u64 64) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4054 u79 79),(R Z7722 u64 64),(R u103 Z336 103)⟩,⟨Z1356,(R Z5248 u79 79),Z1356,Z1356⟩,⟨Z2217,Z6428,Z2217,Z2217⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7229 u88 88),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z569,Z4476,(R (R Z7807 u64 64) u104 104),Z569⟩,⟨(R u93 Z1490 93),Z5537,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z6672 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7365,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7551 u64 64),(R u65 Z27 65)⟩,⟨(R u84 Z970 84),(R Z4809 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1819,Z5782,Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R Z6857 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3818,(R (R Z7664 u88 88) u104 104),(R u84 Z179 84)⟩,⟨(R Z1195 u88 88),Z4981,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6168 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R Z7087 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4116 u62 62) u126 126),(R Z7741 u104 104),(R u65 Z446 65)⟩,⟨Z1392,(R Z5298 u79 79),Z1392,Z1392⟩,⟨Z2239,(R Z6484 u88 88),Z2239,Z2239⟩,⟨(R Z3046 u124 124),Z7259,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z585,Z4568,(R Z7831 u64 64),Z585⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6743,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3372,Z7395,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7580 u104 104),(R u1 Z44 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4849 u8 8),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1835,Z5859,Z1835,Z1835⟩,⟨Z2628,Z6876,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7685 u88 88),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z5007,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z6252,Z2042,Z2042⟩,⟨Z2850,(R Z7129 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z499,(R (R (R Z4248 u62 62) u79 79) u126 126),(R Z7758 u64 64),Z499⟩,⟨Z1414,Z5445,Z1414,Z1414⟩,⟨(R u60 Z2258 60),Z6548,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7313,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4651 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z6775,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3469,(R Z7503 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7608 u104 104),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z4888 u8 8) u106 106),Z1111,Z1111⟩,⟨(R Z1865 u104 104),Z6004,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6971 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4008 u8 8),(R Z7705 u104 104),(R u78 Z288 78)⟩,⟨Z1329,Z5043,Z1329,Z1329⟩,⟨Z2152,Z6364,Z2152,Z2152⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7180 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z542,Z4374,Z7782,Z542⟩,⟨Z1451,(R (R Z5479 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R Z6608 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3244,(R (R Z7342 u64 64) u88 88),Z3244,Z3244⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z4732 u62 62) u126 126),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5696 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,Z7519,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R Z7539 u104 104),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z4777 u8 8) u79 79) u106 106),Z926,Z926⟩,⟨(R Z1787 u39 39),Z5756,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),Z6845,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3769,(R Z7648 u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨Z1160,Z4957,Z1160,Z1160⟩,⟨Z1945,Z6120,Z1945,Z1945⟩,⟨(R Z2786 u126 126),(R Z7035 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z380,Z4066,(R Z7726 u64 64),Z380⟩,⟨Z1360,(R Z5258 u79 79),Z1360,Z1360⟩,⟨Z2222,Z6444,Z2222,Z2222⟩,⟨(R u60 Z3003 60),(R Z7233 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z573,Z4512,(R (R Z7811 u64 64) u104 104),Z573⟩,⟨(R u93 Z1497 93),Z5547,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6681,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3321,(R Z7373 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7555,(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R Z4815 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1823,Z1823⟩,⟨(R u49 Z2590 49),(R Z6861 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3826,(R Z7670 u88 88),(R u84 Z184 84)⟩,⟨(R Z1199 u88 88),Z4987,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2019 103),Z6192,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),Z7092,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z469,(R Z4200 u79 79),(R Z7745 u104 104),Z469⟩,⟨Z1400,(R (R (R Z5305 u62 62) u79 79) u126 126),Z1400,Z1400⟩,⟨Z2243,Z6500,Z2243,Z2243⟩,⟨(R Z3050 u124 124),(R Z7269 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z595,Z4586,Z7840,Z595⟩,⟨(R u29 Z1564 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2453 16),Z6755,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3384,Z7490,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7588,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4857 u8 8) u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1839,(R (R Z5871 u62 62) u126 126),Z1839,Z1839⟩,⟨Z2660,Z6907,Z2660,Z2660⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3883,(R Z7689 u104 104),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1292 93),Z5015,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6268,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2859,(R Z7137 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z513,Z4318,(R Z7767 u64 64),Z513⟩,⟨(R u60 Z1423 60),Z5459,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2264,Z6560,Z2264,Z2264⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7320 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R (R Z4667 u62 62) u106 106) u126 126),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1645,Z5662,Z1645,Z1645⟩,⟨(R u49 Z2501 49),Z6796,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3488,(R Z7507 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,Z7625,(R u1 Z102 1)⟩,⟨Z1119,(R (R (R Z4896 u8 8) u62 62) u126 126),Z1119,Z1119⟩,⟨(R Z1870 u104 104),Z6020,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,Z6982,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4023 u8 8) u106 106),(R Z7709 u104 104),(R u78 Z293 78)⟩,⟨Z1335,Z5053,Z1335,Z1335⟩,⟨Z2159,Z6380,Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z7202,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,Z4402,Z7789,Z554⟩,⟨(R u29 Z1469 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R Z6624 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,Z7348,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4738 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5703 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R Z6825 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,(R Z7523 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R Z7543 u104 104),(R u65 Z19 65)⟩,⟨Z936,(R (R (R (R Z4782 u8 8) u62 62) u79 79) u126 126),Z936,Z936⟩,⟨(R u103 Z1796 103),(R Z5768 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),Z6849,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3794,(R Z7653 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1170,Z4967,Z1170,Z1170⟩,⟨Z1956,Z6136,Z1956,Z1956⟩,⟨Z2796,Z7057,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4084,(R Z7733 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R Z5271 u79 79),Z1370,Z1370⟩,⟨Z2229,(R Z6460 u88 88),Z2229,Z2229⟩,⟨(R u60 Z3009 60),Z7243,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4538,(R (R Z7817 u64 64) u104 104),(R u16 Z577 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6692,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,Z7381,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7565 u64 64),(R u1 Z36 1)⟩,⟨(R u84 Z1024 84),(R Z4828 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,(R (R Z5816 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6867,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z3854,(R Z7675 u88 88),Z189⟩,⟨Z1210,Z4992,Z1210,Z1210⟩,⟨(R u103 Z2023 103),Z6216,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),Z7097,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4212 u79 79),Z7749,(R Z481 u14 14)⟩,⟨Z1406,Z5421,Z1406,Z1406⟩,⟨(R u60 Z2248 60),Z6516,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3056 60),Z7285,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z605,(R Z4596 u106 106),Z7844,Z605⟩,⟨(R u29 Z1568 29),Z5619,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u104 104),Z6761,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3413,Z7494,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,Z7594,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R Z4864 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5980,Z1848,Z1848⟩,⟨(R u84 Z2667 84),(R Z6947 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u78 Z275 78),(R Z3973 u8 8),Z7693,(R u78 Z275 78)⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨(R Z2056 u8 8),Z6280,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2867,(R Z7147 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z528,Z4334,(R Z7772 u104 104),Z528⟩,⟨(R Z1434 u20 20),Z5464,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2286,Z6576,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7332 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4703 u62 62) u126 126),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5670 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6808,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R (R Z7511 u64 64) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R Z7633 u88 88),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),(R Z4922 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6056 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2757,Z6996,Z2757,Z2757⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4032 u8 8),Z7713,(R (R Z322 u8 8) u39 39)⟩,⟨Z1347,(R Z5213 u79 79),Z1347,Z1347⟩,⟨Z2197,Z6396,Z2197,Z2197⟩,⟨Z2942,Z7206,Z2942,Z2942⟩⟩,⟨⟨(R Z561 u79 79),Z4422,(R Z7799 u104 104),(R Z561 u79 79)⟩,⟨(R u29 Z1477 29),Z5522,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6640,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3299,(R Z7354 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4742 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6830,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,Z7527,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7547,(R u65 Z23 65)⟩,⟨(R Z960 u20 20),(R Z4802 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1808 103),Z5774,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),Z6853,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,Z3803,(R (R Z7660 u88 88) u104 104),Z174⟩,⟨Z1190,Z4974,Z1190,Z1190⟩,⟨Z1969,Z6152,Z1969,Z1969⟩,⟨(R Z2811 u39 39),(R Z7083 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z4104,Z7737,(R u1 Z408 1)⟩,⟨Z1383,(R (R (R Z5283 u62 62) u79 79) u126 126),Z1383,Z1383⟩,⟨Z2235,(R Z6475 u88 88),Z2235,Z2235⟩,⟨Z3041,Z7251,Z3041,Z3041⟩⟩,⟨⟨Z581,Z4554,Z7824,Z581⟩,⟨(R u93 Z1531 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6707 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3355,Z7388,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R Z7573 u88 88),(R u1 Z40 1)⟩,⟨(R u84 Z1031 84),(R (R Z4842 u8 8) u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6872,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z218,Z3861,(R Z7680 u88 88),Z218⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5000 u62 62) u126 126),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6228,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2843,Z7118,Z2843,Z2843⟩⟩,⟨⟨Z488,(R Z4231 u79 79),(R Z7753 u64 64),Z488⟩,⟨Z1410,Z5433,Z1410,Z1410⟩,⟨Z2253,(R Z6532 u64 64),Z2253,Z2253⟩,⟨(R u60 Z3066 60),Z7309,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4615 u62 62) u126 126),(R Z7848 u64 64),(R Z612 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6770,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3434,Z7499,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7603,Z88⟩,⟨Z1098,(R (R (R Z4874 u8 8) u62 62) u126 126),Z1098,Z1098⟩,⟨Z1858,Z5988,Z1858,Z1858⟩,⟨Z2681,(R Z6951 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z3984 u8 8) u79 79),(R Z7697 u104 104),(R u78 Z282 78)⟩,⟨Z1321,(R Z5037 u106 106),Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z6292 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2887 u104 104),Z7158,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z534,Z4354,Z7776,Z534⟩,⟨(R u84 Z1444 84),Z5469,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2293 u124 124),Z6592,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3234 u64 64),(R Z7336 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4716 u62 62) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5689 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6815,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,Z7515,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7640 u88 88),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R Z4927 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6072 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,(R Z7010 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z329,(R (R (R Z4043 u8 8) u62 62) u126 126),Z7718,Z329⟩,⟨Z1351,(R (R (R Z5233 u62 62) u79 79) u126 126),Z1351,Z1351⟩,⟨Z2210,Z6412,Z2210,Z2210⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7212,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z565,(R (R Z4464 u62 62) u126 126),(R Z7803 u104 104),Z565⟩,⟨(R u93 Z1485 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6656,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7359,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4747 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1751,(R Z5734 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6835,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R Z7531 u104 104),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39372 ok39372)
