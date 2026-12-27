import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 7674593222366639472676) (lf 57349)) (node (lf 1302559) (lf 783718704608559132) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 112163071557696) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 675614714117668872) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520455) (lf 963859940656201752) (lf 8781713129760258621496) (lf 11342520455)) (node (lf 101716168335497) (lf 7527055295275178770462) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989769868) (lf 129752774959212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040902830) (lf 8707529812508821061644) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660497452) (lf 105564391473216) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441748119) (lf 85222083657748) (lf 119311441748119) (lf 119311441748119)) (node (lf 860249) (lf 9002686729286012026900) (lf 860249) (lf 860249))) (node (node (lf 7896026205551422750854) (lf 711652308840333336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 11677532206) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 138001057775664) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 8560117995003019984918) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3277145) (lf 8707800041680603316260) (lf 1597579)) (node (lf 35736342749209) (lf 7896017197248293535772) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953567420) (lf 1135019264605519944) (lf 12953567420) (lf 12953567420)) (node (lf 1108016365787996326) (lf 1062924286098145288) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 8781713156148537688168) (lf 42334217805837)) (node (lf 11745468587) (lf 7896071241543333707806) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 936833943771676680) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 8707691942095406694412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 963869287243235380) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 1376368) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 1130504671606538262) (lf 5973385241) (lf 5973385241)) (node (lf 1139548160517701820) (lf 7969732111551181389844) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 48929945329673) (lf 6715398552731947221016) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716973658265) (lf 918833285130944564) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 9076897045045469675542) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 8781623047872106397734) (lf 10000343173)) (node (lf 1351717) (lf 85769423749148) (lf 1351717) (lf 1351717)) (node (lf 1468229559387750406) (lf 112157702864972) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 15906726059) (lf 972852292208689160) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 8265105202209998159902) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 747682759690207244) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 972855590743441422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230218758660702340) (lf 10939383880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 819749697698054188) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007699) (lf 127553751547936) (lf 1007699) (lf 1007699)) (node (lf 3350935) (lf 9002947938064399990804) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 7822284261949826400280) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 123157382692916) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 1108013062084804712) (lf 876645) (lf 876645)) (node (lf 3309875) (lf 114354578391072) (lf 3309875) (lf 3309875)))) (node (node (node (lf 319495) (lf 3539325) (lf 1062977062656868400) (lf 319495)) (node (lf 10847144907794593103878) (lf 10469900316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 16912449614) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 9076734907762302648328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722761) (lf 138549740724348) (lf 9597722761) (lf 9597722761)) (node (lf 25841409253391) (lf 963865989043896366) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007239381) (lf 738675560569667598) (lf 134705007239381) (lf 134705007239381)) (node (lf 974965) (lf 1062927584633159694) (lf 974965) (lf 974965))) (node (node (lf 100615582834835) (lf 15033720928) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 123156845821996) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 1071939182068498454) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 123155503644696) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 12214452278) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 8707493781512778776584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 1098992666072973344) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 9518673074317735018500) (lf 3457359) (lf 828752495148138532) (lf 9518673074317735018500)) (node (lf 86441664369572614550798358) (lf 92369446305820) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 12885540928) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 8559964864919107715080) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 107212585173016) (lf 8781695128555888640080) (lf 92919001325701)) (node (lf 128105521160357) (lf 7822230222052832739358) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465227) (lf 698136016694919176) (lf 5436465227) (lf 5436465227)) (node (lf 7584211049) (lf 1044912086343483404) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 918841538044854318) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 116559507521608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917878962176150) (lf 1044920335634071572) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1024123) (lf 828743699054985236) (lf 1024123) (lf 1024123))) (node (node (lf 31337759301653) (lf 86871619387416) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 9298113871936450363438) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 138004279394352) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 7969930271034297679894) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3490139) (lf 8560262117887677497380) (lf 1089541)) (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728707) (lf 7516831816) (lf 1728707) (lf 1728707)) (node (lf 15638249700) (lf 6125057697579801018376) (lf 15638249700) (lf 15638249700))) (node (node (lf 10537246859) (lf 107212853608476) (lf 9076870068527682142312) (lf 10537246859)) (node (lf 15772016811) (lf 963857187447832606) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 1062934733338279944) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 8707908114877520871436) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 12080930868) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 7527055302971760164908) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 1062934734277804054) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024065) (lf 9002758786880050085908) (lf 1024065) (lf 1024065))) (node (node (lf 48932092911641) (lf 6715425574329711493144) (lf 48932092911641) (lf 48932092911641)) (node (lf 833265998702641304) (lf 12080185396) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287299617) (lf 1130531063778312272) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 936838887815544864) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 936849882931986480) (lf 11074183301)) (node (lf 99517413531813) (lf 9298077833243826683932) (lf 99517413531813) (lf 99517413531813)) (node (lf 860233) (lf 116561923440716) (lf 860233) (lf 860233)) (node (lf 68727060930637) (lf 1098953083654111240) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603750407) (lf 107214062026798) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877763674276) (lf 10604118046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 972862741059141644) (lf 16309182611) (lf 16309182611)) (node (lf 1103514964915290292) (lf 6125057700878335901710) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 17044108140563) (lf 112163273179212) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633258023) (lf 864785693971841068) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 138004682096672) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 9003056024455457079316) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 83568118792216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 864791188845625398) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1099008061853302892) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 134148203610144) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 734173610880778264) (lf 1071986461069115440) (lf 10134610055)) (node (lf 96218610196615) (lf 819747501761806366) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053954476615417994) (lf 1135023662652325972) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 8707908112678497615880) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9530605704) (lf 810742501865848876) (lf 9530605704) (lf 9530605704)) (node (lf 105015105872015) (lf 98967321378868) (lf 105015105872015) (lf 105015105872015)) (node (lf 990910679573217428) (lf 137998239137806) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974953) (lf 8560262105793049591822) (lf 974953) (lf 974953))) (node (node (lf 100615582834823) (lf 1335408) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322647) (lf 8264952088618760306734) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321741) (lf 137999849750566) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 6789140491931134230550) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521685) (lf 6346391615862070296604) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980123837) (lf 123157516910646) (lf 16980123837) (lf 16980123837)) (node (lf 860261) (lf 666607513789169672) (lf 860261) (lf 860261)) (node (lf 3350935) (lf 1098997064119549984) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1098968476816900132) (lf 1335429)) (node (lf 855771350710796430) (lf 7527046286976412385308) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221944865) (lf 116561118134336) (lf 35738221944865) (lf 35738221944865)) (node (lf 7986798631) (lf 9076473698983914684424) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 92369916755996) (lf 8707908156658962727000) (lf 1006739467)) (node (lf 1044936279962468516) (lf 819741998432305182) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449731147) (lf 738675560167014408) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 7674584201973245181964) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190542357) (lf 1135014320159031342) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 138549740404808) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1130538756333289492) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1062930883167911956) (lf 2056435) (lf 2056435))) (node (node (lf 48930482233367) (lf 864783497632940056) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719541) (lf 138550143057966) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 138004682096688) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 8560262110191096102934) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73733) (lf 3408225) (lf 8781713118765142343716) (lf 73733)) (node (lf 10625756967207516209176) (lf 7822284264148849655836) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 6778691661) (lf 14227767368) (lf 6778691661) (lf 6778691661)) (node (lf 15638249640) (lf 8781388844198808289288) (lf 15638249640) (lf 15638249640))) (node (node (lf 10537246853) (lf 107213659291678) (lf 10537246853) (lf 10537246853)) (node (lf 33538393350181) (lf 918821192918990878) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226540220488) (lf 1130537656016338952) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8389566549) (lf 666610812324053006) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136316053) (lf 107215269199936) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 810742495758942252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905638552) (lf 1130538756467507222) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 925761) (lf 1062930883168043028) (lf 925761) (lf 925761))) (node (node (lf 84628054252200188107210760) (lf 7822230218754297856024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558540946620442) (lf 1008905279020580916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123710025179345) (lf 1044953871208480856) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 1098968476816801824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1107986671322202160) (lf 1543577607)) (node (lf 99517413499013) (lf 7896161312436369653788) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416009) (lf 138552156323916) (lf 5436416009) (lf 5436416009)) (node (lf 110016824881924623630630988) (lf 8560117987306438590472) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961593105863866925062) (lf 107215269986368) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 94569274867756) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 1062934733606715404) (lf 5704933397) (lf 5704933397)) (node (lf 65428660084791) (lf 7969732108252646506510) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47830836371475) (lf 7516831779) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 7822338316140471222316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 9076897043945958047764) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850651272) (lf 83570400493592) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 7896071254737473241142) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1108015258960576620) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 1044936275599491104) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 878296495538143256) (lf 7969930289725995352120) (lf 1122313)) (node (lf 100617059360903) (lf 11275583518) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436448781) (lf 138552827412566) (lf 5436448781) (lf 5436448781)) (node (lf 1957999) (lf 9003074032256896827400) (lf 1957999) (lf 1957999))) (node (node (lf 13959790728) (lf 107213927022636) (lf 13959790728) (lf 13959790728)) (node (lf 1071952929991475342) (lf 864791195288076342) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854716052) (lf 1130531059349127182) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7986815033) (lf 8781713106670514438158) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488007) (lf 756690509505986584) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1130522264866586662) (lf 8389369941) (lf 8389369941)) (node (lf 3195157) (lf 9076536757075279380502) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280076) (lf 7526983236581629083676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 105558351347776) (lf 12684992669) (lf 12684992669)) (node (lf 958565) (lf 7674512142180183867400) (lf 958565) (lf 958565)) (node (lf 3227973) (lf 1099005860212703264) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 8560118002699601379364) (lf 1335431)) (node (lf 8191210140077751713934) (lf 7084333436405832597532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362477601) (lf 1135012667536048192) (lf 4362477601) (lf 4362477601)) (node (lf 15638257831) (lf 828737101985218568) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 8781713147352444665944) (lf 13624254603)) (node (lf 1044936279962452104) (lf 864777994706092062) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449731087) (lf 85221278351368) (lf 7449731087) (lf 7449731087)) (node (lf 7584194641) (lf 936825693676109836) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980840614172431630340) (lf 107214463893556) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 14228455508) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 85222217875478) (lf 5973401673) (lf 5973401673)) (node (lf 114852565098911132447113276) (lf 6125057704176870785044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143619751945) (lf 774702703623634968) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 100067638165556) (lf 106115288719513) (lf 106115288719513)) (node (lf 6375989279) (lf 1130522266074546232) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 8781695096670051434518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 972868784883105830) (lf 2483200005)) (node (lf 1351843) (lf 85767142047772) (lf 1351843) (lf 1351843)) (node (lf 1459221260487196676) (lf 1135030259721961544) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7315742795) (lf 8707610875103090622472) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758603405) (lf 810737553727979550) (lf 13758603405) (lf 13758603405)) (node (lf 59926403915789) (lf 86868935426078) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034097868) (lf 698139315498287116) (lf 15034097868) (lf 15034097868)) (node (lf 139104664576213) (lf 6051207674188580175886) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 1135012670153392192) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 9297969755648862617644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 10402267168) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 8560117993903508357140) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 8264961083723387158552) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 9298113875234985246772) (lf 1548443) (lf 1548443)) (node (lf 123709958095056) (lf 1130533264412213352) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178801) (lf 1071947978161569824) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1107999865461932080) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 963856089681149980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 14362001486) (lf 5973352521) (lf 5973352521)) (node (lf 110016824881924623227781164) (lf 8560226073697495678984) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10671480967) (lf 112163273637964) (lf 10671480967) (lf 10671480967)) (node (lf 26941189316623) (lf 1008900885806055468) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433429) (lf 1130537656284774412) (lf 7852433429) (lf 7852433429)) (node (lf 135805928128694) (lf 7969741115451901263886) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84023517438318590189256710) (lf 14228414548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 94565516820524) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728715) (lf 936838892849070116) (lf 1728715) (lf 1728715)) (node (lf 3391755) (lf 936831191234117654) (lf 3391755) (lf 3391755))) (node (node (lf 221203) (lf 10201186328) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 963870381587365942) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 1130538762373087342) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 1107986671322202144) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205143286557491204) (lf 819744752580083736) (lf 8781623057767711047736) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 8264916051025648255006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 16912449648) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935654) (lf 7969633027961332547596) (lf 16040935654) (lf 16040935654))) (node (node (lf 5570224147) (lf 94568939651116) (lf 5570224147) (lf 5570224147)) (node (lf 62125695688749) (lf 105564391145536) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151127) (lf 1130538755930636302) (lf 5839151127) (lf 5839151127)) (node (lf 958521) (lf 6789077440436839301140) (lf 958521) (lf 958521))) (node (node (lf 7895918115861830975622) (lf 85772107743256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 864786793483468846) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 1071947981182058534) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 1044917583901753366) (lf 3408153) (lf 3408153))) (node (node (lf 990878240020267148) (lf 711654510547943452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 12885491776) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 9002677715489687502856) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 1108016358136594464) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 7969741127546529169444) (lf 90117)) (node (lf 18144022421519) (lf 810740302372831260) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 954868679756595264) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 6789077433839769534472) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325703) (lf 963877532842246168) (lf 9076861034940148318264) (lf 92919001325703)) (node (lf 128105521160359) (lf 783713201815928862) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062963875027697804) (lf 130852286586990) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407344877742) (lf 6051207673089068548108) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 1369155863667154990) (lf 12886278208) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 122610110881943) (lf 137998641790996) (lf 122610110881943) (lf 122610110881943)) (node (lf 860217) (lf 738671705165398036) (lf 860217) (lf 860217))) (node (node (lf 1253401) (lf 711652309242986520) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 112161863598126) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 114359611818032) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 8707691947592964833302) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3391835) (lf 8781587017975575740452) (lf 1335443)) (node (lf 53328528793625) (lf 9297969746852769595420) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953567416) (lf 13690830920) (lf 12953567416) (lf 12953567416)) (node (lf 1908841) (lf 1071931485487104008) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997285959254020) (lf 963859940924637212) (lf 9003074085033454960744) (lf 9887652997285959254020)) (node (lf 11611234443) (lf 864777997390446622) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 1130522262853320712) (lf 62127843434573) (lf 62127843434573)) (node (lf 7583965233) (lf 8707800028486463782924) (lf 7583965233) (lf 7583965233))) (node (node (lf 117108525670547) (lf 1008905283517022260) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 16912810108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288969) (lf 936833944711200790) (lf 6510288969) (lf 6510288969)) (node (lf 9335178535360133824700) (lf 8707601874500905631764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48932092846101) (lf 783709902878392344) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288604825) (lf 954862082686779444) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332690018337) (lf 1130538758749208632) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 747687700647411744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 8707908129171172032550) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 10469572636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229559387799558) (lf 13690847308) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16040943819) (lf 1044909887320358920) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739125901) (lf 117658348077086) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 85221546786828) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 1044913185855111182) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957683957892) (lf 13086867528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 7527136367765052981292) (lf 65424767508519) (lf 65424767508519)) (node (lf 679963) (lf 138004279394336) (lf 679963) (lf 679963)) (node (lf 3449251) (lf 8560262109091584475156) (lf 3449251) (lf 3449251))) (node (node (lf 119307280490633) (lf 864774698855563288) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056383) (lf 1135006070466281524) (lf 2056383) (lf 2056383)) (node (lf 13060808272824844976162) (lf 1130538761970434152) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326259) (lf 127550328537120) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 1071984262045827120) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 138548935098396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 963886876006727764) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 8560262102494514708488) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026924173) (lf 1376419) (lf 14026924173) (lf 14026924173)) (node (lf 61026049777679) (lf 11678318638) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237781) (lf 747682759824424974) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913385) (lf 1071934784022118414) (lf 7986913385) (lf 7986913385))) (node (node (lf 87421443301511) (lf 15033983072) (lf 87421443301511) (lf 87421443301511)) (node (lf 100617327796375) (lf 1135001672419770412) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 1071946881670430756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 1107967979624333334) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 10201464856) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 9298113876334496874550) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 7969633025762309292040) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 1107999865461932064) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 936838887815643172) (lf 1106053)) (node (lf 86441664369572614550798350) (lf 954855490448949276) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 7896161332227578953792) (lf 12819226783) (lf 12819226783)) (node (lf 909415) (lf 8707538817509052563464) (lf 909415) (lf 909415))) (node (node (lf 11342651529) (lf 1134996726496591896) (lf 9076843033735778336848) (lf 11342651529)) (node (lf 128104447385737) (lf 8264952079822667284510) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 698139315229851656) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 1062926485121400844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29138736029715) (lf 95668451000366) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 117659019165768) (lf 12282405043) (lf 12282405043)) (node (lf 1108004270019068054) (lf 1130531059751780372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007731) (lf 936830091722489876) (lf 1007731) (lf 1007731))) (node (node (lf 48929945346069) (lf 774711505085366296) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 117659421818926) (lf 3825639449) (lf 3825639449)) (node (lf 14832738461) (lf 129752774836272) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 8560226081394077073430) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3539291) (lf 8707836070477622345764) (lf 872488965)) (node (lf 53330676293657) (lf 864776895194464284) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704884297) (lf 639048) (lf 5704884297) (lf 5704884297)) (node (lf 128108541542568) (lf 738665108900970504) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11610988683) (lf 1134996726765027356) (lf 9076897090125446414440) (lf 11610988683)) (node (lf 8633859947400709554314) (lf 10603790366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 1130533257969762312) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 8781713105571002810380) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 1008906383028650038) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 783720898397323308) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509781) (lf 1071941933532561430) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389533761) (lf 828743699055116308) (lf 8389533761) (lf 8389533761))) (node (node (lf 48932092846089) (lf 7084360455804573614104) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495894168) (lf 918833287546896436) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288929) (lf 1062963871671484496) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 972867685371379744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 738671712145571973) (lf 3285391) (lf 1044936275599491120) (lf 738671712145571973)) (node (lf 95119098552453) (lf 112160655638556) (lf 95119098552453) (lf 95119098552453)) (node (lf 598025) (lf 117661435084876) (lf 598025) (lf 598025)) (node (lf 68727060930605) (lf 1107960283043069960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 98967321215011) (lf 43433863667727) (lf 43433863667727)) (node (lf 1062944631225090188) (lf 138549069316126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929188018558074372242) (lf 1130522263121756172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041811574325428) (lf 738668407435853838) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 30238650343447) (lf 1135019269370642508) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 918828887084433452) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810635) (lf 135247849324571) (lf 1810635) (lf 1810635)) (node (lf 3383707) (lf 9076843000750429503508) (lf 3383707) (lf 3383707))) (node (node (lf 972861642219094152) (lf 954846689523990552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 7527136373262611120182) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1130537662727225452) (lf 1876163) (lf 1876163)) (node (lf 3473717) (lf 135247849455648) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208351879) (lf 92369916723224) (lf 1099008059235991600) (lf 11208351879)) (node (lf 127005338443943) (lf 864783498035593246) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 14227996756) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 8781695088973470040072) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114358739894408) (lf 819749701120606252) (lf 114358739894408) (lf 114358739894408)) (node (lf 131403384938639) (lf 954862088324022324) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 936833944174329870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974937) (lf 8781623034677966864398) (lf 974937) (lf 974937))) (node (node (lf 118209782161559) (lf 1597552) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 819750794927980590) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1130504672680280102) (lf 8389402717) (lf 8389402717)) (node (lf 3211535) (lf 7674584207470803320854) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477261) (lf 6420178592157042720796) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685058221) (lf 1135007169977909302) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 6051198663690790535176) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1108004263508508704) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1107975676205858852) (lf 1597573)) (node (lf 999886538786652302) (lf 8264916049926136627228) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953509409) (lf 963875880890449984) (lf 35737953509409) (lf 35737953509409)) (node (lf 843815) (lf 738665108095631368) (lf 843815) (lf 843815))) (node (node (lf 80396297311661228071944203) (lf 107213659275292) (lf 8781695132953935151192) (lf 80396297311661228071944203)) (node (lf 1044928033423917192) (lf 8264961087021922041886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214671) (lf 1130493675550572552) (lf 5302214671) (lf 5302214671)) (node (lf 62129856716849) (lf 8707601870102859120652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 11678277678) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 1376328) (lf 16308953267) (lf 16308953267)) (node (lf 5973401685) (lf 82471626735638) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 1071938082556870676) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 92369177870360) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974313) (lf 7084369478396991160372) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 138005084799024) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 8781623039076013375510) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 9003074047650059616292) (lf 1409392645)) (node (lf 303139) (lf 7896071240443822080028) (lf 303139) (lf 303139)) (node (lf 1459212463857270788) (lf 1008923970718318664) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 15638233256) (lf 9002749773083725561864) (lf 15638233256) (lf 15638233256))) (node (node (lf 11610988677) (lf 774708756708950046) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 9298077834343338311710) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771784) (lf 1107970729612066824) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566517) (lf 6051198666989325418510) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626117) (lf 107215269249088) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374647448) (lf 90170355646496) (lf 119311374647448) (lf 119311374647448)) (node (lf 794689) (lf 1071938082557001748) (lf 794689) (lf 794689))) (node (node (lf 84628054252200188107194376) (lf 98966247473176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 12080234548) (lf 1564861) (lf 1564861)) (node (lf 123709890961617) (lf 1130531064315183192) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457327) (lf 1107975676205760544) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 972891874627551280) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 954848890426392604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 116555749425230) (lf 7047159881) (lf 7047159881)) (node (lf 110016382146554406048989228) (lf 8707691939896383438856) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961593105864873598982) (lf 11275624520) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 26941189349415) (lf 918828893258481708) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852466261) (lf 1071941932861472780) (lf 7852466261) (lf 7852466261)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832446984211) (lf 13087146062) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957927) (lf 918828889500385324) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 90170355744804) (lf 1827019) (lf 1827019)) (node (lf 3260681) (lf 738672804677025814) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1134990677303164952) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 9298023804341949300790) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1130538762238869612) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 1062950674377408544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496369373188) (lf 783709901133471768) (lf 8560226100085774745656) (lf 1188963496369373188)) (node (lf 6715398561535624495238) (lf 6641602572536254922782) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241755149) (lf 1135030259722092640) (lf 6241755149) (lf 6241755149)) (node (lf 62129856700463) (lf 9076861008551869251592) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 918828892922937388) (lf 1204243) (lf 1204243)) (node (lf 1071961176664260750) (lf 100066833006646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1062934733740933134) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 9076861011850404134926) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171532423) (lf 6346382606463792283672) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 864786790799114286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 747680004737122326) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663780156267462668) (lf 711654508266242076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 1008911876090298432) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 7969660047360073564168) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 1108013059601661984) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 8707691955289546227748) (lf 1597575)) (node (lf 18144022470681) (lf 783712104586002460) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624304824) (lf 12885819456) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 936823494652723208) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 9076861052532334362712) (lf 13624270987)) (node (lf 1400875) (lf 7527136360068471586846) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 137997836484616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194609) (lf 1044912086343614476) (lf 7584194609) (lf 7584194609))) (node (node (lf 86321931657363) (lf 918833290969448500) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 117659019378774) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 82471626866710) (lf 48934106505241) (lf 48934106505241)) (node (lf 1139548161054703836) (lf 738671705970737172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31338296188949) (lf 7527046284777389129752) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107875993) (lf 7822284277342989189172) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101321431) (lf 1130531062167699512) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 9076843001849941131286) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3211625) (lf 1107976775717486630) (lf 172037)) (node (lf 1368227) (lf 954848888547246108) (lf 1368227) (lf 1368227)) (node (lf 5839118409) (lf 15033172040) (lf 5839118409) (lf 5839118409)) (node (lf 7315742763) (lf 9002758780282980319240) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758734477) (lf 107212987547678) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 10603839518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 698140415009931276) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 738668406630514702) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 7084369473998944649260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 101165472088096) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 8707691946493453205524) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 100065759117336) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 116560312827956) (lf 2056381) (lf 2056381)) (node (lf 123709958062288) (lf 1071984265065775208) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211569) (lf 1098969576328445984) (lf 3211569) (lf 3211569)))) (node (node (node (lf 122887) (lf 3441021) (lf 1044953867785797680) (lf 122887)) (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 15033172046) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639757) (lf 8707800026287440527368) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222791) (lf 116559508168788) (lf 11745222791) (lf 11745222791)) (node (lf 61026184060967) (lf 864786797241565230) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 1107970729880502284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1112522164304265398) (lf 828740400520232974) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546404981246148614) (lf 14362632278) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 954857686519414828) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056403) (lf 936838890701586468) (lf 2056403) (lf 2056403)) (node (lf 3457291) (lf 972859988789952534) (lf 3457291) (lf 3457291))) (node (node (lf 1286299) (lf 116558433779736) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 12214403126) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 1130538762775740532) (lf 1925283) (lf 1925283)) (node (lf 3309881) (lf 1044949469739221024) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1188989885655097350) (lf 107212584845336) (lf 9076770962947600744504) (lf 1188989885655097350)) (node (lf 101716168335525) (lf 774706004842872862) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 85221547401228) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 8559928838321111941132) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 82814444134824463330082835) (lf 107213927350316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 918839888374759488) (lf 62126769446959) (lf 62126769446959)) (node (lf 7986667543) (lf 1130485979774369812) (lf 7986667543) (lf 7986667543)) (node (lf 7852597337) (lf 7969669061156398088212) (lf 7852597337) (lf 7852597337))) (node (node (lf 7896026205551489900690) (lf 756691609017630744) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 105564793733166) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 1071939182068629526) (lf 3424537) (lf 3424537))) (node (node (lf 990895282651873428) (lf 9297870667660967264284) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 918839882334961728) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 675614713043927048) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 1108019656671526944) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 8560036937906308562980) (lf 90119)) (node (lf 86440483642843358226989070) (lf 819747501627588636) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953575583) (lf 1008911876090347584) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 7674521149379438624776) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778629) (lf 1008895936929988632) (lf 8560262142076933308496) (lf 10268778629)) (node (lf 128104447402121) (lf 95668115193886) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097464460) (lf 135250333098102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211053) (lf 738667307118886924) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 1369155863667154988) (lf 112161460944968) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 135804250415255) (lf 936833944576983060) (lf 135804250415255) (lf 135804250415255)) (node (lf 729145) (lf 747678904554356756) (lf 729145) (lf 729145))) (node (node (lf 18143619768341) (lf 8264852997332330070040) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825655833) (lf 963865983540903982) (lf 3825655833) (lf 3825655833)) (node (lf 16980353237) (lf 138003205521456) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 8781478923887937257494) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3440987) (lf 9002947946860493013028) (lf 1597587)) (node (lf 53330676293663) (lf 98966515908636) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953551032) (lf 117653516173384) (lf 12953551032) (lf 12953551032)) (node (lf 7584161865) (lf 1098953083653980168) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797112474035109892) (lf 1008895937198424092) (lf 9076861061328427384936) (lf 9887797112474035109892)) (node (lf 15772000427) (lf 105563719991326) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 1044920334828765192) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 8781587004781436207116) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 98966986162228) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025331) (lf 6715398563727063498796) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288921) (lf 1044920335768289302) (lf 6510288921) (lf 6510288921)) (node (lf 1024113) (lf 9002749779680795328532) (lf 1024113) (lf 1024113))) (node (node (lf 31338296188937) (lf 783709903281045528) (lf 31338296188937) (lf 31338296188937)) (node (lf 7084382990303170461848) (lf 1008905279020531764) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510321753) (lf 1130522267685158992) (lf 6510321753) (lf 6510321753)) (node (lf 3211559) (lf 90163174998048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 8781713119864653971494) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 918820091125661724) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 663625) (lf 954875278705459276) (lf 663625) (lf 663625)) (node (lf 9224444023324234301610) (lf 1062924286098276360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794827) (lf 94569275613228) (lf 43432789794827) (lf 43432789794827)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 828747552983023628) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 1071934784021987342) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957885309060) (lf 1335368) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 864785691690139692) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 129752774836256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3482023) (lf 8707908119275567382548) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 9298023787849274884120) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466539) (lf 12080513076) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1071986464089030764) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 129749620228128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 1099005860212703280) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 783718704742776862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214667) (lf 9298167936022699835476) (lf 5302214667) (lf 5302214667)) (node (lf 1135037413930598604) (lf 8707836055084459556872) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14026924169) (lf 783720904101576748) (lf 14026924169) (lf 14026924169)) (node (lf 91277957943850287122169870) (lf 819754099502661684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771093) (lf 1130494775464869902) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913369) (lf 1107963581577953294) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615985504407) (lf 138549404860528) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418983) (lf 11543642156) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1098968479434702884) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 6125057705276382412822) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 138548666662936) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 8265105215404137693238) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 8559928836122088685576) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 1044953867785797664) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 972867685371478052) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 11275567132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864796144030826654) (lf 954868681635692608) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927719) (lf 8781325793804024987656) (lf 7449927719) (lf 7449927719))) (node (node (lf 756688309476966532) (lf 10939990040) (lf 9076861048134287851600) (lf 756688309476966532)) (node (lf 128105521160329) (lf 9297969747952281223198) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 698140414741495816) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 1107962482066194444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190509587) (lf 107214061289518) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 123156577386568) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101206) (lf 1062934734143586324) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1007723) (lf 972858889278324756) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768329) (lf 810740302104395800) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543129) (lf 123156980039726) (lf 4362543129) (lf 4362543129)) (node (lf 16980353181) (lf 130852286480432) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 8781587010278994346006) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 9076770951952484466724) (lf 1409359877)) (node (lf 10625612834976808796184) (lf 7527136358968959959068) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 5167980549) (lf 1008922871206674504) (lf 5167980549) (lf 5167980549)) (node (lf 128108541542568) (lf 7674584199774221926408) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13758472331) (lf 10940022812) (lf 9076870070726705397868) (lf 13758472331)) (node (lf 1417261) (lf 918821190637289502) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1071941932593037320) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 9003074034455920082956) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 8264925065921484406828) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 1130534358420930582) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389402689) (lf 936830091722620948) (lf 8389402689) (lf 8389402689))) (node (node (lf 84628054252200188107210772) (lf 810731500642664472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 864792845361676440) (lf 9298077846437966217268) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510223393) (lf 1071971070926241872) (lf 6510223393) (lf 6510223393)) (node (lf 3326247) (lf 1044925280483049504) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1062950674377408560) (lf 1105927)) (node (lf 125905692598437) (lf 85769423798300) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352521) (lf 123158993305676) (lf 5973352521) (lf 5973352521)) (node (lf 62129722466349) (lf 7674674271766769500168) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448981879698046982) (lf 98967322124340) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1062952877763674252) (lf 783720904437121068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 1044920335097200652) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 6789140487533087719438) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 13691543628) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 954857684640268332) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 135248185573408) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 9003074038853966594068) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667668) (lf 963853888912949272) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 864791189248278582) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1108015258624950299) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 936849882931986464) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 107213659242520) (lf 1108015258624950320) (lf 11208417415)) (node (lf 100616656707719) (lf 92369580523550) (lf 100616656707719) (lf 100616656707719)) (node (lf 5167996941) (lf 123159664394326) (lf 5167996941) (lf 5167996941)) (node (lf 9298226494919463764140) (lf 9076842994153359736840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13959807116) (lf 878307491996762156) (lf 13959807116) (lf 13959807116)) (node (lf 855780147877691534) (lf 1008905283852566580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098997070630109332) (lf 1130522263255973902) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 974905) (lf 8707908115977032499214) (lf 974905) (lf 974905))) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 7896026214343152943150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 936839992360697894) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 7969732112650693017622) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 7084261378811794538524) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685058205) (lf 12214730806) (lf 12685058205) (lf 12685058205)) (node (lf 893029) (lf 6124985639985762959368) (lf 893029) (lf 893029)) (node (lf 3178821) (lf 1062977062656868384) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 7674674287159932289060) (lf 1138823)) (node (lf 999903581552459926) (lf 774704905331245084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543153) (lf 117660629778496) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 747672307484590088) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 9003056061838852423768) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 819742001116659742) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449862223) (lf 747682759421771784) (lf 7449862223) (lf 7449862223)) (node (lf 7584194665) (lf 9002749775282748817420) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 13691584588) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603545) (lf 747682760361295894) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 1098959680723746836) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346057) (lf 92369177919512) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 819754093060210740) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054863) (lf 135250333057072) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 9076770944255903072278) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 9076861023945032040484) (lf 2483134469)) (node (lf 319523) (lf 864776897878818844) (lf 319523) (lf 319523)) (node (lf 1459221259950292996) (lf 1135024762163740744) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 878296495940796446) (lf 13758472325) (lf 13758472325)) (node (lf 59926672416805) (lf 112160789856286) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396716473473078755400) (lf 1130538755527983112) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7852433461) (lf 8559955861018387841038) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525670533) (lf 963877535526600768) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 91269867290656) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162371) (lf 1098959680723877908) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 7084369463003828371480) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 7896161325630509187124) (lf 1548467) (lf 1548467)) (node (lf 1013431976714764496) (lf 1130537661385048152) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506479) (lf 91262686642208) (lf 3506479) (lf 3506479)))) (node (node (node (lf 73735) (lf 3219847) (lf 1044949469739221040) (lf 73735)) (node (lf 8412526040113757855906) (lf 9298113862040845713436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5973286921) (lf 1135023662652096590) (lf 5973286921) (lf 5973286921)) (node (lf 110016824881924623630434348) (lf 8781478916191355863048) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10671480971) (lf 13087604808) (lf 10671480971) (lf 10671480971)) (node (lf 26941189349391) (lf 94569274916908) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973385237) (lf 1130534357749841932) (lf 5973385237) (lf 5973385237)) (node (lf 135805928259798) (lf 9002749776382260445198) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447049751) (lf 1335374) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 9298077842039919706156) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 828752501791981604) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 82466593570838) (lf 3293449) (lf 3293449))) (node (node (lf 237595) (lf 10201137176) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 105565330604086) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1130537662861443182) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 1071957873766367264) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205143286557491204) (lf 783715955561054232) (lf 8781587028970692018232) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 7084324430306089467934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315496973) (lf 15033303136) (lf 7315496973) (lf 7315496973)) (node (lf 61030076637231) (lf 9003083039456151584776) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176664227982) (lf 100066833334326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7986683991) (lf 1071941932995690510) (lf 7986683991) (lf 7986683991)) (node (lf 958569) (lf 9076870019049658892302) (lf 958569) (lf 958569))) (node (node (lf 118209782210711) (lf 7084252369413516525592) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 864786791201767470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 1130531060959739942) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 6789149499130388987926) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 7822131141761518780444) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 105560633049152) (lf 16980091037) (lf 16980091037)) (node (lf 827429) (lf 8707529810309797806088) (lf 827429) (lf 827429)) (node (lf 3342661) (lf 1071986461069115424) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 7969930278730879074340) (lf 1204363)) (node (lf 35736342749213) (lf 7084360458003596869660) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624304824) (lf 138551351017536) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 972852292208558088) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 9076870059731589120088) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 864777995108745246) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 828747552714588168) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 1098955282677366796) (lf 7584161873) (lf 7584161873))) (node (node (lf 99516071190675) (lf 98966985883700) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 14362673238) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401625) (lf 137998776008726) (lf 5973401625) (lf 5973401625)) (node (lf 1139548161054703804) (lf 6789140490831622602772) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 48930482233365) (lf 8264916047727113371672) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288703145) (lf 9298023803242437673012) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 1062950677531951160) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 9076861016248450646038) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3309929) (lf 7969822193439333613606) (lf 303109)) (node (lf 1400995) (lf 963856087936204828) (lf 1400995) (lf 1400995)) (node (lf 1468220762757857286) (lf 917576) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 16040960235) (lf 828737101985349640) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 963877533244899358) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 9298113863140357341214) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7718215763) (lf 85221546655756) (lf 7718215763) (lf 7718215763)) (node (lf 139104664461525) (lf 747675606019473422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822122132367603810436) (lf 13087801408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 819749695013699628) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 138001057775648) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 8781478922788425629716) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 864774696171208728) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564851) (lf 117659824472116) (lf 1564851) (lf 1564851)) (node (lf 123709823844560) (lf 1130534363923857512) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244337) (lf 1107976775717404704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 1062968266563715120) (lf 2617434119)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 138546787516494) (lf 7047159881) (lf 7047159881)) (node (lf 139104127639725) (lf 8781587002582412951560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745353871) (lf 123156577935456) (lf 11745353871) (lf 11745353871)) (node (lf 34637904994319) (lf 95668786495534) (lf 34637904994319) (lf 34637904994319)) (node (lf 134704738771155) (lf 1130538755796418572) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805122822326) (lf 972855590743572494) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 9298113870836938735660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 1130517866685792292) (lf 1728667) (lf 1728667)) (node (lf 3490059) (lf 1044917583901622294) (lf 3490059) (lf 3490059))) (node (node (lf 1302683) (lf 8265105198911463276568) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 112162400469046) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 630578717843881992) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 1062963868517138464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188989885655097348) (lf 107212584894488) (lf 8707908139066776682552) (lf 1188989885655097348)) (node (lf 92919941079177) (lf 9297933719155262193694) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 90170356359204) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 666609712812425228) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 954868685393788992) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 747682760227078164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 8559964871516177481748) (lf 7852597305) (lf 7852597305))) (node (node (lf 7896026202252887867526) (lf 6346391613663047041048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 95665028399150) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 1130537658029604902) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 1107967979624464406) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873420) (lf 86871887822876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 7896125303430559924288) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 6051207670890045292552) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 747687701318516772) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155659) (lf 3408207) (lf 9076545771971115532324) (lf 155659)) (node (lf 86441664234464075638292494) (lf 864783497901375516) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 105560633098304) (lf 12819292335) (lf 12819292335)) (node (lf 860263) (lf 7969669054559328321544) (lf 860263) (lf 860263))) (node (node (lf 11342520453) (lf 89620399128600) (lf 8707908152260916215888) (lf 11342520453)) (node (lf 101716168319113) (lf 7084360459103108497438) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472298815628) (lf 698134917183275016) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129856946225) (lf 76969035431948) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 107214061240366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 11274928200) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101266) (lf 1130522263658627092) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7047159865) (lf 81367081943060) (lf 7047159865) (lf 7047159865))) (node (node (lf 13745439023113) (lf 711652311524687896) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 95665028448302) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803997) (lf 127553751547952) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 9076626829067826954262) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 9076734923155465437220) (lf 7158066364012550996100)) (node (lf 35736342732825) (lf 7896026204447548293148) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663171) (lf 123151745400904) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 1107960283042938888) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797121270128132100) (lf 89620667564060) (lf 9003083092232709718120) (lf 9887797121270128132100)) (node (lf 11745452171) (lf 86866653675550) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434569) (lf 1130531058946473992) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 8560262104693537964044) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 1135006073083625524) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 783720897994670124) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 1130531059885998102) (lf 5973286937) (lf 5973286937)) (node (lf 1024097) (lf 6789149498030877360148) (lf 1024097) (lf 1024097))) (node (node (lf 48930482233353) (lf 95667712540696) (lf 48930482233353) (lf 48930482233353)) (node (lf 864792845495992472) (lf 1135006070465953844) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332555735073) (lf 1044949473161969744) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 828752495148040224) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 9076861025044543668262) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 918820093407363100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 729161) (lf 9298113888429124780108) (lf 729161) (lf 729161)) (node (lf 1941613) (lf 1071931485487235080) (lf 1941613) (lf 1941613))) (node (node (lf 43433863536651) (lf 107213927809068) (lf 43433863536651) (lf 43433863536651)) (node (lf 846771849111306380) (lf 1134993975838375966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 1107963581577822222) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 1597512) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 8265006130714777223212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 130852286480416) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 8781695095570539806740) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007049) (lf 105563317338136) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466523) (lf 138550545711156) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1130534364192292972) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 130849266073632) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 1108013059601662000) (lf 11208302727)) (node (lf 100617059377319) (lf 810740302507048990) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 123159530176596) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598572) (lf 8781623031379431981064) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14026907785) (lf 878297596391964716) (lf 14026907785) (lf 14026907785)) (node (lf 96218744414351) (lf 864790095776448564) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854716114) (lf 85221681004558) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986913337) (lf 8560117990604973473806) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171548823) (lf 138551552344176) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 138550008840236) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 91269867372582) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 738672805482364950) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477269) (lf 756691609286066204) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953559197) (lf 117659958689846) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 5534689829625983565832) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 1062968266563715104) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1044925280483147812) (lf 1204357)) (node (lf 105014031999119) (lf 6420241642551826022428) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 9298113881832055013440) (lf 1581121) (lf 1581121)) (node (lf 974951) (lf 9002686722688942260232) (lf 974951) (lf 974951))) (node (node (lf 1138699) (lf 734173611149213724) (lf 9076870055333542608976) (lf 1138699)) (node (lf 828755251310133384) (lf 98966650126366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 85221278220296) (lf 5436465167) (lf 5436465167)) (node (lf 7584211025) (lf 6789140486433576091660) (lf 7584211025) (lf 7584211025))) (node (node (lf 29139004497941) (lf 1008913530592428078) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 11275206728) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 1071941933398343700) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 1044916484389994516) (lf 2072827) (lf 2072827))) (node (node (lf 31338296188951) (lf 819747501359153176) (lf 31338296188951) (lf 31338296188951)) (node (lf 11511056563710617616408) (lf 11677859886) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826911) (lf 130850138996784) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 9076734915458884042774) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 8707908128071660404772) (lf 2483101701)) (node (lf 10625756967207516225560) (lf 864776895597117468) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 5704851461) (lf 1135023662652096584) (lf 5704851461) (lf 5704851461)) (node (lf 128108541542568) (lf 8707601867903835865096) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112710479093899) (lf 92369916772382) (lf 9076897092324469669996) (lf 112710479093899)) (node (lf 26941055131685) (lf 7896125284738862252062) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 1130534357481406472) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 9076861010750892507148) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 13087719478) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 783720900679024684) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622493337) (lf 1130537656955863062) (lf 123709622493337) (lf 123709622493337)) (node (lf 925793) (lf 1044916484390125588) (lf 925793) (lf 925793))) (node (node (lf 84628054252196339615170568) (lf 7527082313574408159256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 106389051217826615441096736) (lf 1107999867945271376) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3391789) (lf 1062939679260966944) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1071957873766367280) (lf 1006706695)) (node (lf 99517145063557) (lf 10469621788) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047094345) (lf 13691125836) (lf 7047094345) (lf 7047094345)) (node (lf 68726792233005) (lf 7969822176946659196936) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593097067773902854) (lf 100066833752118) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1062952877763625100) (lf 864785697729937452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7852433491) (lf 1130531059214909452) (lf 7852433491) (lf 7852433491)) (node (lf 7986667575) (lf 7674584203072756809742) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 123158389325902) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 11543314476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 138005219033120) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 9076861015148939018260) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667656) (lf 1008889885857742872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227824150015983770) (lf 7822284278442500816950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1108015261108060268) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 972878680487821344) (lf 3359031) (lf 3359031)))) (node (node (node (lf 747680011046158471) (lf 774708756306296856) (lf 1108016358136594480) (lf 747680011046158471)) (node (lf 127004935774343) (lf 92369580851230) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315529805) (lf 14362214486) (lf 7315529805) (lf 7315529805)) (node (lf 1135037413527748780) (lf 8781713103371979554824) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13959807112) (lf 94568939323436) (lf 13959807112) (lf 13959807112)) (node (lf 1071961176664260774) (lf 12080971828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364884) (lf 1044920335231418382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986815065) (lf 8781695092272004923406) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 1130517866820010022) (lf 6241820749) (lf 6241820749)) (node (lf 3522835) (lf 8560027923010472411158) (lf 3522835) (lf 3522835))) (node (node (lf 85837127663781805736280084) (lf 711654507863588892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 138550679928886) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 1071984262045827104) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 7969822192339821985828) (lf 1204359)) (node (lf 999903581552459918) (lf 94568469331996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362543137) (lf 123158187999296) (lf 4362543137) (lf 4362543137)) (node (lf 16577798375) (lf 74770012176392) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 878296495806578716) (lf 9076843038133824847960) (lf 11476770955)) (node (lf 1044936279962468488) (lf 100066161770526) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6375989263) (lf 1130494775062216712) (lf 6375989263) (lf 6375989263)) (node (lf 62129722695729) (lf 828739301008605196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980732527781374738436) (lf 98966985834548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 1376334) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 1130494776001740822) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566573) (lf 1107966880112705556) (lf 8389566573) (lf 8389566573))) (node (node (lf 48932092846103) (lf 11275534360) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719529) (lf 8264961099116549947444) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054815) (lf 138005219033136) (lf 6376054815) (lf 6376054815)) (node (lf 3244321) (lf 8707908120375079010326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106501) (lf 3195235) (lf 828753594659766310) (lf 106501)) (node (lf 417827) (lf 105563585773596) (lf 417827) (lf 417827)) (node (lf 1459221260487163908) (lf 14362001480) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7449976939) (lf 7969741112153366380552) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 878297595452440606) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416781) (lf 963857187447881758) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206733) (lf 698136016963354636) (lf 15101206733) (lf 15101206733)) (node (lf 68727329169461) (lf 9002677718788222386190) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136348821) (lf 105564055928896) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 810742498443296812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866671256) (lf 137999849668640) (lf 123159866671256) (lf 123159866671256)) (node (lf 3187075) (lf 7969822183543728963604) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 819738699897421848) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 8265096207105371308084) (lf 1548459) (lf 1548459)) (node (lf 123709958095064) (lf 1062977065811017832) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522863) (lf 972868784883023904) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1062963868517138480) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 116558702215196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028745) (lf 14227767374) (lf 7047028745) (lf 7047028745)) (node (lf 110016824868412175078228012) (lf 9076626821371245559816) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11745222795) (lf 112161461657676) (lf 11745222795) (lf 11745222795)) (node (lf 34637904994343) (lf 954857690277511212) (lf 34637904994343) (lf 34637904994343)) (node (lf 6241820693) (lf 1098963530625744908) (lf 6241820693) (lf 6241820693)) (node (lf 135805928259766) (lf 9076536752677232869390) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84022336846697872777953286) (lf 1135023665269669972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 112161729380396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 936838887815544859) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 828744798566613014) (lf 3326217) (lf 3326217))) (node (node (lf 253979) (lf 112160387203096) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 100060793208886) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 1108016360619688046) (lf 1990891) (lf 1990891)) (node (lf 3211577) (lf 1098979471933243424) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188989884648439812) (lf 810737553325326360) (lf 8560262128882793775160) (lf 1188989884648439812)) (node (lf 8486322021408760414342) (lf 7527046288075924013086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 138553498501216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 9076870015751124008968) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422740499) (lf 107213927071788) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622125) (lf 12215189558) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401623) (lf 1130534357884059662) (lf 5973401623) (lf 5973401623)) (node (lf 958553) (lf 675621310113693716) (lf 958553) (lf 958553))) (node (node (lf 6715326495144419672198) (lf 702645109585575960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 8265006131814288850990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 1062940781927301158) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 828744798566744086) (lf 3375385) (lf 3375385))) (node (node (lf 846763051944411276) (lf 7895918118056491204636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 1135012667535720512) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 8781316786604770230280) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 1108015258624950304) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 8560226089090658467876) (lf 1335435)) (node (lf 53328528793629) (lf 810733699665920028) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624304824) (lf 954875276826345544) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 1044909887320227848) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 107212853329948) (lf 9076897081329353392216) (lf 1155085)) (node (lf 3154468875) (lf 7822284265248361283614) (lf 3154468875) (lf 3154468875)) (node (lf 44535523156041) (lf 1130504670667014152) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584161841) (lf 8560117989505461846028) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108257235091) (lf 954862087988478004) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 15033761888) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 828744803063103510) (lf 6510288981) (lf 6510288981)) (node (lf 1139548161054572732) (lf 7674584206371291693076) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 105565196386356) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 1071957876786708536) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 9076870023447705403414) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 8560262118987189125158) (lf 9463472261)) (node (lf 1466531) (lf 1008892084880998428) (lf 1466531) (lf 1466531)) (node (lf 1468229558850879494) (lf 16912449608) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 15906726091) (lf 936823494652854280) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 107212987826206) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238057828838834188) (lf 116558836432926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933395) (lf 738675560435449868) (lf 5704933395) (lf 5704933395)) (node (lf 139104664461493) (lf 78068547059726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230220957885309074) (lf 112163272884296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 7527091331768779194412) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007711) (lf 114359611818016) (lf 1007711) (lf 1007711)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007063) (lf 864774696573861912) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (node (lf 3309873) (lf 101158828245024) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3506557) (lf 1071975465952673840) (lf 188423)) (node (lf 10846928735012479320070) (lf 1134992876326748188) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028745) (lf 917582) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 9002947931467330224136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 11275624560) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 95668786544686) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530389) (lf 85221680873486) (lf 119311307530389) (lf 119311307530389)) (node (lf 1112522164304265398) (lf 1044913185855242254) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301523) (lf 1135030262339436640) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 1044925283906158628) (lf 2056395) (lf 2056395)) (node (lf 3522827) (lf 1062931982679539734) (lf 3522827) (lf 3522827))) (node (node (lf 1269907) (lf 117657945423896) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1008906378532208694) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 7674476113383164837896) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 1071971067906097184) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268778631) (lf 954852741401444376) (lf 8781695115361749106744) (lf 10268778631)) (node (lf 128104447402149) (lf 7084333437505344225310) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298815690) (lf 114359612170320) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040935598) (lf 666609713886167052) (lf 16040935598) (lf 16040935598))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430828) (lf 1008911880922333248) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804250415315) (lf 1130494775867523092) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852466233) (lf 8707538824106122330132) (lf 7852466233) (lf 7852466233))) (node (node (lf 7896026205551489900678) (lf 6420178589958019465240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 1135002771931070510) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 1130538757541249062) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 7969822184643240591382) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 774711505353801756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 918839884616663104) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 6124994647185017716744) (lf 15906676901) (lf 15906676901)) (node (lf 3293511) (lf 6789149506826970382372) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p28046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x141480086db02fa08d4309916b0d4a03cc2e1844104c2402c00486370c7218ec2ca82d90936201c0788859013e1d6404951eda3da409c30791470dce400481285f923df186431451ed8c2e141436d91eb8d4e47a637c9024a3cb133421b40c582ae0024100808f018a037c76742798c3208ec13b827905060b4480591e52029479e30c823b224e0dac80a827905a2402c8f2c69b082a0c0a368d0270c2608d43a787570eaa21543f4882d106e20043d5844104c6098436882d10b8618d431b902323c7185434151bf806201da8b1c23503260d048b1807aa37b015480e8705202a46f4800823b0c320a0c89382771ed60d7c0ca902700f6452c8eb51bda03a46fc30b8055237a01ec3ab87550fd220b440087ab23ba1a9c8f0c6f72049477e16c8260a3bb08d4309826308820cf427986daa3b70b4406f51bfa03a015481391d70fee214c3a691bea3b31ffc8e38260a3af183c27a8440a3ab1fdc0c991d390a61d3403c51d1a1ee1fe28e7c6f5204947360058017239713941968140a3931ba481351c7905a1eaa8e2c183038e070480e8f1f09ee03d40ac51c38aa611fa8e0c61b0dbe175c34145038a0614042b151bf80f646f60d38fa8a3770b6c13051b98bae1b0a286c6910605142e28585510a1946de26a84368677017c22484fb235e0cec0ad51b5831e3ea28d9c18d1f5146c61a6919682b311040ac833b86761ff28d7c60f09f611028d6c83d00f246ae4168754a35306f41bac06501190dce1b983bd06e9469e2fc862ea32f08d48cb51a585a219fa8d1c23505b2098406691a18f4e467e427876ca33b003c0058176a337002c0bc5199846a09848b08078a32f182402e8262a32b08d407a81890682098c8c9c15b0f520cee4258774866f0cec1da8336a32315ec2cd85b48e5b2c7c3968b22a31f05fc78481a11f9d05fe0cf81ab1e1905ee0bf801702f51b2e3658f0d1f9e06247ad46cb8d963c240cb8ef68d97068c0c58f568d8f03f409d466f8d96172436340af803a02bc85e466b8cde171c33547b1909a1ec2607c6b30d6a303a8c6c29d05c9462e35386c486b70ee41d982178b3a085a1aac35b06aa0f3a8c4c409081609e28c3c40706d946162ef8026a30703f40bc51818b8e19ea8bfc7e9107d090e11980350572090a8bec0fd02811b7686f86c88db31b642e886dca2f7101421050cd83ba43342b15177824645da2dec3b7077e10822ddc5bd0a8e16ea3f3c3b10fd61f9a3e9c8510fa545e636789baa2ef161c85851758dae1b541b5850883fb076c0fe5173847a0a8c013514f80aa453a8b8d0b3074604ea8b7c34304c545b6201841aa2d7184c21f515b805e456a8b4c0610881459e18583cea2cb08ec30e85e0a2c7098c8b0c6810e99457e082850109954576140861d00ce09d28adc23308a2014c121879b80ee1e6c8acc8550e9d1ef642787bca2af189c13091558d0220e28a9c8530f7145268a3914900ed45468a1880ca29f10fc8a6c07722971fdc8a4c8530e9920564288814a28f08d43d187f704c61b3c22051458c2a18aa8a1c8530fed45062a78561090128ae119824293df28ac4f7822112ed3be60cc818d034a3be289fc6150c5144ee388913aa27b17a422d8434a2771aa42b151398d821c7a89bc0fd027944d60eb83fd02960822899c1d707fe032c10546bd8d7a1ae42f0421583ba0852898c4fd225f1d0c3c6512d982e44ae63a872b18ed1c862c48720828b1c3c38f87210d4e17f42f0413f827e003c0a244258472010c300832b050e0962211c4250766108a39dc0090e761ce2894c64308d11dee428877aa24f08ec1ae828304ed44962f58242a2470dac886431386260f3a890c01d02f1447e07e817c8fb3212c3ec511d85420b1a88dc8550ee1446667b8cf50ac51fce41687f2a22f21543cd510d8d4e1b6a1bdc37b13191e86024832f02811d063a087a0813b078404e4821909620823c4d10d0f111e3e3a2878ea22b18f433c51138c3e09da888c23b04f1443e07e8176a21b218c4174135826a048c013510b8bae1b12884c2a105e507ee2c381faa20f160c27450f583b643d2882c3e70841440e3f88765909e1d92880c3e9084143ce0ed90f2908b213c42250ff8d4e1b0a87ec57f21f70fbc87cc70f0e4143de42a87ee9037218c40d48098efe20c23a2c74510111ebe42c87ae8e871d0c40f50eb83b643aa87ac58b21e70f9c0fe50f18fe620b43cf50ef8f9221443c050eb8b1a43aa876c7ef10aa20ea875c3f503f943a631e8666a1cf1f24428885aa1cb0a8417750e38c2e18a2870c5f90d8a174431446338b8a1b5a318c6310b8a18ca86fc5d10bae19e286ec5c50b8e19e242fc74710bd436e30d86d6a1b30e7c3c250d7847a08fc1e750d585420b32869c3b705dd434637286e31fc91dfe42c877ea19f09241f582c6a19b041410a47c790b21f1a865c4270852158a864c3070645431e35386c6a18b12ec27e50c386160a841f583cea18307542bc81eea17f0fb409490b08e971d2c40d84fca17b07f40fc83ed028142ee1838350906b17e431447b78f321a0642987a28cff19fc2e786808e931d243db47378e6e20d42e147b3909a1eca85cc0fd004d42de0ee821689d7130427550b590c61e223c8c8330f2142ce1ce878587c6106a3a3c7470f093a967518e990d0e3a920fdc1db025607ea858c1db03f5) (q (ReplayFast.packedGroup 6 0x1fbc400876d08820334279800323ca14ca4d1c981236a268a8e2c7bf2389478680f80331c5a4894800861323c2402c0348ecf009a479c8efc23523bd47867168f6b236638b4018804d00f21d5c3aa87e9105a20043d591e0a42b1a9c36a5211899a14ca8f0c04d1ed648948008613088201bc8f0863902aa03644c051e18306489480086131c5a458c0269215037e05a40db901d1e3e00b403a87570fd22004220921123c1485691290011c5a458c0268183006201d47b586130eae1d543f4882d10021eac8d78441204e13cc30b92150c720cf436d85c90c5d45262fc9148a42b3dac3ab87e9100246bc8138613088213cc1cd86d8a36b102c1085163a2c6019c0328f6b202a46d480090151ed60d0490a921ca45f17dc03d51e5a3f6479208cc31f09b20462916c60b093210fa8b1d16300d203ba8b1cf6b1c5a4054026922d0c26458a916d225200148a61a08638a44b01ac07744f1836a0232276c4ed0a9213c2903c061240d09e606b8026842f080c767403384f238b480f8217006648947b58183051a02340208f1f245240740ce8fa8a45318ec800828d011a00fc74880411e3e003c30980611ab23ea40f2922908821ffc41687ab24560cf41d483ab07c607dc504522b80c218e2914c4f30a6a14cc0bc857b244f16742dc522583060a3404680411e3e06147d44033a03e09e47168033042d484627984f5204e185c886516f80b613dc101844102b21fec003884f0eda0332019c28d00663dac0dd808d008200fc9124033851a45bc800861300c248447488033011a0104912cf1f1d2235647d4922503ca40744bb84d503f2161c4e552259e3e3a446ac8fa903ca25dc0fc85870b0214da019c1c70382407478f8fa909ee03d401981e508821fe442a877109aa045a908c03f01c202347d48ecf040647128b7c23b0c3209dc8d3835f22dd085e80a9211042e060c04680411e3e066c7d44217850a400410b900aa43f471c2204217830640546ac8087236a487c7b582171f52066c0d48f1f203a47ec07e8537226e160485e521f80c2060c8da8f6b042e3a447d4819b03523c7c80e80fd243e47f631c807d067a47f4813521f8c2601843d287ad10aa1fa43f78801088213cc299803723c9085e3098061046a060c6ac80e11f523b3c0cd81a905b23c7c80e826101fa1eb43f48801088213cc29a918302fa102410b5219887e484e068919f0ff5484680a921124323dac90f9212a447161c0fc5213a42602144c952218dce409290fc28520023a448059015010e022c90f8ecf1f52104c4de9221077a0ecc1078401136e443c1bf83311359488680a900b1f52104c4de841b21660f9c4bb86c703ca3c7a90fc61300c208d416c809104c2468c3d287ad040221543f4873910021104279918302f23c7c0798033001148767d490152016104c579921715f148663189215828e405414290010682402c80a808b136e3ea490b84131379484601f9015242248547b592192425486e130830322a7454c3d15213a352484c80e90270dfe185c8d39024a433022c80a900b1f52104c80089bd01c23b3c16c89a30806106c1db82eca42b40043098061202a47fc1a090270c72185c3d687a30fd2214c4008793088213cc27b901d242a18bc2e486d4a42b3ea480a900b0826485290bc40106da0ed420d52158116038429a8ecf0b42080c1175211807e08ec142861904ee48447b5836b204e484e8d486f32039484630c8285047609dc13a84071f52051c6ac80e11d9e08441018a6ca41f214c3b9520d8682098a8fdc4e523f5482e282836102f5482619684e50d91481e8eb91c700fb08d403e52058c6e194a901c4c30ac548062e985d5004d47fe1a691af0c72471e8e387fea3fb14140be514989b2409213cd01f229209e28fdc5f12049452e8a58000a3f31aac1e751498b7e01548a491f4a3ef1bb480a51f58bc618a28f9c415071d452630c86172002409c0189148a3bb154c2dc51bd847609da8acd15900e91c163829014a2df40943709026a24f3c7c0cc8fa8a23f007405f407d8c2245ba03dc63d0cd1000603d800100f920de1af82768d4b00c421b46758c7a19f22e1c1b7223d09e680f8279237a405489390010062184c11a805523e609841688077229e1d3c3ab874d10aa1fa442988371002451c813861723ba175c35285c30cea19f481151f380aa479e8f387a2a24f015411d8619224e0a0c7b5827706be409c8d791eb8fee479e429874d237d46f602a803100ee1d5c3aa874d0fd220b442988010f5646f48008613228e409c30b91eb23b946f62fb91eea37346e43325159a2b21fba3edc1f502851c16382901c8f7f080c7d44279a042407c02a91bd006201dc3ab87550fd220b440087ab04f20cf431c90010f7e40541af835d204e46bc7b547bf80aa407c01880770eae1fa440087bf1ed646bc0c98755105a09e43ed874f10aa1fbc8f351f188260e3a8f3d027203e0cf480586f9082a40941c785f90d4e0c5c8f286c88f7f015401880770eaa20b43d58279067a18e480087bf23ce47b637690268c7308d4309826284f3015401880770eaa20b43df87570fd2200403886391ed646bc81382792002184c368c44109e61b6231cc74d10a647b480a81bf0c721b44800863b8c32449a31cc755105a1efc3d587570fd220043a788550e7220dc6ab861723ce) (ReplayFast.packedGroup 6 0xc08b828100ce20dc81386e3204a071c11d8d5d1ab20d74139827707520eac30e83e3064a100c81183cf05ce3b3c24c89d889a300ec3d287ad10aa1fa43f78801086a10dc220843f09ae13442ca84630eb315143ac84fc86d708ec1b59112a32708ec8c48210972b2e54313517f868a13ec5ec516f8dde4072057c58b015d458e8e987f6906f08ec41b476d8eda408a409c859102545662f491b6a21b187c1af910ca2a744ec2b181050995452e0808562a293136421b4263846a098a8a3c2350c124832893c235245a0b8c8ec4117822e402a3b6c0030c361db2810c0030e06405208bc1170e02000a80fc02d034201e2716c4f70881207e11a91ba8fab15143acc81f10a220923aac60923bd09e604c856282bb17a4302868d0c4d045e80e87591ed62a1c80a815d200209e4716811700aa000c22b91bf00aa000c22b86070eaa1d3441688530f56451c31c91df204e0cf476787d507520eac1078e9187c6108241bc61f106d057654390151c5a1d640ae8f6a8eb338b48d982791c5a000c22b8117132509e671680550006115c3038d57030609e4220843f0b2a3a443a787570eaa21543f4882d0e7220fc3d5901f200208d413091df05b60b4c5439015038a06fc78f8f6b005a03d40788009013e119424d8093100e21643ac501f8006181c22084f3150e40540df8f6b09f6409c30f835f172a443431385e720493a460c1800308ae00025cac69f00052a1e3818002822f000c3118299022e3dac1498e2d02bb015400184570c0e0d74036815d150e13cc8f58440950f06fc0be80fd224d057602a800308ae181c1ae81bf00da09e44db844109e61b3c0ae85350a6605f4813857b020a187c88684ee822f38b48d9811690971ba400147718eae45fc31341179c5a000c31182990526045c19e87708eeb45fc3ab477180a2000c303845704f246bc220902709e6187c3b6d10d239d05760e2815d0a6509e60018457229505760018457099a47ec0189159086d045e13c8f1f01ea00b402880030c0e115c0ae807907420e8c1cd874f0eae1d347d48bc9172a21543f488530ee220043b991af0882055c81384f3043a187c88681170d6a409213cc1c502bb01440018457136e0d7c813914b235d056e0e082788067137c2b1400382b6013480f916f1c5a019403380631ed6400476782350c26000c30a86172046409c171849909f60d345434003a01645bc7168033203e000c146862f0b92056c0318ecf00ce40040328f6b009a05743b6834d204d1db619e86d682bb0b64309823504ca1e9c3d4884f10961db43ba8fa904060574066403382b645bc71680672002184c0318ecf00ca3dac026901f202a48a43d687e9100200cc30a86172046409c24c84fb088500ce80a901f006618a480f484390aa210a543c2651363471c221415b9362056a3b4c8530ed1212642788489363407c8b189af851a18c24d1c2b70bda11d490249a1a2a60c023eac1bf24151efe00e80de8e0b0d3427d91930c71056e0ad87048a1b08d490d431f838609e6020808c82b70c7c800861300c208d480a901f201645bc716815b0a1a172c2e685f7204209e476782d904c21e943d187a710aa214c42787ef0f721db43df87d51e3e03f40208027011e034424c90dd20451f562f19149007610e23dfcfa908260bfc326830284f3407c28685f7204217342e5831f22de38b40ad81bd20024054805827901fa01043df802701c21e940478e9110aa00dc15b84750ec6029a286c31f22de38b40ad81bd20024054805901f04f203f47d484130f7e1e8c42987b90c52185481182db0a191efe03091fc84f345bc716815b202a407c8f681bd0c2e141429985350af61b5435386ad09dd056e18f916f1c5a400480a900b0c260184001901f1ed60d0491487a50f461e9c3d4885510a6213c42587ef0faa1db43ba815b0bc617e42fb9025204209e476782d90f7e468c0aec0d3000e10ec0ae4365800e055a13cc0e11f523a440c78413006e11d41c786b50871056e18f900100c240548058f6b24521ea442587750f5a1fa4400916f1c5a184c80f8365204e0dcc27d919508863c7c0e1804102b63b3c24c913f2045056e1a0901f0c523ea42e985d50c2a063c811815b05b603cc13c89a086cb438c80f431f86ca0c7c80e4365888e000a18fc9a31ed60d9480f8619047640548b78e2d050a18bc13a8277234e17dc203902520422a1c0468041007e3c7c19b8e9122920c7c23a8189136246d44d74a87a04a3dac767900b202a35640e18fa904223c7c19b820308260c7c2118a8686cb0d944d1c9a323ee409a3eec8630fba0ec24d1d01f0c3208ec001836b04ee0a144d14365a03e186480a8365204e45bc7168285234e48828b7c44b00050d96805901f0c3208ec80a9163050a18bc13a8277234e17dc1738365204a40848b78041007e3c7c19b8e910596452418f8475056e2ccc59a91b58b06121a8b7d01f0bee408481285cb201640546ac808d01c2035c0e18e910596009c78f8337056e041c8a4831f09862cd28b1c0031347112c71640338bf247a2001c033203e458c8f080672002018c767900b05b2184c0328f6b009a3ea4001901d032245ba001d00b1d9e3ea47b5820305b2184c8e28235051a35644d181851e3e000c132833d069a409c30b862f0b921b5a001c7a50f5a1e9c42a87e9109e))) (q (q (ReplayFast.packedGroup 6 0x181c42c85350a6613348108f1910c73c842f4803b107643dc21b48599d760a440018ed10b5221640ce8f190b8640841b09127186521660018ebb1da216a47b544b380ca022c25982811d9a4064804805b0d42181c21f914310723c82259c29110b244e443189a30965218e7fe9159067a170c43148599f4627242d4819d184e408478c44b389663b4c76486a1101b355c39c44b390b212cc406914322ae1ce48025157859e181c21f475580b21d528a8c60904c1216635090050c26034c42c91589e4317a43134d57a2a212ca069c05905b209848d080d290ab000c42a8d571e42455c8d451598e72471c915515780063aec247844521793c8600188551e41444e2fb86289e43355c75d8f21091e2c1c85ec2851f45355e85e9113037a355a8a9c4712279355e75d848f1aad44e61678ed1201a44a48014fa39d763e8c7d2913380b644a630982d909af135c39c4d579d763eb47d2805b0c0e1a846ab512789ea3b5a889cfab0e0e3eb285ec44f1f593c862268faa90ab000c42a91a9204616ec583848f1da22c362d48b0c947302943b1876a90ab01941bc800310aa08ec811808b01da28e429a90211e42123c7658eb3082642f2790c3791392066c78d8bf18826108c5f84a3986f228e481091130352066c7904a399472123c76885a90352273a51cc9431392309c0d4819b04523c8451c80fd224b02a4013485586f2019400190230116215429a90211e32066c889c9c9091e3b2c813c413204d3c661678f1b1d663c64863ca870c260b6426b4fa993922fc41158c2690ab000c7d48854a187437c36a50bd8336409e21189bca04b437489f5023888a000a810c0fd230605f480ec409202b167485b500b8c2a445242aced1091e2152800c58107da07f27d4c5a903523dae2dd89ce9e3f3b443838ed29d9f16040fc4d5d81a246841304d5b889a113c81444d79002135c1304d598c3a09d26abc43f0ff61f8c5cac4b31347168429a4863a01a3c6c765900f00b6181c21f87f921ee17a401d9211086d2166100833d02f52156806900305b2016430982610f561ffc222843e90a7432c8a948518c3e45d2427c0592345213602991989067076c85e42e78c120b9a416c1dd232520ae30591268e0b01843824827838a472a412c6871345208e02991de902f01848ff480f80c248a2402c233224905fe0d2817e8fd71c3c89c41ef83aa07ba102c1d70409082e0eb820a8e331c2438c42478466091a122c233048907c60ea81f083e707540f9420d83ae0832104c1d70411081e0eb820684bf08d412f4261846a0982062c45d018903ee3f580fa81271fac04947878fd61e1a3adc8330eb51fa641988168ebb1fa43ae47578fd21d5a39fc82d0e7d1ffe41687fe8ecf20b43b3473d909a1cf2401c84d10091f2642887c88f8721643e1475f90b21d7a3f2c85910051f3e43187ce8fc7213c4074797909e1e5a3b1c8550ec51cd642987348a8b20ac2a247e1904a15123efc8270a891f0e411854487631f941d847c18fc20ec23b7c7e307611d7e3ef83b086131f04184475d8f860c2207dc76f01f5024e3af80928eb71d74049473d8eb6024a004c73d00111cd639a80088e7f1cfc0044a878c260184247843e9097076c911483f80b648b241bc1c5239920a629591908fdf08ec8c447ad84764572121c5ef04851db6214915e8e7301848b54723884e44a2390c70f0e411c7e2cc9132820f077c08342ab847a0aaa13ac23b04e911a6213846883ef076c0fb41f983b607e20ffc1db03fd096e11c825a84b308e412c42558472095212bc23904ad09ce11d82728c8b1c4c322471d8e1e1c7a38dc70f0e3918ee387871a862b08fc18a44cb8852132a129c23904a5084e0ee82128433077410c421183ba084231cc70f0e450dae036836a867701b431d42cf80b6018476440038006018441b900082bf057c01342cb85960edc16741598a8a0ec43f78828818b00ec8ac40038006112400187392016000c06291c8822f18f433240c582b22a1c80a80c50006181c08b84d10a0a0d8480082e70ed909de8e8843e818b402c00184491ed6000c41b90010bd2000c062860706761fa43d68639029e09da41bc11700062a1c80a84d123911fde20390c28fdf20cc3f247a3855a028a3b9c3170281031600180c50e731c0480e44d180ce0a0441b40c5818a000c54390151096409c26891ce89af1fa43d644d1822e070c02084e5065a1a9c8e5813f218e4824012802307ea16342e285c702890d4e2a48506842f0d4c1e741598bd2000a062c0030e02000c224815920023c7c00182171ed6473c062900a8677000c303883f172903168ff902701ea000c30386a70bd200ec062833d05ce408c30d86db09e609da173c23505cd031600185e90c0e031413242179e3e051c10b42e785b61a348ab4217a016000c30385e9042e09de22087ff105a20f4132c69f0c4d085e80582350006181c27982170c72098419e86cf05b61db48134217800617a43038d5b1aae1ba426840c5846a000c3038117107620e442a88530e721dcc3d187f70012055c132843f01860b4406280631d9d05668108003022e019c1408837204e45bc0018449022e40840e3828100ce20dc813823b1e3e000c3038d5d1ab21b8c81282771ed603d427d815906760cf413983a907560f8c1928403079e3ea4173821684ef) (ReplayFast.packedGroup 6 0x10c84d82570bf618043e890a482b34294067903521361bec8578707084a420a07cd1171076189a07bc091056600d402b823301ea079405187350ec1033602b8769241e0d9406640cfa136111c7fb909b019e3d3c26a80f7011600f48368f6505663abc073908d01f22c32067c0f70382033a07cd09b1e9e1354584857b09d215442da40f784623e7484d80f7211a3b4c3ca40f784623e74120909b20da039c75782cb1fee0acc0c88fa31331033e1188f9d007a17d4119909b20da37346e89083032e116484680e501ce3bcc7578ff700ae024410182b3082628ac3cc879d0ed21cd43b28797019e033407c80f70146029c117846305ba0b540f681eb0b46056222cc2311f3a426c841819720da11643ca808b0ffa3fda3cad09b08b208c47ce827701c23bcc7fb82030b523b5213bc49d048241b475782cb09060acc238899a8463426c836806513163e9c75780e101ce3bcc7fb908d08b216a413b9083082606a47b787950fae08c411781e3040240147a781b51ffd401601e85f5236e0c6c3fa874104893ffe363910f062e0cf41c74f6f807a17d487b9117236e10dc1228f4f099a0c5c7b7917c84ef06ec84d908d08b2019413b90470502023213bd06d04ee42947d4c28d011908c620981a904613e9e836898b007a17d484d82b314561e743cf87650fe63e8c8db8437086a3d3c2668471036a44dc84681e301ca028c0488ef29f47111c84d498b8482426c8368041007e021c0428f4f1d5e0b2c159898b033a3fda7b8c061103f184c40f4f6f836a06ec841831b1e9d117622e8f649edb016416c86090a193ae6143828b1d713d962fa8a2b21e210da78fc6a121193c7630c85fb1daf46f413a82590fee095a769c1911fed3b3602182529d971c0c8524ec98dea42ba75cceb921493aee38190829d731c1c8414773807a10dc12284cd0ee509de30482768fa31bec857475f8e9e1d3488b8681048a28ac130826307ae0c6414e83fb0ebe1f441a8448780a6407a241c4830a96121a26bc61300c20b6c24684d69ab30bac30e91108ff30bac6ac44e38ff21f8a1b8c40906e100ce27180329d6703d40c481569c5b017c7164d5d8c3e448a161c3990835025e1618641012d356e200841c9aaf016c41f82df242530961858330956f080c27d8ab68557173c3324097812e0aaa5ecc61b21852f5e78c87e2972b17b40488037056e029c88184348ed70b6402c8091006e11c4068876b21ee10d42df8bf0954f154427449c9a1ba45124dbc61510a921660f581ed02b11fee2bf863a89670edc0fe444d80ba451a148c059218d09de3aa86a1096508ae0a8873a818b113406290230456019c13b8eb910b20a047658ecd1d76063c81342778456019c0628d5b00061134062902304560a4413b4125824a041a3f1c03722a509de03387e3011a00fc13b47e39ede181c02d848f087e1fec3f182811e3e3d9c3508b948457408c062844d04562724318828d1d923ae476683411d963aec0c78413136e485c4de49c980060314226902304562a9c31842918006123c14889c8955317c421b4aa7851a123c7b28aa7051a3ffc85e818f13912a9e02d912920324022548ca911552052c5ec4a91829e05345484291984a053c0a68bd720422a9a115c22b05223b224e6d21f04c50a467698ecb00061a84304844d1d72017481180c505223c8441c86812286465c0a7844085233ae40018ed31d961a84304805d139a13dc7688535184e2604790815510721a04131422b800611348118ed7018a08ac6ae90211d6508ae81180c5089a000c24780031dae015c7d18203139208ac1088c27080a3ea2115c2911552053c8ac8a91200a3ff41cb86070d422a6421f822b1aad3b5e2478f649dab273c61389809d67264c585814d14d935764c98b0b029e2bca6adc28510b321640464009801203424cac18f13292fc616c8d5c9043185c31740c5a04603140e390ed01163aec7668ecb0ffb104c2118af88a530f9c85844d1880a0842062c0c5089a3ae476884f72046000c75d85a90b7630ca062c0c52046113400185291f4e2084268848f17e21ff47d5902d040613ec5544bf19d663092410c003091e20843fe8fab04062a9a410cf531ed22fc47b34529889a408c29447fd9e3a000a294c003091e44e4001848f1e3a3d92062d0230306113400180c521da3ae47698ed10c0e13dc02f84410ffa20846ad852909a61bbc3838ed51dae44347664f1f9eda3da43838f6e9d673db427a8f70818b408c2268f1f038243b475c8eb31da63b24768860900c213dc06284409ecb3d9402c91291ecd3c7e8768f1f1d9943b681180030116123c58350218812084280cc34122b12e16186810696d72e140aa8b6aa02f185c90a4fa780ce18644164f6b8622041a004d19f00113a0e8e8844084ef3a0c7b78607091e016c01b827722a53c7624784f718493c663f187f09ab716a475d4c278b3a084a4d1c73f0f5511362268859807e03b242ac5f70c591fe68768f2089674554790444d80ca000c42a84b30ff202348d481bb202e3b347d385a9089a123c2dd8c268ff30a1414690091ffe3b3402c848f088a44a2259c06510aa000c259808d235206ec0da8d5b202e3b3480c8f1d00b6181c247843f018b1fe487b80c48967019400188552046022c25988590502123c76648598006123c7658ed30d42)) (q (ReplayFast.packedGroup 6 0x1244027831d208e014c06086711b9a374412c80471d5e17a421b87e3021a12ec00387de9317262c84147f98ff21da63b48f4e8ff340b476447dfa1ee014c11a80310bd21cec21b843508ca15bc24d87458e8a1f7a3cac6150f290c7603587f8809f07ac0678e731de6013c01880770e9a1a0418e90470c26430a863c5d70d91430e8ef906ca04f011c12b49b1a35601da465c04913610c7681390a5063a420c1418630863b033c739898b204e429446590351de6124430e831c8ee717d43b950bd8b3e42da465d027214a232c24846ab8d560c5218ec0cf1ce600bc02780730e9e445c18e48cb8bf609fc8a247db808a1f6a066c2030199043687b80cf1ce600ac13b876304aa0ab405185e9086e045408688cb0e7509de2f1860104ed42b6036835d237940b60248601065e0962813c607019e39cc22b906d1de6013c810c031203f01dc8d5883d20331a7c79050058bd616a27ffc0990e453e9e3de83009f47181c22b802f0bd61dc27b7d1ab107a3c827b2c03100f13b562488707213619f42728ed38bae171c3644dd380562c1602780768923124458291ab107a3b52582c0cf1ce6015476980cf1ce6374c5824f1d805601da248c491214a42b4346906c9dab3b4c8568491214a181479040d381a601e23b8c77100ed3b4e0678e730922115c8524dd3892242940678e7308ae374a765c0cf00ee39ca3b4c0cf0ed239ca6e9d0ad0922429430280cf1ce6374c75cc031229d374e24c848d1de6038c8464dcf8ed201e25f8c5e9161912460678e7308961242582c07700563aba248d0ad0c16033c739805520da37346e88031229e01dc2488495091a1d3c3a690f7222e1a048a1881f0882411c58290350bea16a4586c437086a15bc25d847710061f7a582c6190bf609fc31749b1851217ec1948258863b20d4857831d13612b662258076947b17d421a480d8c1a00ac40649b18be609124ccc7f50eae01da4cac0cf1ce6262e0d28ff6905b15fc87c480d85c61ff603b916104c11f46305848d229d1e562fd862e8ed306647fb4277a29242ba0f5c0cf089639ca069c18d1fed033e13b803f019e07ac84181c701a6181c30990a5208e0a34241c0670119034e13b803f019e07ac84181c720da120c852828d01ce038404691a9211a3bcc7fb80671f3a123c10180d3208d120e13b906d0bd2120c0338063208e3bcc3aa868110721294073908c8b4720e4132448384ee00fc06781eb2106071c836808d0502039c0709047211a3bcc227829084ef09dc0f590830502411c83684831f3a017414690a50c120a1c81a8eaf006a0acc40287990d02477c7799117107617a42d1427789063e74757906d04ee42340728ef31fee0244101876900ce411c3b5c613109d1da613b908d019e07ac84181c71fee039477984831f3a3abc836815b011a3d3c02180f7206909de8368eaf09063e7401b847104ee3bcc04880570ed2019c8238445091e1daa3b4c4831f3a3abc06781eb2106071c836815b011a3d3c02180f5206a08cc15987350ec2029a13bc0cf03d6420c0e384831f3a018c0ad808d1fee3d3c021818504ee40d2241ceaf019e1da401b806503d6420c836815b23523d3c021903505960acc2fa85a90f3a1d94241908d01ca3bcc7fb809103ca028a241c49d08e2120c569476983d6420c8368287051a0a0481a90a5208e17ac30485a90f32445c340883b0eaa3bcc2d1c0e5211a1296350844f0c4d07ae0f580cf06f241b425285a3007e03848d48ef3184e3fdc2118f9d0826080c53545a39d5e1da4846848308e2111458244a58ed24234765906d05160a140459035208e129477980e11d5e0b2c7fb82b30826120c13b847116860e141c58b33167e100485944a58ed242343ca906d00b20b647fb84130b4614320f5c769211a033c765879520da1294779848f03d60a1404590470a6a01648ef84f3136107ae0f58ff6866f11c458241eb9d961da484680cf094a3bcc247879506f241b46e98dcf01da00fc8d48f9d132a080c03f81c301a63d3c82381eb0c3220b481a91a706360cdc53344a581c23abc0318769211a033c765906d094a0a2c04590350a6e0acc01a84cd088a3d92252ceaf0ed24234067906d063e1f4481a82cb05662b4456a84a515b11f467fb8eaf1e9e07947658379019e374c6e7804303d617ec1b2825904ae411c7ce837307d60d040fb8a048ed31f44856906d0ed2411c3ca80e701ca3abc779809100b21f5e24c8bf08fa341b43b490471d961e5430a86310c520a2c07380e50bc640d47578ef30b5201643db91de8ed33b2c14286190ed11e563ca860721491e563018613208e0a143b4d1a70df242ba2d4c035056628aa2d1c6a320d9116601d831b04890d96021828b23510b7602e834104c50b56300825883db18648d341598176120a067c0cf02b1065e16c8adc819f426c22380cf206a065c14580430bf609641f5906d03da3bcc03180e1011a3fdc16683bf21b20b54841841315f10b567578ff7032e0fac067903521360ca40dd8f4f03ee3e7428581e509ee28f20f6cdcf1ba6033c81a81eb208e065c14580430bf609641f5906d05b207b484680e721aa2b72118c065037602320f6cdcf1ba6033c81a81eb208e0a2c2fd909b20da123c7fb85a9101a1a4c3168615215907ae145804300ce3c720cbc0cf206a426c75c80cf206a) (ReplayFast.packedGroup 6 0xe7459048738c9e297a42ecc3d189e10ac63547a3896e1e8c2bf83e90e3a43e42fe86690bae1b2442cc76f109b317c405cc3d087631ba401c40308411fe626e85628f4712dc3d18c4e8f7f160429447a38f4631e23d9c4e90aa216da3d1cc5f16ca2f141ef864f0aea118c24e87a30d661c6442e880308ee028453047a387be193c2ba849d0b020f9c0fe809f08ee200c42e86b30e311dbe2cd876e8f43037480a47958a5e1e162bd85b68ee70e8c211476f8a5616da3b4c78f04191d263a4880a8ec7200c3c1475f808602323adc423072e2c8239ecee91fca080c7c8462d88d2158a2e1c0b703f916ae3bf87788953175c3324491880211961c887848697012412942c383d6108a14fca7b014227e2116c26705d907ae1cb863083cf17ec12a41b98b0243ca0abc58103f9034e20082c280bf0154030805f1bfd033e2fa85a8809f06d48c14007800e055c0278613208e0a0c83681e70921013e2d581eb03721d6c027829f02ae001c06080cf1ce637346e8822d1f3a41b418a84910506411c06982330e9e1d3488b8681228628ac915843f08820ac4157834b068e054c3b7873b08ca1cf2248c04f019e39cc14f81eb0eb616ac0dc8f9d20da0c5475780950482001c2489083051e064c03582eb00f2037c3a8820101c61e5c8468ff7082616b4117422da0da079e248804f09521d34340862d0e9e445c87b822d1e9e03f403485ab03d606e4120875b053e001c0678e73062a3abc04a804501be1dcc0db816503cd12a60f5875b0b8508b60dc875b053e055c00380cf1ce637346e881eb045a420c14190470c2612a42d5875f1b9d16ae24881570c2a47d2254c49102ae07ac3ad829f0c2a033c739818700f21d34340862d071f19f42e38628845b07ac0dc82410eb61244027829f000e033c739831b033e01e43a987d9045a1054836422d86f20e3c19e81e788220a3a0dcc0cf1ce6112c0ab8007206a0a2484180cf1ce606e47a7819f009e09fc823861320da1d6c14f8dcd1ba23b2c426874d0ea20b4416982d70d02450c3cb87bd2456203c39c8441067a0cfc7ce84f30f2a08047fb8413045a08bc0f281e71d5e1dbc3d882bf01c60c14254908c8373013c0ab800704fe411c309906d0512420c3ad829f019e39cc2258ecb0e9a1d4434091430f2e18b4915880f08820cf47ce84f30f2a01a44ca80fd02fa08040dc8ff72136104c2d5822e8eb7033c0188e728df701a485c462d853e013c24882d105d6411c2f3c61304c1170e14f8eca8b4f453422043158f3616a214fc0cf00aa39ca0abc0cf1ce601540ab422b81fe0c520abc0cf1ce600c40678e73214a115c30385e7206a001c02784911d961d3c3a687510d02450c90787bd088218b42e181471c5a426c14f9151208e01ac175827b082241b4841833d0dfa42bc300815703923fdc024832f0826096c15682fe82af013c11582011d66055c7a780f3076108ae43980df12fe023c115441180d635621d8c4e50f410a7e2f39035214a001c7fb829f208e09ec75d429fa14a181c0678e7308ae3b2c3a691430882170c27c86810c5a10fc2ca91ab107a1d443cb804f018212443388dcd1ba208d491583fb068e05540a9873508ca0a7c836809310b21da2049c46501261d6c40585450762126c2d38411045d170e7fb804f214a181c0678e7308ae3b2c3a69143088213cc7ce86810df6411c915833d22a20b443ca820100d21d443cb91ab107a18b43b190830b863d3c83687a31d5e033c739860708ae013c071908d0d423c823d1c1e50ed11e5603487bf03011da60678e73214a115c303822d05f63c823b1c0cf000e0de414b46fb809e01a42f39035019e39cc85284571d961d3434086072286110431687530fb21d443cb874f0ec6001c2488d5905d609ec83690830df63d3c3b4801d02da037a3b4c5e7206a033c73990a508ae1bf48578601067a013c03482391fee104c1c783170ed23abc023809501be009c0b2887a8ed3104c0f2822d0402037c006808f0f46096a37dc5e7206a4294003827b21061bf48578491009e0bac30e832f1da918b627985e7206a001c0678e730c5a1bec7ce876904f6262a3b4c0cf000e411c14b922b067a170c3b446fb800e033c7398193029e420c915827b208d18b6027806b00d2411c7ce814f2455179e85285e71d5e033c739805508ae41b4017879b2009179e0678e7300aa4294027906d01c63c7c7d1448985ca1ecc3b74007800e40d42488795214a185424485f30bcd12262488795214a41b4027831d208e184c0678e7300a607ac0039035005e18b484680770e9a1a0413082d305ae450c220922b0e9e445c8a78489046a03046e68dd122b609142d482b105ee0c1c3e083b115f21f4c3ad84230e6a0de40a983508c5b124430a862d0bc61bea3cac007206a17ac3ca86fb21191e560f5869d161d1bee0f580cf1ce6001c81a802f0922013c18e904700a601dc071874f20da3abc88b85a8800f12440678e73000e115c37d40078922001c37dc7952149179e8d390ae84ef1364554410d89e60cf44e64007819e39cc248804f063a411c02987f91d76001c7a7902d065242bc2f3803100f21d3c37d90f7213610dc0e286b51319001e75d87f90922013c18e90470c26033c7398053005a01e43a7874d22861ce4220800706563b22003c595019e39cc01690f704ee)))) (q (q (ReplayFast.packedGroup 6 0x37c0ef81e1232208ec3e18026a32b23940f081dd19a60b7c06f8cb6936346544d88cd0a32f15842a78484a32b0acc15b8d60a323464416f82d91af146462b085570a9e157467182db223124fe0f081dd01bd201e1dc83cb059a15842a78d8b100e330a47cc0df19cd0ca61dc83cb059a15842a783291b16330c4798807890a354c15c8475100d23ce6618d8b07720f2c166856103be153c0f0823911ce009c2428475127e11242258d8705163262473c1df03c223ca194c32907720f2c16691910ac2077c2a781e111ce0ad415b8cbf0472009c24288f90fc6331c8c4c445127d23e615b854f0ac2121466083cb078232041768cb711f20b6432789089903018430980e5190e00c4488c44b11ed23e666083cb07720f042a782ed196e0b6487c891091ef07840ee80df05a21ff2479c2570472172c01348e787720f2c166832903be07844739189004d239e34d88f8900f077c0f088f311ea009a3f1c46f08ea331a3e1c1dd11ee23d445a80cb08ea32da194c3b907960b348c881df03c20ca40138d770472358466880cf0f321a040f081dd0c2601843e1432987720f2c16691911aee334433881e103ba00dc30980610652358415985f514561f8c3cc43299aee018430980370b9607840ee825704b60ca46db828b1952112c03b874d0fc71a043e1d1df093709848ed8cf2865335dc0308613006e32041e581d303b60f0422485e9065246543f987ff086e10d43f1843f088215bc23684bb0b2a1f0c403849b01820b6417688990142239a8cac6130f5620f43aa84a519e603946d543298892188c6bb8061006e32a414b8329065601dc6868dc90e9e43dc13b519183be078411d80270b9646446688037232a358412b827d04fe32a46db845f203f0154303901ea32b0acc478c8f11b6e17d41598037118e0a146549175889645d2478c44911e146462a78561090a46448b751938d2e181c22480f91009464615a91898d3623ea8bac055062945be2e5916f056e11d447a516f83be076c65f85ed04ae09ec13e827f198a321c666803108be015434b86070c4e20ec41e90f7235610dc03c84cd0306067c09e8cb8a2d7334c66885e519863304030844905cd23960ef81e111ce239401349b1856a32fa431c1e103be181411d8001004e172c12b844904fa189c643883d006201544d84001808601246438cb908be218c31384d9107a335c8d586010002067c662827b22bd081e0a682068fd716141f787eaa2bf0cac12a515d814207c28adc7130c86158a8acc56d1399455e8758045220505ce0b78173004d455619782f48d7f1aec35f85e082eb10242cf81750429454e2e885c50d91059620481650421059e2cf8167042545262048171042139662258e58a28f18fc23451398976145426d51038b1a440a61cc3b7076630e2894c58d07ea1c727cec58d1f390bd6300825a85e30bd41df82f0a24f04ac425412987da04a20dcc1b92219448e05c90eaa21b43d45fc510387ea42c287ac731187943ce5fc90ed8e5230fa873c0b903f116d62cd852d0b69431e35986b5185d37461838dd0a1870e6421150b98d6e0c8a857c3e901a542961f490f883732be40dc509b9f2e080c776508d8a5e16ea841ce9b03ca3cba3b4c72f187504a609481f68e930ffc339859908c6032c3b442e581960b943a4849aa06b100c86c4ed58e3a43e43d1c5fd218e19a20dcd0350f462aac61e89d5044606e25a7c26904e20ea20dccc3b07ce160485881b9169e3b54836c725187d3b5638e88031daa30ac33f8b8101c619cc06582f91dc540d681a8aaaa08f0f8c40150359486086c4ea4fa18d9e3e82816c79105c91ed603682728f231e443da4ff786f2108a0f9c57510be07ca3b7c57b0edd3e8e1ce84228fd318042ff86388f9b02e487a454386461f143e687dd0fd2150c26d45758c9e15d438c4f9d87ea43e20fdc3f503f511de23184769e9f14cc78fc59b0b713bce2fe807a9dab16e42dd859b09ca14ca765c271230d3b2604280f08f471e8c5554ebb896e18b2759c39708353abe124830d066128fe1cf84228f471e8c51f8bf89ce712dc2be85b49bff02cc6ff4e2d84920cc26ffc0ab004d2906124828e947f08745208b0f044a087451f4a418e6229026e8c3fd0b2e0554367820d06a2373e3e9878c987309a461c4b0f87e22c3a6e6cbf50e4a2fda6acc4c3020d30e606d82ec97e7166c2db48198f0e2062587c5810b8528fe51f90eb0e5230e23d1c7a315f3108c1d18b1295530f944014a99816e43aa51fc0b7147d297e3a385ba93df166c29685b69303118c24d44a98b9212a24bfc6b10d662e8a42cc06301bd1e8e4ea81830442086c111897f0f451d7e143875e8f471e8c42c858117e525fe61d8a43016e06e242ec4010841216642c85c30f4521661f283f10f4727bc3d18227043a26023d1c9bd04362a623d0c3e91005102e20587a08e8f1e8c635874710b11e8e26684b710b91d6e89d86c88e8f1d1c2bf8c788e8f1e8c1f2875b14be15942bd8581084610841bc83bf12fe2f145308bed18d60c1c1ed86b7022a0c8c3e687c90e8e216c0f98719013e191c1664a5f92fe1e8c1f285c30e2a45ec5e28a61187a317c564843b18de166c3b785b718d619bc29686b3022a04fc4f1821b1e291da63b4849a939b043c0f74995a1ce0c8a4c5c13721611e8e3d1897f8846) (q (ReplayFast.packedGroup 6 0x240e144863091f3442c33348f7964e2df417e8b7290931edc40f48258002402c00085a700ea3334652802b1092357c06785f50f3e46ac22583151ba6014c67788251ae523ce0249154909317fc42488f183ba218e0dc8d409093112c89f8ca48b4f1124431807501e2169c015901e8b4f0004323803111e2334c424860700aa169a478c0750d1a23c2424c031093a01543038c7b03a6453c03b85950e9e212487b8cb709262fc2478c60700aa00c43f1c7e31e41218e0ee81b9191d211e03082e6901b024424c8d568f87015422047718c7a45923b3d163235d1d8612882c680eb01d46c387538892001239ac1df03c217748c241ab88e24622085c1ab00f101d608581ed00e90ca63a6807683db077c0f092008217330c1e583c100ea185430c8d8d1ace0bbc0858c99010e18c2085c06103c20774225880d11f101d68898000800b07740dc8d38800300046618d8b065217b423a81ed0572354c0218c99089601246808043193200a421a87f10fea1d943ab873500ea001408580a48e6b012468080431932066469c41ed8a9e158424280011986362c23a832907720f2c16681ed008632642258b4a83db153c2b084850002330c6c58475065200a41dc83cb059a07b464c8d5308ea17b4121879f0fe6112c21a41ed83b628440208d010217079469c400186520ee41e582cd0ac2153c0008cd1090a07b465480431362042c67980e51b56126e23884451695042e0218d610bea08cc0208d0d0052076c048805b1a8a079405180850ec21d9c4b987350f3e042c123426583ba09560dc8d4483db00041dc83cb059a0ca4668802903da358402482551b6e099422f81e103ba015430380772356037c47b883d1aee05741758dc484cb00041dc83cb059a0ca40148cd103da358402482551b6e117c2f48cf31ba646ac41e860704c9095622581ed1ac217ec68683390e9e1d343a990f70d021f6413b8dc900aa126c6bb827f0c3209548af91bd062e367419e819f23e5126e0f081dd0c26208c24d433980aa01da0f6c0cf0f3e46ac02a8ad880e701440c3807282730244053400182720ee41e582cd0652000419c81ed056e15842a78475090a077453b81db14220ee41e08c8f043a10845a1433983da153c2b087c2860311246a041ed8052321c0218041136232fc1808ccd108e32e465f83b90a9e0f1c2ae8cd7067213bc0f643018bda464a09cc13900020ca40148301196e1dc46668615089600a43b88ccd00aa01dc3a7874d21ee445c340886311e209fc660861323bd218e65f85ef10c523c60148049197209dc8d38cd6860300a41808cc708a22122431c9b1145632fa424c05503c2077406f82eb1982184c47b4301927e0bac6408cc082730004194802902720154180877119de24fc1758d730c2624423b8c0550d2e179422b86070ee10c062258300827304e42f78329005245d209cc0010c2a0ca409c85fb0c5104e615b83b907960b342a788470c72359423a80710ac2153c2428b550d661ac40258b3302722d42423c5f9227d20960f081dd05d6037a403c07101d10c0623a8b9483db13641908b3480030f2c00082d106520ee416681ed005220943438807190e010c4d88cbf0bda0c045158843a22e1eea403c687100d20962b0854f19a632b43e1c2b7090a1f0a0f6c00105a20ca401481ed136220942f78a2b0f3a1ef4180868722ea334a0f6c3cb07820004177832907720b342b0854f090a0124168802900aa210c22581ec900f0adc40341ed8d0e01dc3a7875121ee1ef418082b7197217b413b8cd710c6333413f81ec9087334c15b847515a6093c133827b16662cfc1bf8d9e904b26c465f8d630d0e201e18087bb108620923f1c77500ed0006000867783c2077406f80e88ca7014c40f400187720f2c1668329000219dc4d88847197e17bc3438637005228ac3ce88450f7a194c3f180e5100e32da423c54f0ac20ca424283b907960b3400089b10f85201e16f83008f8711d40438ad28cef26c46b1867719a615842a7848508ea2b4a33bc5ef19a6090c3cf87f319a600a42b081db0a9e121423a8a11086a10e42258cad0082022468781111335000619483b907960b342b081db0a9e0124242800119a6343c23a82b7142207946a340018a9e1584242832900860ee41e582cd0c6e1a1c3e18807190e17b433b8cc104ea180c30c80011999201e15b847516ad1f0e02480430052093c3e182b703b611d42f6882516522844599884705b61fcc21a8439022a33f4645827f08be34223e1c6870c6e010c64385ed0cee330413f8ccd0c0a000233bc1e103ba0b6c306805304c21e9c424867701be126465b432987720f2c166856103be0f042a781e10652201c11c824111ce23cc01384850f8623c415b916f19a633048b582ef05b633341458c870896241a478c54f0ac212141e581db078233446e288f105de35dc16d890901422262478c60b006e09f413f8ca91b6e112c02a80770d1a3dba3e1c3b907960b3440381e103be08e401385cb04b6239c0ed83c103ba22d444b87c31a8a42cc10e88ec8f870ee41e582cd0a9e15840f081df100e121411c802711e6090419483c122de0bbc3e1480786520ee41e582cd03be0f040f08807232e26c447882ef0476240c01348f19362077c0f088e5232a1f0c6e28d6105b635dc11d88f1004d1f0e47281e103ba) (ReplayFast.packedGroup 6 0x17bc12187990f3a1a04422826105a219f4242863508ea108432b8b530e562d0a2d3c6310639126e64a8c99195a1a1c19b41ab863a01d40b58c8900d632540348c9907960f042fb849b195a0bbc16d90e30355126e805831c866f0b6c4d0881e863b32940ee824d964e323a0d5cc8d192a155c1e083c70aba32cc1bb850f09f60d345b6416b818203a203ac0010b4e06ac0b5807507960ee40ed83c103ba0cdc18e82c7049a092c124865f047209f4145828703da1cd42f0841b0fae126c18047d783ba06e448c89311a76022c1c3887a863b0cdc00085a7035605ac03a81df03c20c7411c85ff008609f4145825b004e07b43eb83cb0782039466f82ed21660c0469a82d911ed1f5e1e581db0782077424dc0e5096e0bb433a9191121e226410f88b6863b00042d381ab02d601d40ee831d093606e443682b301ca3384048844900b6357c142900b1aa2358c30987d690db077c0ed81e103ba021c438449b80ea169c0d58337063a11ac01b8d330566033c3ce87650272126a42ac03d0bea22cc067449b81ca337a18eccbd0b4e06ac0ee81b90936039465b800102d601d41dc83c1010e07b433a8cd3063a0b7c1468499198a106c2098b748937169c0d5816b07960f0407282ed050a0c7219bc5a702d6021c19b445b8892116a19bc1df03c20cdc2e585cd004d0cde00085a702d60f2c0ef83b903c2126c01385d9066e0a2c59f433790aa07840ef849b004e00042d381ab02d601d41dc83c110da01ec44b828104fa107419b82b31abe3554224841512610cde19b88ec912f0f2c0ed83c105de03948c8889911ca0284484486d83c2077c24d802703da00042d381ab02d601d41e583b9058e09f444b83cb078221b46b983cb07820bbc6dd80e505b633bc24c890c912f0f2c1e0889705de03948c88449120d225e0f683cb078221b607282ed0ce921560f081df0936009c2ec80010b4e05ac1e583b903ba19a4163828b199a112449f449b80020f2c1dc82390bb62cfa18ec449199905ae0b5831d0892234a18ec16b03ba2c9c1dc83cb0b4e0c7402182c70c6201d424d8cbd05660c04568449b808634ca18ec1e103be009c44b816b82d618c4666807507960ee411c8011058e357c15988c682d705ac18e445b888e36c20b5c631199a169c0d580e519de00041e581df078207840ee8d4108b60794684804103da009c33a88b105da080c10d91bd1a4a21b40b5804e88b718c466685a700ea0f2c0ef83b903b60784449802700860b1c6af82b313fd0c763188ccd0b4e01d418e849b0c6236ec03a83cb07820bcc67782df08b5126e0d580e50b4d116e3188dbb199a06ac2d3807507960ee4072827519de07b424c8043058e357c1598b2a863b36ec1e583c11ae60bbc16d81df03b6078450088c9004e01046a081e51a1106ae2d380010356126c18e845b1b4e0a144db445b8b4e06ac11d81df03c2116c42a8043004e225e22488d490ab0c7403a849b08b6169c000863d0ac2153c24083cb077215741638855118e2b4c0208ad1085619a456b85fd09dd116e2d381ab0476000424d863d0ac2153c24083cb03be0ee40f0827d058e021c01385cb0cd10c762d381ab00ea116c18e828504fa225c6af8471006e0acc2fa8a2b088a22ce8788434912f1a8445940f9a00a17ac07c431d83560c7424d445b8356126c22d831d863a03b222dc5a7035607741428ccd08b624fa24dc5610b4e06ac2a7823b0902126c1dc83cb04fa0b1c0008087112d19de80284b19f4e1e7224dc6770936369c0ee8449037234fa24dc5a7035608ec00081df03b607840ee849b0bfe010c12c81ed004e46f424884b108e2266c65e889f1176087449944b18ac2153c24088d8893701d42d3867709620f2c1dc82c70ac2153c2408ad50936266a44bc1df03c2009c2e585d90cd112c615688970962215244bc04311cd12c6258845b199a0acc6af44b18962266c58344b1856611c46af8d6317ae12c242accc70566000a33bc1ab0c32169c142885500010cde20c84151a750b3e31e91e28357225c2d380750796077c1e081e1116a0cdc17681ab198232dc24782d915be242c043802683570f2c19b8561077206ac163889700ea153c222848108e219dc6a882cf19c2184c247809105b2486219bc8b507720f2c0d582c7112e169c03a80010ac2153c5948481088a23bc043833691df077c0f0802703ba06e447782b31a6520961e583c110492ca666091410c2601840f081dd088a135c669922f199a1a8479088390d02476c13048b587720f2c0d582c7000215842a785cb0bb2120433448b38c0e138e22784e28357225c2b0854f0902169c0ee81ab088a24fa0d5c1e103be08e402181ab004d225e2d3800103be076c1e081e103ba34fc44b82390bfe010c01388b304b2224c458821b043a21b486c88d0916707745944897998e169c03a83cb03be0ee40ed81e103ba0b1c00182b31696231c438c08b1166009c45a8897043621c2459c1db03ba22cc44a821b10dd231e0ef81e1118a231c0134b4b83b601040438d0503ca27fa59fc2c70cd12ca61458da7164f11240dc4ad9843a0bfa4d8c3a1051d266e2468cd289631a4c24684b0927f06e465e491180ee458440f467785662d2a2d3c5a70cee329422588f0901b33046bc880d19c52096177893e8cef209400085f707960f0433b91ef05dd))) (q (q (ReplayFast.packedGroup 6 0x912041c06901bd01ae1d1828e800b02ec3324001800a0774035824d00d6077443d8001010611240dc8d3f02a6123c4598cde82a7077c0f089411286009a041c06b0002018c0ee808319d6113c0a9408380d60f0403383cb00c60bb40ee844901020c72000c06b00020f2c1e080e700ea019c03182ed02d6020c3a9416b80c6077422481538372337a041c06701060c0469a8081032d020e0ee8b2680d700040028d87194a01ac0738d4100ea3334033806300ca35cc6778d250c260244101884e80d700040ee88b710c500ae030882a800300042fb91ef000217dc89f80010106002c00285f700d6013401580810c6100ae002800103b607840b58cad192a207c01587a508fa445c05f82ad058a3244049c03d0bea28aa041c005000217dc0358075010600fc22c802a810700042fb808280d70f2c1e082ef1932359c39b806b00ea00fc041c1ed0c5101ae0308d8d03ba018c0328ce70c1a346424c82e30f562a0c56f87ff0106110c0a689a4805732846568c95088a135a002c44b0062015412e800103b60784386849d000a11f407180bf055a0b1403b874d22861e6c3024005893a1c3402a800504ba00ac000809305a601ac03b874d228618140a981ab048620fc6d6415380aa01dc3a790f703b607842df82ad017e11ac51e406b80020b4c11d809f00aa077c0f081dd00d61cd401380df00ee1d348a181d304aa453c21e860b09e6054a0e9c05500ee1d348a1874f21ee074c6d68c7f0006182c51e85f5229e1104231849516190b4e13f88b484ab0774246825482a7351c0ef83b903ba054c6eb91af1a560cec0c08d9f22da099c20988d082a7186436a4093813e01540e98737090a0304412806900ee453c3a7874d0ea21a048a187970e16126c220848d0916320c6bc8d2b046a179c915818d09f20b5c169834702a60554049873a890b1cdc8a781ab048612146b6449d8056185424e47378c16184c6bc470d800200ac80581dd0372015403b874d0d0200142fb870d23de20348c885e68e1b015403b874d0d0201d4035870b9a8e207c69a40058896001212ec44b04ba001232fc60b118d16fe3a7874d222e450c21f85bf0c1628ac6b1425d8056097430c849da226000212ec25d000200ac805800b089600a46bc88250c16231c671425d800200ac225845920160974014800b104a121467584d719e91216029825d00ee1d343409143150e126a22cc00b00ea17dc23e91130b9e02cc33443c78bea1162015c44b005623c219cc113048900ae0158001078e18f424e80310672015403b874f21ee121423588c8890b015403b874f21ee000404f81db03c202fc16284848673011c04f865f0e9e0ce232fd0f7090b17a40e980550c0e01dc8a7874d2356450c41e8441090a1c2c3868c7d04661cda24ec00100aa00c403b874f21ee445c24e887108d611f489e8d82893b000415682c5100a354a1e3c02b078e00c404f81d300aa181c8a780770e9e1d348d590f7228620f4220815d190612162ca86070bd2129421a846316190f1e0158d8d0c0e121401883c6890b3ae4071848484ab06e46a3402b80ea0134403806b04aa112c24e8d67198200ac03b91ab107a22ea24ec075100e01ac12a844b0cbe00c43048075009a01dc3a691ab0d0220f48a8849d229e19cc790449d80ea013430480770e9a1a0413191430e9e01a4060807103a634ac641914f0882165427c815301e212743ef465f80ea01346c38ccd1ae636ec015891084ab112c03a804d100e01ac03480010c7a197c12a87e311aa036c13247e38c0e03040158077229e1d3c3a691ab0d02450c41e87e31a2a46948a847e38c0e11042ca849d000218f433881d3235e13e43f1915124560b440a98265190a1f7a3f1d0191acd09566668d731a4a00ac309881700ee37043a6825504c9197e000863d00ea201c034806b11b2197c3f18d731a4a205c1328dc08fc7201c46c865f000218f433a826500ea201c034806b009a23543f1802b00ee1d348a188e50d4235b469188171b5d239668c91af1b29236622884571b4d1f8e46a802b0fc6112c6b98d25102e37023f1c60308ae1f8a46acccd1976330466d8457102d23262f484349047184c411460599c220fc6b143c7878e339c6c38d8d0c0a231e24c914e8c1b183440f826105c6339a45dcd7302ba35e2406c80d1acd22d602388b4916f11146d348b58bfe0b1412b48b381c201d244cc499156d225e171849916d62a0a43dc00b007e01d2438c3b90a9e19ac33485fd0e39099630d867c84ab0b4434082608003077412a8001089632a2000c00100c6019c0328cf31aee184c69482651b5635dc43880e719a121c66a282030122213c6c5400184ca36ac0008ca903ba112c12a400181ce0002436c045017d1e6e2fa803d0f3628aa132c44504c91f5e3eb8a9d043626fa3ebc227043a260a32fc0db00e9195e00580de8c6b3c6421a45e58bca189a2d3c06b01bd126e6c18dad103e35b2242c48d1b050f1e22b8d86863b2c1c56e80cb14d9090e24781ab8ac2155c2a7855d19d6123488c416b80ea05ac644806b192a01a4646831d0b4e090c1448c9d0682321c64c81ab19520adc1dc83cb059a0f1c1e0836d01b62c945a082fb08362cea121c075193205ac644806b063a0ee41e581ab059a01346548c87056e126c30a8c950c2615841e0854f1922) (ReplayFast.packedGroup 6 0x3336168868282bb05746e34ccb8c0e406241fcd6b0de235fa31ad1430d021d5441f8d7a896b112c653446f88de17b431a84b48f6f184c02c87b7012533261f4871c998f17242654a2b856a28aa182c2b5060a024a662ca2b060b210c1824cc387ce07da660c6150c3a0a4a65fc111121e2342355c0cb0d5532f610a81b89977167420282149973052c89a837d122132de01885ed086d091e01c85f3048d32ce0c791f0936f0cac4db47a78062181c8d68f2089e3019402084f08273016409c87650f4d32b619e922a9953018419b4077805e01da652c05300ed32863099168993b112c7274c99881619f2622c7171c651cde1f3873696b72d6c3278c44934b005c4d244eb8af614ac27548e78b2e239a0fac05503e902be0ed80ae841b0ff41064459873611620a9c03902a532561f2917a8b7f0f642df4c918796000432383b90599323e2bf8ed4991b2df476c8eeb05b63b725becb9516fa40e2645c015001602fa644c5930b222b0a643c44b1c7d148e20683ce8a0f149429189d486d70dac2834c85889611247314c838892390a640c3ef0c7131fe080813c98cb08e46324c7d8b1a18e2092c4c3024931ee1ea81f098cb08f41644c478c8e0002619c2b505663a8a60bcf7f20f60d3481e4bf18d9e3e525f2c23917c902d605a8026824b0c3409247f98b9a176c33644e189c21fe25f2c23b051d1cd60208735011929a6535838314d11e263c4820897af263c1c18990977f0c3408e81068e17435c38583ce976f0b7c16c8fb8972b0b7c16c904096fb0b8c82f49b1849226c212ac0b904a92dd62b585690ace311a306c0150c1908161ff81d7040908362cb815504192dce2ee85cb0d912dae74f81e51e712d5e8948ef31f392c3653c821b13392b562c286bd0e391c3635a8ad4869f14740a6891105ad0b864f08ac504362972102d0b50f9e1f7410282e1069d093e127870c8cab0ff432a446183c2458423049cd8c021b124cdc99b161a2efa4cdc6b316ad1cde2c381fc849f266c39b40898742093c044828e8c0b0ff44e6427384e6181403681c8817b162c09380bc88b3058422c4b578d622eda05ec0bd03f126564ca8b4a8fa7131c08383c90ac519563c687d30ca92d561fe8be896a70f9c8bd4655860e0df432a4b4b87b61c625a0c7c706452cfe006801d02812cee33f862096570fcc1e74b29820a158a593c6891f852c96163863d0bfe199256ac3d915aa27fa1a8c37d06a12c3635a8c64960f43bc2434add84ce101c8724ad78baa176c33c424d87e6093256ac115137d1a9e35386d695a710047594ad18d6a0c8a560c6a722a61b5a4d1c06113461512487c90f0f0111661888458956f0e5c21148f98bfa23e2549c2c7150717fc5414a8786220f3a541c04304b128f62fd82ca9403045485c49ff87b215cc08a81ee93bb010409d49cd82aa165c1a88dcf041126fe877832291cb15e41f088e504b926e616682c9136f011c16a42bb87a60aea4d2c00b027926861f786c10b0a18e24c2c98500860cc2232c40708c9266e0a7814b1581262e826900905723a5a4c2c3311212095a4c1c5ff0ccd09ae13582f09287173c333417182e205b40134941927e01b4176493f85e60bb430e91bc926713042774919898e158a488c78d121f1dec0d6490b9212409c19849098662180419a46ab853a1aaa483c109220523de020813c91e301a40bb48ef8fb6305a476c3fb17d11aae33986aa91cf1b3c25d851302aa13f2472c78710c5236626385088b57011409e431d8d9e12ec2cb831c836716ac0d948d18ae6234246ad103065a44a2468c11103dd231e0b48eca9177044489c48b78ba6176433c487190e21e32459c3e1218121ee185836c90e31dec0d8486390c21c6242fc21500d242da416cfb51d7e0b8c7e3482b80ca05da412c3c5058d203630b86d6900f1f3c3be480580ca05f23f1c2f305da187432cc0672379145628a90c48cab052c1a845c18cb2170432a47df8c2a17823edc73118e91e6e2a485088f2f08fc385475d90be09720afc16302bd1d4e0908133004d1d462e291808e6f27740aa89848e6b0474013470d93722f940a68a928e170c3401346ab8e3e0ffc816460d803a05f2302c06704e5122e2c3848a893b0fb424e45e7854e08b21b8c30b06e117961f690b083eb11240fa45c38c121792085c0530215117601e845c894b181c25240af801a02ba0a9c5f302a516fe1149158840f165c1034073805a01ca243c3d913991186230848683b300ec8db405980b2477a07dc1d901f50c2611b83088aeb08dc3ae448f87ba123a12ec3e104b915c601e8a3c8a8b01842f34277807609da027c065009d0f7e1ef857489f30fc42e1449d8b0e262a24dc5051ab90c9e2029014848717fc12140ff864e03fa24ac3e91059123e2bb915c891742c40fe8095026912162b8811107c207ba22cc267230d04a605b8128887b02e48934347999633242b1431da2620822180c3bf07660b2216bc597029a0822116c40704590b4e231856f0a8909762bc81f084ab162c0fe424d8cc61c82121c047058a096a0fac0310bd2181c0fa80790e9e1d3487b9143086e144c3e141f58c0e00c42f485210a3a3a0c21b41ed808a07d488f87da81ff03fc35541e180a645420e9c03d0bea10da0d5c06501fa06d40be41978a4e149428e8c3282d717f48dc41538642)) (q (ReplayFast.packedGroup 6 0x41c0dd8161121224fc2f082730892111c6d98d85068e33b46b88615172a00dc0488263846a268a12fc447088a36920f0c02b079a0eec12982590bfe0b320aed1a9063e041a03ec31f038e0cd2015c15d005601f413f8ca704f61c0c64f415d80fa09fc01581e1096a01f413f81e10e261c440ae86030c1e182c6e18dbd0dae099c341415d80fa09fc13d81e11b36015412f86011b7e1b9c37f80311b8636cc0ae84f30a0a1f0c8ea8d2684bf01f413f827b03c2366c02a87110aaa156c018825f1b7e1b9c6e1815d09e61f0c400875700f2214428281931a4d097e018807d04fe09ec6cd87130e221c3c4e686c304920cbc2668d0b033e01e43a790f7196e10cc6dc846b0cd9078622b860700aa01f413d81e1204236020f0c6f500fa07d40f08db504be064c69786f11bb614140ae425f9b26115c02a869f0f4d078602a807d0e221c3c30081e1065e097c21f874f21ee1b0c266829684bf07d40cf81931a0e33ec24d86f11a210786388870f13990576388810d8c3e1b5203ec07d04be04342e186f51af90436015810d04be057437a8cb082bb170c03e410d80fa170c12f81e10d0220e422b807d0a1a098c3d591ab00a63c74389870f0bd204343718cd908be372a086c25f03c21a0441c845700a601f428682e704c61eac8d58f1d0ffe3284279810d091a1b6430d839302ba090c66a448d8e261c3c0038cdd08bf0b144c1410d8e2619e40868dd8852f17a422f86a483c3097c22b807d0e221c3c14b807d04be14340f0883d235612320f0c5e900a6207c30481e105a2189c31a803103c20bec652874f21ee184435246358cfe3752308c70f0d6a1ac460e839d178d170e388870f052d1436388870f0dea0a5c6c942dd8c4e1dd4652429786562732131c6970b85097e03e82890056329c01882dd052e35d412f87ab2356329212fc05304be370c30882630a1a17064008757194914363678ca084bf1c4c388861b21b61a0c19e82d104bd0b7614b807d051200ac6538d7500a60b746c4448d8062329216ecdbd23ce207a14bc07d051200ac25a407d80fa00ac14b407d8b8200ac1e183c900fa185c1b782dd07760f0c20e8bdb0e1e0e0c6e642dd8dda113203ec2390bf601f438987110bc2112c4a3407d8a1a170403e802b194e0b7464b8c9b079a0f0c1e486170c2a0dbc65a82ef195e0d0c24642dd992e1c443768cb5021a0b7428286d4821b184c03087110daa043436b45c180560a5c0158c9f089635ac1e683c3047217ec6c085c10c2a0bbc6d082db170117063898711128e1782286c02b0c460a5a221c475086910fe22f8f6486db1c5c2e0407d87920f0c1b6802b079a15542ad829700fa10fc30a82ef0a1e110c6d18d7f1b2e34c46ec8341091b0b6c5b8444387860f241b6848d088614348bf8d168a1b0d0c5ed448d879a0f0c17783c906da36046b58d211b4201761a684fb00b9110e376844b193d10fe11c83c907860db401582970bf601f438987110bc20f241e1836d128e10fc221844d889632d2221c92f06860d34690443f8896325a16ec4470896328a03ec7111019017616d8b6c80570174224802a80bb00ac143827d0516366c6ba8d8900c2184c02e807d067a0d0c6e182dd0c3636f440f87ab0ffe1b642798443091a126466d42dd8e220b7436f407d9b12366c1dd83c300fa106c6a1841317a901f66ba861300c20f0c1e4836f087e186c6de8d891b36350c209807c887f1c4436a82dd8a0a09962238db280fb0b6c348850c80bb0a2c13e8d75050e366c1e183c906da349c40783410f521f646c48d9b0e220eec1e1870f0836350c2098cb317a60c5c35989cd1b7d00ae132828b00561a041438d9b04fa35d46c4805d1a4e450c03085452456328440f82d1067a01f427991c11b790176389805d05ba0d0440f860304be33346de42658056450c340828704fa0f0c1e4844d087e0db431a82651a421b34698834324551b3603085451942207c16884f3238234b2132c6090e26017416e91b104c2207c6d08da305a2099231ac43f04fa15541e18cbd1a6d10fe303827d050e00ac22686810d9a10fc131807d22861a04131833d0da101f619e802b22860a1c1dd83c30a9a01f46d1841b1a7a32848eb84f31b3206ac0de90b117f227541138a4280fb00ac3409143050e0eec1e1807d0836353c2098ca109e606ac688819b137910fe366827d050e00ac2269143088210fc279863519ae1bf231ac6351af6339424680e51add1bf613e8287107d1b36030827d050e00ac22680430472205c02d8ce50d9a0eec1e1841b0dfa104c0dc893101aa05c240bc05b19ca1b341dd83c308361bf42098817137b022c4de481780ca060c0cd8cff0356443c49880d502e51bf60308d368d9b01846b5444d8d0235a46c0844d1a3a1bc46cb87071b0a141465686d880570a1c145870f0fda00ac6c48d810dfa364c30086f11b2e1c1c6c290ff0bd2133421b84e50076340a015c839050e09f414583c30792332c6cd8d7500c200ac3669207102e0d0c03e836f1b66349c3d581bd0ffe328427981ab1a16366c1dd83c30836350c209819b136900ae145827d1072332c6ba861300c2370c66882610f561ffc65084f30056335e30d8cd6805735d46de802b09ae336e67880e51b51335e38886d499a7171436a4cd18516370c13e8d750e260b4416d82651b79) (ReplayFast.packedGroup 6 0x1dc22e5c00f2335134e3998c00896312c44f4822912f912c610f822312e5004e009873112d5004e009893c879b1fac298405b8182016a0c0cee520760b8c837405b976e20b2009c01300b6258a068c3dd11a1016e397896a80430ae4159905680370f343384013802615fc269401380421d5c2cd88b70dbe134c06884b10ba6172c2ee86d5030219f4009842307461adc314801a8027174c2e5862f0025006e00d869d0d12423a00dd08b0d1e42a2009c0210dbe134c13280d100b6006c00981b90c82023451f852f16e5190622286408303009426940218eae166c26980d10042009620091008043174c2ee86d50cfa1e84012801b0302174c888802101be22dc7b18ff91d8e225c7de47578b721b7e26984950c8e1c3c02d85b10002432a2ecc0bb090112c63e68b0f0bb2172c33484950962076c2e985dd220a0f0c20090cb0b361b7c33e80068e6b0eec21046ff8d623ab237ec7d50a291bc620a8fd28dc7105c20c90488da3112482a46cd87c645ea35bc8a9117e086c44444b18962259c47f864d12951a0e89484e52205034e29680d30db119f649786cf12b919c601582c888370f9c20d461f8ada187a320c4491cb118d646881110365187e11485af101216fa308c10f0359170e12a8a990b85183e4ff860b9032136a302c4490896394223bc4a308ed0b9e1738f0c8c03111470245c38cd23e722afc3f503fd0e461c88d5a8aab112c736454d8b16439a214c44b1c3d109e183837f0d9e1812068c57f0e1e109c21480d089a7134c4b740d183ba0342269c72512d512c625889490c9e23ea258c6490c9623d202dc05b128d096620290bc825311f433440cf856604a406740a3851a18ba02dc44709a6028c02d8555051a170c12c8415127a028c269805b0aaa0a34211445b8566239212cc44520e1016e258805a82730ad4049405b8892096402d8ee9212204e484984990d0a254a09cc05b2122096477480a309a617642e9867d05a2039c7f28ea708b617cc01b82b708ea40fc309813888b70a0413e907720b640a42af80930f3a1ef420982fe84b3039426940d18b3a158a02dc4d301ce016c22485d90ba612c433c909280b7112412c846b0146134c33880e5096e016c145828505e2034476e8e791da23b64067806110910346338849916fa243202dc0a309a6022c7538ee90be63f9401b805b0122126416f887d129e03441148a3884b3028c269825908b63eac224828b1fc9116e26980a304b2116c2ec85cb0cca19a454c80e507e615341638ed10542112481485bd050a106448282d92005153605184d30116009400982870516092409d844920ee3a9c7a181e50336219a22dd00d051617ca12cc5cb0ba6096431485f284b317642e586690cca0fcc12082c708920efc32384d3000217642e586650cd22a6407280a301161c3c1568427085216f412c84b9202a15fc2b1859b08b610ec3eb889e88b7220c49a8221117909667f28ec1050a1edc7db42578806434a094c84305fd028e2e985cb0c5e134c009801b0aaa039407380a30056172c2e9845b1dae1534046825704b204a4224903f1d4e184c77480911fca224c42781e50e7a06d47a140a3814615362a685f38892416a2e1c44520a5028e2e985cb0c5e004c00d84d3011a155407380e50892174c00d90291d4e3f94774803d01220acc06787b70f3a40fc3b287bd237a09d4051816505a22b64458455fa0520ad48484555888a1124842454d8ba6172c31744d3888e112c269450d88963872269c4490962398a25ac2b30f6d12c62e985cb0c510d5e18583eb1c59085e1ab8216893718f432082f2891b17142e7866888e3044c0878a0a88bf2bac50181111319056e033815a80a30144017819300f11136028876688870f9c40144338896320a1e4c21d044e25ea1bbc47110a908662f68218868f17cc15984b10b510cd627b84f51ec50b9e26a84d31e290b762f78a2a84e700f421b42658afe332212fc5550a9a16e2129c6090d420b7202ec0530ff900ae02e802b1625086601b8442805b0154016819f00f107863928b2282bb2c4458486b715d101f602191a880bb00ac02e807d0bf62084226844b0dc232c42e186ed193d01f622484b500bb112403e806300ce0194015801b00ba18c4693405d8786155410c87130e22156c11c805d1aea339469b85fb0bc2185c30a850f1afe22646bd405d87860f3417687130e2215541e4855b047205746788ce90bf6178430b861506ee143c67c805d19ed05761e183cd05da1c4c388823903c2080c0ae82d905c636246c885fb0fbd07861e1855504321c4c38883c90ab608e46a185fb0bc2185c30a83770a1e225c6a4415d87860f34176802b0786155410c8a6480fb010c015808d02ba172c2e9825704b204a403e84490c56099203ec08d0786174c0f090d901ca039c1dd83c923520c7c0e3807d234e11242aa83c3216e342c6cd8d431a4e333c6788d89082a080c0f289ec83c30eec1e4825f089201f48d384451b5105762af83cd0056010c0ae8273003a02341dd83c90472097c18f81c703c237fc485825283c300ac021808d0abe0f340ae827304be071c18f87130776153438783c9090207844c289090cca0b32139c0e701ca02720aec02b0086023438983cd0abe1c441dd8555078615341e4855b0472009c079815d04be039c07281e10e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x219400c802302ee223c0a58e0f03323c020f9c3e3093e008c1f38011027606c4211837907a200640f983970b0613ac15783191116235443c85790e320c1c42b885b0f9e1f24500887f0ede05f44408cbb112e21a218cc5db0b9a199c08785cd0bbe1b14008801f1e9a3cc418c82b308b513ae2e685df0d8a008c008813b0bb6006400f892711d221dc10d88b9197622240be866d017e246c27580a10dfe247a2c1c023002204ec2ed85cd0472007c2c1821b0f0e22e447488890cda02fc48d80a11d25160e11c85cd0bbe1b142ed88d50b051e1e2e685df0d8a08e40878f251e460c643fc41f387c6233447088c503e621aa24fc49f03611b6e06e82ec893f108c1bc83e707c60f4436d8397093e248c442893d114a257c495810f0af20c1c4ca46db87ce2374448822910d513b646a8229128d07a62ea85cd0846028c0f4449f893e08a439388aa893f1c9c44541e98002435c1f183e707a2108c0f4849f06f217342ef86c50db607040e390c3112223844678579060e1acc38c885b0f92280427688da8db7004400c808c83e7086c08785790d6622bc0f9888911ad127e1f1892883d3000486b83e307ce06c42118379081e176c2ea85cd0022008c045839722e207a444d88e910ee245c10d82291172248c1938889123a0384072866d1236127c050892519323a920f4c5cd0bbe1b1400090d707a2176c11c82af03d21b6c46a89470632043c3368f228db7176c2e682390b07199c81942af912a23f446888eb0af20c1c359899483d3176c2e68011003e07a446a8321055e0acc4a383190cda116e05f8e808633086c114893d11121acc46042af8dea3cba0f4c5cd0bbe1b1400090d707a2176c0f4866720d507a62e685df0d8a08ec008823d003e0abc159845b01c202fc17686350632160c432888b10f221d40ea81e90e120fec3f388628c6b3d247948eb70d3e3db22c1c5d50032008c2ef810f0226061444e88a10b0624cc0be88a30db63e8222dc5db0b9a199c75641f1a03641341598ea083630f9c1f185cd0bbe08e40f881b11122233447088c50d8a1acc22d41b187ce108c456807107ce0f8c1e8840f0b9a004401185df04720de414683a3072e45c43628787124e23a443b8915122e149c31a891f08b6252412e87810ef606c40a787270dea2484491852b1fc9116e7e4845b1f611e1e2e685df0d8a08e43c3886f1f923c547d8810f05662394445486f847608e446a810f1e0e3c147818f0f05661a7c73e8f6d01c23ac23c3c8d10ebb3c5437a8f0e83e30f9c1f1823b0022008c11c81f111d2231444a828f00d645c43c3886e83e30f9c1f183d104760044011823903e20a3c0359171115a25244a7875d1295253e4458787124d25262ed85cd047225224a5c5790e32235449487878bb6173408786671e2107c61f383e307a2224446688e10af207c43c388610d662d2a0f8c8e10af2176c2e6823903e2252633388bc80d708ec11c806a91a708ec11c82930866234a4a3c6b3115524f649186b312bd24d620283e921ad24c60cd8de682ff05fc0ce81a7035237ba0bfc17f1c9e066c6f9417f82fe066479b492f925e24c40c681991df524c64978df3030a381a497c19d034e06446f348fb888a3d02286c4470a191cae39588fa922322ac3258894921b1abc191472b8e5625a2485c5db003e16c475d43f98b2e05341fc4909889611146f8490583b61c3c1fa90d691ff249c325892491f71cc44b248f591d21acc47e48d590ee1acc44548d191d221bc0878894917f164c2cc8c5a910f221c325888a917b22dc7d782b31f8922de15c82b71f4922ce49386b512ad22c6358891e86a30c1c1a848a9894626023b8c2f30ee20bb244fc90f116522662029100912f05541bf86cf07fa42ea18ec5130639220e00a800b1105224e7ec8fcf0dde3f42444c59d102d220e2ce815f01b2084a43ec8d50845217e85b885f09151e3689c878d05ad174e150910905da43542e982c690cf167480a8013042921462bf85b687f308841fc860b922208220f7c60b03dd21261f7871c8c1f15cc08a860e8f1b20543c6484396461cac58145c18c2617043e14341868a0d0481d43439efa0d0c7b94437806e10da41fc095008a004a410d0b710330ecc0fe461b8afe16741fa90b102ae455c80a8215012a004a19cc61b21f218f40a24273875a3efa01cc03921ee445c19c8272902f15f425b85b88f13164c3c485ae8df718fc04c84688027004c37d479780261e5a385c0130e1520360098ad48ea7004c3a94171802605c20afc01302bd122e009848a8ee3004c3b84173802605ca35fc0130d7d04d600981349013004c6ff4801802645ca3fec01322c91af600986bc828b004c0a245e180261782013c013004d1f7e2e78468889b00c4225844c8fb305d429947d58faa1f645998649166d1f66327864b17551f565d68b390c9a2f0a3d4c04100ca03f40be882902811e9e30c82850cb101de0298076896312c45868a12805700ac64982b519551dd662c8b8b0ce631ba3b3d0c712fe2e9a3abc101219a0ecc85846df898214ac27341f387c202840f946b7878a0edc1984677856619da05ac013015a02d233ec01301624492338c6711eae38640c38f088ce33be46f781851c0518be238899107122632238c38b071a2b9a22fc47108bd17764bd8991043a25c22e9c0130bfe) (q (ReplayFast.packedGroup 6 0x3a32018c02d1f7a014c0188d4b1a9a00d47d9844b00a21e943d590f723561ffc08580791fd6060c0cf81931e2e3d8c07e83b11ff6328439c85f10b2a10d435284630ade133c37e4051805a3ef40298031133200b47de8053006245340168fbd24560cfc2a282d1101e00d47d98ca10e72014400382cf1ff2194c7e540518b2a014c01882351a9635342f68cb7086a12ec2b7846300a21f843a78743021613f2028c4630b2a3d8c11c8d4b1a9a12ec218856f0fc21d0c27e81d91e2e0144024873b011e031c0098ec680a312fc07d82d2806b074c016c631050a389c225802d1e2e18c413f8fb30bea0a14713803105063f647e5823b00aa00d474680510e9e43dc88b857105ba024c1e3846b000e0ab47f1922f065101460188b0500a2094a1e3c63104fe3ecc2fa8fcb050a389c02a80351d1a00c416e8093000e0ab423e922f01c63fe432f8ec6805b18c41428e2705063f6413f8fb3078e1e7c8d5844b00590ca63e88ff885230a2c0178fb280ef01dc7d942539ec620fc76341d3805e3ef207cc7031fe501763818fd8805f00bc7e5405981ca3f8a017c02f00b2112c7134059805e111424f402f805e389c148849e805f03e43098061005e074c7f180591d1a00d402e85ef09060b4400382cf1ff1074e01780f90c26018426b8ff900ee18543a7874d222e1a0416e8261000e0b4433a4059805e01643a68b0509d90166309868100b213b207cc0611fe617ac28580f91c4e00bc129803506523f8a07ccff30bd6142c42386131a9635341488fe309d6401407c87990f3e1a048a187f30eaa1ce4650859510aa074c239846d115212ec3a2450b9fe6115c2278e27093f127c7f144eb9fe60ca422b849f1c4d0ca6746806109d6389c1948681104613b60718ec6865300bc19444eb8bd6184c2d183778d0203843aa8ec685230a44763837701c23a3224fc0e701ca3a3425a8ec6866b142c19a8b0a890701dc8b0865288f71c1c7ec445d813211e4391445b87ea31f2226c5f90bee18ea1fcc3990db10f7e10982110a8e20621edc00f001605f21e4c04309050d360ef880919210c4e2ee831313ce0f245354313843608845034271880e0a8417682710e1e0fcc189880903be2a1a189c3f30e1e101c1508c910626174a010c0211d3107ce1fe81f286870be4355431d80a63c7218cc9050c350c562bd86de82b70a040ad42478642091a16dc47b0df5006e1dd801a847b0fa46474035806a0c5202dc72f1641008e3878b2a800b176c2e6823d04720b1c0028c64803f007c39587251271007e39589368033016c4168ec505b63af2008c34312d20c644b0801112760c74461401187be15fc18c870f0bb617542e680110032008c2ef801f15ae0f6c2cd876f0b72205c2db8469121614b4281862909fe24ec1f48265069a1b2409e8fa3011a234c348869f1e8e39ac7f790a91f32066422643df8afe0ee462390f887b7177c2ea86d515ae0c64100870f0032007c49d895512b60fa43d090d701be244c2008673019624b43678ef4869b176c2e685c28693191c7ce43438e5e25a21a0c32d074d0c760ee870f12690c6639889688563167410a42af917a3a2c45b8e85056a3a1a11fc2b308b907ce0aa831c83d314741fc41b18a4232fa0d7cf1b1cfe0ae479840a38b1a157a035c1e90362028c2018401080a0fdc1d985d50032008c2ef86d71202244c03581af147e05da0d7c23b055e0e74471406b9186075c14e823b047e08e4471839d17ca01ac198807103e622344a2810902960e142938f751ed23e1c68f81af06920ac43bd87c0855f0abc18c83431eed0c661a68341206d0abe82883411ef907ce00c8023036a05da0f4c1b1014610047d188ce8363238c0518401125a07cc0eb81e90e1206c4051840307ee24a4480891307b60c1c14e837f0fce1f0443087c900d60f7c191888d129a043c3e688ac83e7028c20288c283d3028c20288c312da07a403588e283d3028c201891312020a7449483d7036207a417c896883d31004496888d06fa052c0118019080a05dc18381d707ee346c3ee87c51eaa0c8c10d8109220622b2035c08b00d506c60d880a30d5e0ecc38e858512521ad44ac41b192da1acc49440a38e6a004411e8019047e007c05183e9120a0f3c00080750c8e1c8405f40a38b9a177c0d882af0846240427583e307ce13b4362849f081e17542e6823903d20c6407080a30476221c0f988ff021e244445341f38c6a3cd20f4c49f11aa07a438b8239124e22ac22d810f0af607cc10d88c1064e167407285b889db108c48081b10746238432588de89d70abc0d88647002208f400c823f003e0f3c2a781db0ac201d405f80e708fd127e0088023038204ea22dc239124e22ac4af810f045207ca18cc31905720adc80843199d2a0ad474e42af8362108421183e707c6238c2e680110046177c035839722e21b142078239055e0c64468845b1f920ad47d8445b8472127c22d8e32893f0ad4724845b8332223218ccf251e6a37e42f7869b056a00bc66242af8032008c11c88f511aa1c5c49388ab0d6a043c4ab81f309da086c4af88c10ede05f465d41f39e0e0ad478141e991661acc45841b18002435c0f481b100d6238a0d8c1b108460f9c1f185db0b9a004401185df0276127c36281f3113621944a38891072e0abc444866d1e9a066473842af913a) (ReplayFast.packedGroup 6 0x52c3c484ad0bbe31aa313c72f17d9125e2c982010bd618d4243877d216a1c7c31384970c3d189e25686268c6b1cbc5e245df870a044430543d18bbe177428586350cb6194c07f8655080a167c5a983fb042a10842118643028e0f441f18379091e19143c08271060e043c3bd87c906461b940d646538c6a142c07f8c950ca5196e0ba80fe8c6b1774285863507fe19540a587270a4a1e242508c608cab1c9c5f746358802124488285dd0c8618d432246538e4e2d9a322c727178d190e3938a628c6b121c3be90b50e3e18d2094c59f06ee04a45ba463d8282042a31ac72718c118ce324864d14f918b64ea842b13b518461c586108c4f2b2438f8c5e89d71304275432983be1f4a0d1c5890651046601d811882ff05fc0d141ff87b207fa121c0470485186e1f58eae84fb100413e4235881208d2116c2a10459183e1ce866e836b06d43d4445f8306117a182c6970609182605980f080d70fbc035871c854b0a8c152846880130524004450b8e66142a259c111173501de03b821486c7161c2cf82790162208219cc59f06c60ce405880a906a201dc10943398b3e0d8c304833900ee0d44259460987da04cc0fb436784320d9a259d0b7077e12cc410425b88924222051c25b0092011c05146078e5e1c9c63c45ef8e4e2c8a2f5c72f13c517a63978ac88bc3200416345df8e4e31422eec72713c916f61f285bd058d176e14484228ad715ac2b48c508bab0f942de82c88ba743e438d858522a5173635a8abc8b8717dc51e45a38a8e470a2c5c3c5020e20022c1c5c90c6515e63468fde8acf09242b0c6b7219d157e2c2847b0c72191402c454f832637a20d1d18f1bd238640d18e1c85571714155451f88923f92285c72f18350d161a28bcf179610ac5e444fd8a4a275a276cc490222275a275c3f30a92131438e849f21f110a6224842889c7077c48c42cd859a0b2c024880089af190c26ac09b08d1094e26b825309a9135e129838d071226a226ac9b507162e4a267cc0f173a1ac45cd44c7870a2bc225fc801013912ce2a5809c894b0074263862c893f198436444978a4a2762249c51f0a4a276a241c5670905122e1888022890715a462440ff8e4e2b2a018c0ff0456116c2e480308283005c005814085eb1cbc637424385ea090c22d447da2521e8c7ce447b8cc2197402a447397b20bba236c30706fe1c32220c10f02222ed221fc579090d10de2c081572162011421ac409046a025480a4431a206057c87543f18b3219cc065871f0f1e22a21efc65522690f26379802c878f087438f41ff821e0e2c864416387e202dc0ff40bd8a9a02e42c580bd0236058a13cc59f0982161c0ed8213216e208403b83c304f10d9e2cf835104260d9c41041378982161c360813709dd0dde2cf8259080a43ac881815f04290d9e054807686c7131c0b78121170905a60b0816902150ce61a883de82c707f41d98351042220840b18339011d0d4606c80d5004d08ee1a684090b0e084485b816d0aa6042c11d833e869b03648a4433f80ce212a19cc55304750c7606c831c82530f9c2028128866b166c148432987d2196c02b431f896e20a218ec0d500ce1532169c21d03e50b3e35a860e852f1674148c57f0b7109fe40d881084fb0f8c8b34277a25a1ccc8968727183909c6243880706a1094e1c1838506fe26aa128c4491fa108fe2bf86388477042c259809c804330cc01042398236042a11ac59d0463031c10a421983b61d5c2b141f59532448c2468f9c83b307640fa8977022a272a0fac10f022628ea0ecca1f135a04445d141d390862c820b9c27d07910016002827082e300141a6415f800a20fa0a8c005110505160028338826b00144334129800a217a085c0050cf902d600280b48027001400940fb800a203207cc0050ea5031e0028170811f00140af4079800a122a03bc00502e501ae00286be80cf001409a405d800a202202cc0050d79015e002814480ab00142f04027800a009a00fd1f90e3900467e286a31fb90016008801f00d60f9400240538af614ca028c3ef0d91010e3b68562806b09443cb402f86ce0d8c1e7400980ae0244004402d805a3fcc2248fcb005a3fcc303802f1c4e00d487b8297099a07d47f590190c0e015441c883d228646ac3e1843f09e600e60c18532806b3f2c41d802d19963fca017c02d1fe6181c7e5802f10764062017c043005e3ef40338051063e3c5c0168ff30bd243dc13b8ffb006a3f640e38425132600e47d94051805e3ef40168ff305020172021c02d1fe600bc7de8feb00860a0423d40439f963fac021802d1fe60cd4118847a808700b47f9803f0082010c7468f171f66135411f402f805e3ecc0168ff30bd2352c6a68051000e17fc7e588471ff218f40298fe300b23b1c03b8e8d058a04a203bc5e90eaa018430487ab0ffe11043d290f72266124c24b82d9006e024421b88c904c6213c2b78513097605443ac40599f960164029c02d1fe618242f484a50d4220e427183771d1901460168ff30c1217a40288627107643dc10c8e8d10720ddc7e54051805a3fcc34b8fca806b00b407c40318bae19a2016c6310062389c01682911f7900c622580311fb200b47de8051006a3ecc2fd82891f96194c8a28ff880a300b47de87ab235601dc3d591ab0f4a43dc0168fbd00623f6446582891e2e09dc7fd89b7063a))) (q (q (ReplayFast.packedGroup 6 0x66479d45299fce38840d08f10866701a48908082832b3c3477b81951bd10b8671781a7205506c60068656806300c412681b111de3e8c58f42058e1e00143fb80db02e106c60d88205178108ee0168f0d0dde3c3a102c3330a5208ec01888ef15322e3452e8c4d17d223b42bb8c95060e29741ec818305c22b14243814b0efa42d429f82048a5300c4477840107e61082247c2a50ac5109e2c2852887bf022c541433387be0b9419988ee87bf093401843c58622047c6ac43338ee62c7a050c10f035a028413e403198ea2c7c018877311dd0a6e14d81a5031e383214dce55031a3e12018c8ef07d245ec018423b86fa19b2018c03111de08ec3e682e0847723bc3d088ef11322b145b08b8d18b6187c626403191de226401840a184761dda018cb61158a0284018829b206a23ba14dcb1f00621dcc2c641ef8ae60c2c612833302121abc0f740a1958a02840d8c7a111dd028658f80a1006216341d183c50ad20dfc7df82f91719028601890af0b1900c65b08ac511de197c018866713c22fa40a5838501421f3452e83dd03621fac63340a1989a110c05040318cce23bc32f89e117d22f0401887cd14ba043c45f8137a26a0f7c65c878b0dca18b2018cc4d0c9a00046268bc107ae27845f4814b16aa109c636803114ba123c2bb8678806331345e08be9060e27841be840307d21c3c8819157026e0424018917d18ce0f3c68985210ade1ad414d46798f0209c416b87c90dca07fa336c38b172d02860508a5c8ccf23bc2118397163d02860508c5a8cbf2e341a18c5a8b1b1f6c2c68b768cb7052c1c281b08c5b1f1c0ff458d868630121e2c3c5151508360658673041a1e448c641e9871a07a22b4cb6f06862f7a1e2cb6906862ec2051c3f50b1a1fa4051434991ce44bc106430f877a0f141878770857b0a7417b87cb0f620d2415e447d88fa1064378447d9f8a105c826412d80fe009a08ec11d025a009a14ac373202e0a520fdc58d217e07ec23e453f8a7e08222b0c24907421582167c4bb0a260b3a20ecaa90cd50b9617289e113ae1dbc31642e58ad20b9464a89e3079a26244ef89e30f4244044d3867f080210740bd89bb0db205543678f9e85cb15a4172865391320f421e6c72513c90b962b489d7079a278c4c489df133e27944ec85970f42128c17289a688ef15bc23b46438e4a271203bc59f00ed187e251859905c9182e1cb899686f70dec4c745ad87da179409081fd821607f2050c5770c9a0284247876308ed16462c88691164d16467e3869f1fdd15a61fb89e28a7700b48688fe90dde3fc2294c3f30c7226844dc44ad8d263fba24bc3f30cc217e431c441b875a106c1d5448b8542101c245448392ea270408a89aa88c7111c642441d8ce627621fbc731138d0f464f283cd8e4a278a19fc3cd1eb50b5e1be827d867e121a11dc53b0e95081e1e880c78e66142c0638b53092e04a411d82070ad20bd425085df0b22123c3bf883104fa16ba103cc95018f031c20e850b0a4a04a430382f522521abc2c6823b191215a410384ad159214a40a687a102122e3c1ff878d0c1631ac24e838b0c69081e094860705ea3e7489485fd0cd208ec64485690b5e20bc85a85e905ae081c1fb83ff0182126c0fa441d8c0e2a64063c1290c0e08ec64480c705ea118c25685ad1592306c53083e90839118e2b484830b5e20c43bf85df091e1282063c5e90252181c11d80c70a1604a430384ad0b5a0bd41f9823b14c210760a6841d0c4e118c0f987eb18d510762008491083a18d41bc85bf067f043c487423b8a2e0bd2063cc8905ea17a42b48223029a16bc3c4882f07fe0ff485a82070182189c00281f480f32f3421d8bc880cf0d3411d80d500f20cfc03383b50162042c0638d5888830bec50a41f9888228840898a508357084c0d580e882db102485b82110a8e0d3411d816d021620cc074804103f116968ab917d220515ae0a7814d152d15963268c188a870e141eb830702262b42154c4d7055211a227ec733138d0a6e14d8542892729ec3278ac68837101c8b342a985520bba121c0d701b6009a094c1290a1504de8758403083604dc1d482430806106c2498b4f0102036c17882ed19820aa433c449387ce1cdc8bb810a8253181c3d0812888c7088c2b4862707fa124a1bbc4e3004d04a609485ea85cb0be414e83ff08c619cc17241298a1613f409483770c0d04a60948525844617a227ec1290bd6125e11485de890708a411189fc825304a40fac72f171d04a627e81f509061fac2b2850b0ad216942b685eb092e04a42948109156a190c5d744fd8ad607d2276c64d10e512863978b64892f1cbc52343d18e5e313a0fac1f513ae0f442858899156a164c1ff84fd092e292c88284012206108c5ee810906f2052c305449787a207d427e850b11322ad42c983ff13ae125c27684a109222f740a583850c1512864eb8baf090e1df485a871f1885125e1f487eb175e043c65c8bdd15a62c52249c593092612b45e28bed021e32e2249c5930f12187c0a58b9883eb142c1e883e903ea45ec2f4427d894212b462f41f58bd60f44387850b0b260ffc24b85df03b63e7489481f5220643ac08480970a4a1fac13e84930c4e1a9c0a5802d0dda182a292d103021218d429286438b2632e431384012209177e3978a60892f0ffc2c985eb092e1fac24884930c4e) (ReplayFast.packedGroup 6 0x784859889903aa1c945e341d58bb622641f1866307ae195414e82f9081619fc19380c111322d4c1fd83070e4a298c31681d51b1e1222331cc95113218ca32fce6b03323d1a2edcab703c322640f041239d22048a0f3c72518a1012e07180e50096176c0f346558caa2264205872517211956398840b16f519163928c1c8c6b2d94319c72516cd189e2e28942833f19c40cf89311bf5067e0cf8ef91ded186e508864b1491181e3198a770c962aca249c4931561181650a84ed148d17be7e38ee304063dea2f5cf311f8a0664722453f85363f5220fce5d031a3e321e7c53f079e38840cd8df4879f067c0d28f10806b0fac1e7870b006a02cc20f45e98896378220fc3b5104909d603f808b04e900e62f4805b07de226401c82e5073e42bc20f840318d617ac6378ac917da0d240658b8e8bd731042158c288bd3166c2dc874700b730345ff842b17e900c602d803085cb016c172446f80b611ba127c05b049d179e02d899a8bcb016c89545df80b626722eec05b1659176602d8c728b9b016c61645bf80b6319a117c05b045d16be02d89e08b43016c4e7459380b629e22c4c05b168d161602d8aec8aeb016c57f457180b62c7a2b6c05b1589159602d8c748abf016c63b454f80b630ea111c05b174904ae893812b044614bc0548169025a072a28bd0930e7a08da1eec1d907b9142e785844f1e1d0f7628b8f0b1e1e1a84783401b95ba006c1ee850a8a83112479f45318956129c522452580b60b94113821b0fae2a6c2518aa28a4728d411089f88a2f39f47838f030cee3c3a00dc01b07bb0f941b1c36307b90c4686f86c4845b3074110822713f5006e56e822d0542101c06d817100ba0c441e790dd022e006a285c2a1164a4352075c00d001603ac06f45079002433a27ec7110e26015215bc449209507c60f882b5056e3a3a269c5810bc90c2618481b8897b2e0461183f1185512ce04580e7152512be24584a58e6231ba245c731091512862be85d8891730f421d8c5e8907120c54486b11519120e35985cc88c338947f88fe908c23eea1e4c3c91125119e3268a9a88b33e6477782031fdd11063128b00885f1bd484b43e38e4a2fba1b1c72906c50f7660e873118f10f165ad864b0c922d421b1c72518350a9e3258649168508ae115852284530ecc10a406786c6019a0a7c113021e295a091c3a90845034630c8372818f048c52d40c380ca05e202dc0c70a16030c31a850b00b61dcc303865f0bd60fa43e6858915a6177c38e862707b216fc08786af060e0df44df40c3a08e030a063c5a1018e0a9c3d08606818f1cbc06385df07ba17ac06886350c0e0f141f4814f10ba2fb2106c3fd0419053e114856d029d0f7639783c50ee62c820a7c517029d02861c580a0878b1ccc16b43918906081c25943838d9e2f5216bcbf908763022103c10f022628c20a7c14f05ad031e06387cd0706197a063c2072246031c1c1c20703f72a640fd420d85f20832103c5a104ee1f3410384230bba0e8c2f740c789a6031c27e41fba24607ea0acc66302b1019e12a83b30a9a02e4033430b803a0c2a1a1c58509cd0cfe601843b18150c2e1d0811d0c350c263028433082610a217ac7e301d10656497819483ef036c0fb42118742084215fc57311750a9e28588ee81d702cc07541df83be122a068c31701a1030e18b80c2818f11ac06342078306081a134c3f30abd099e0ef84a4803f1c4400f424d81ca1f8a11bc5e9150908963278564839f073c07e8142844705841e2421f8286077c8a541238d9e28a2064c4410245027604e80c901b602d4764802681130e84185826708b2231c044802701ae179a0a4ca050706281a056c14913bd027615380d708ce02b404e42098cb20bc20fbc08104d201ba0fac469165107ce0c4854e83af314c0888a4c829313cc36c9179005903fe3348cc70ac503ae15083eb0ec1034607580ff01a103e607c81f681ff14942ee852501fe262410f887d12f104a60aa8bf081ff262411289c681a3030c075850b01a217743f589890922276c0f989ba81a3142c1f18391018603ac28580d1029a145c279817b01fe1b6432a84f30b4214d45f840ff81d6030c279817b0a1603440a685170b420cfa068c49101fe1fac27985a10a6205ec28b8f5b029e1cbc54a40c385ea142c061846b147e04a2061c0c3147e142a064c0ef01da01fc05a40c38942030c11185ea8187142c25081f502521f342f5850701861fac30340c387fe164c0eb83e30c0e177c2c4824d214a1c742b6829d07ba191c35782bf0222034411b877d0f021dfc85a881510621c7c1058209226a136c2d780c3019205242178541097a12bc3ee830912a21cfa15fcc57068631aa11bc3dd053a0ffc0eb811101a21df43c18781216a1ec440a820b041244d426d80c3019205242a084bd0fba15d418482370fea1cfc2b88037057d04b6042812c8bd32aec3398ac8894303ac2f4431d81da2164078421181162902086c10d10f5048e50782fd143503ae25080eb11321912075c4a10e662e7a033c067063a048c108880501d519b63678be08ccf19cc60444a18942142c1f7917a894316843668276849b0934250465f840e17aa32bc6d9005a2dc43678b8a88830bdc220462d98c219cc63c458d8d8e15be022804101d10d8e18e8362846310241184569889239aa29fce531fa6)) (q (ReplayFast.packedGroup 6 0x2b634f869b089639a2008c403220a3a4409f876f0af610841db84231552440420580dd02460bcc05683110b720d845e290dd21d2168c1af82e5178e1a94008436185de0a04141864117510c4606e840302460bcc8828e91027e1dbc205842107760ee41db84231552440425b874705ca19ac1af836101ae0c4423282ee862304fc2bd872306210d8609f857b079a0c46353855106c10bce06e84030246108420591051d2204fc3b783b71552440447984e514be16ec25b90e111f20b941af841105e64374188441181ca0a4c22e84110b2102b606e840302464414748813f0ede15ec21083bb07720edc2118aa92202102c05688170d4e16e41728747083a0d7c1e680d709ae0aa4232c2830b22117610d835c879b0bb4179828108ba03a2056c0dd0806048c8828e91027e15ec21083b70846154405682ed050203bc1b0c5b109cd02b62a88403220a3a4409f857b015a139a1afc6d9018e285c003834789da186a056c403220a3a4409f876f01ae03042c780dd0db2048c21183791552440420585110b6202b41a380c7005a06e4339828d094e03c42d1886c868f100c8828e91027e1dbc06e840b22020d741e6821b068d0d763928aca868f1b6401683470dc23f821a3c68f0d461a6434e8fc71f8a402c7e140ad827e1dbc084835f068e0d740568c6f1972053444f8bea86bf27e452c8dd117d90d761a3821b13c50d1e56384d1130d0376201846501ba0d74880856d218644145548ab7084610841af8361076e0ee41dd82ef068e166c5ec434785da0bbc20582d1102e0b9426b86a708e63b3407080e50b7215ec337814f068e06e447d848304361acc35a8a54868f39f47838f151e163c0c351834688e70bbc176881709ae1a9c1728473031511be2f8890908de3c2a239c2ef05da205c26b86a7081611cc4e490dd0ede13fc8c585630b661904358c1d903721d72355c18d1be91a9e09f80330f091a5e2e48cd28d2704fc0bf45e78d661ad4634456d8ada100c2329105144915b6201835d08460e640f19101081611945e389b30ada04fc5dd86b10d4d03761ae8423072e100c88080dd1645110e7e1841d0d363fb206ec46508460e5c1cc844301ba15b44cb441d8806440425b841c8b7f15fc018456d8ede102c1bc84d18e4a297c5e28c6f15921444087814d0436227a1aec423072e15c206ec44308461a4c34b85bf08ca1c542f3866f03c60e6409f81111e2a101c10d8421076e15b420380dd09a20d7436d46978d26119438a84230cde110c0f18399027e0e5c20586970d4e043c78a821b14e11a9e38a866f0d4e04445dd46a79e2a1a9610d8a8e8d2f102c349844308ca1c54241821b0dc200b2008c7150cd62f143ea80108d27108c1cc82e50b5e12dc2be868d9e9e16ea221c44308460e5c50645cb8b9602320f8c1f1131519f638783628723148461842078722081c50e43c5878a30ba18ccbc5021e0c6233cc449088e3d0a198c39d0661114e2248ea6835306a40cd819d089241da0d4c1a908923d0a0d4c1a908a63ce2339c449088a422a24fc5b30a050d4e1a985b68727112c726401f8e3a43e400f849e86af0e4c1ab46438e62190a291c237162e032c57143c7878e313a247c48f0a4619dc33989eb04422862247c48f0436089c3eb867314fd149654f822713e906560ca852513e1128625b84a0897f088410d84bf14662864517814d0e9114961138a9a894714942918677094627c41108a2c8cef27cc1108a2e8ccf06147cc42d385a6306a316c62d0cc708dc11082d3097d18b631681a9031e3e4a316d07903223e12313c3130a8517d67c081851e71131e1c684c689ef007423444f589ea13dc7cd45f19ebe38840c38f108bcb3d840c38f128bb3053460a45618bea17c47d8454b8c6210a22a1c6d9005a144e58e86cf15ed12fe2478a348977148c247c22704362a8a1f7c3ef07050656110819487df089c06341a187560cc20cac21b1459062e49781950316061c0d08f5a831738740c58dfa8797022463143c7970619cc62142f78e621762169c66716f50b3e1a88c26857b0f2c24742bb838e16ea14ecaa108762a7213fc54b23b9090601787b4825b01fc04280e701ca12fc096421d946a122c52c41fb87160d3a0f7c27f0a2902260fd8a6118d6150c04489e3022207a2044c543043a0b3c5e2851309760b4c15e85e501120fbc2bf857307aa08742b490f917da317c323839503de0f1c120832f0f161dfc3d78c7b013e2c842b08b6505ee0a7415d40898a8608741678bc505a62fb45c780891641150e6358c3d15920af4444842b189d07ee0f181810a86448c0fd82e48303060453085e5220604240f48ac88bcb103c1b145d98e522b1a18ccbc50226294a0c0c2bd0a860604204831914c106062a1818117da29841c081830a3a31ac36784f30db2103c24e83a70d0641ea2a1c72918f10af601885e48303060401887290bb1060620781810812298418c83628303102c2798bed0e5229845c78c790db2160458790eb16ca027c1e982f7057a150c5e285ad01b2309c0368b8f0d9e19fc0c045db8afe2fca2b4c57f1091157e01887250abd129e31391128913112c2b443fb8ce62f821f1c44b088e39021c1c38318290f5e25384ab17f507863b481d503c105463189076824f05442ce85810472049c1a8882083c31cc45fc41d5880a) (ReplayFast.packedGroup 6 0x17f42bf810915f2088c012812b027e454c0d18629096e3d3c11d40a383fe04240518223148600940b48577090e2ea2012c1cb004a153a0fdc10f03f5072e0ff80a30446290c136843f090e15dc61089ff185e0e2c0878aab0a9e43d40e583ff063e0d3c61a426d82122ea20ffcaf913a9042657c89d5155607fc08481ad8146088c52181ad187d07fe2a7857f0f42124413c859b1e3e205c25e8746835b1214618410989220a5413c40a38212028c44c8aaa8147153c08482650d5e1e0440a877d216a2be41118a4301461fac4ea8c31072204442b984db0a7a44d40d640a381462ea20d6c49117b50426084826d0a9d04260d681090146088c5218aab187e2ea461883e10922196c5ed41ad82121e043bd854f0b3a07fc2dc85bb0af614442a78cbb028e2be41118a430a6605d45ed8385035a044461841ff83c2153a0f5c5bb03c307843a3410995f2274c39289d08147028c2a7822314860f643c087c915f207ac5ed830706fe11b417682e703fe0c8c4e581090a56130488342e78a9e088c521846d05cd0bb65ed8af90446290c17281ff05cf1abc35982650ede30ba0f5c54f0b360c5c57c8223052a04ac09f881705ca0e2c78481eb1e1e1ba437a802d1e2a1b4c769866f07d215fc02b42958ede153a136c76f0145088e88687cd21ea09b40dc8b5304462fd2136d0f517f2088c2a787470b02441478f840104f108e634d86951f85088e87a81e1037241b45fc8aab0f4212f20f4c1e90dee1b8421741e983d242ac375909483d31ba4380909e83b307a4111812b03b1088e11185cd022616820ecc1e903b244a487941e983d207ce37086f51e9507a67a486e91ea100963b7802504f1072e5bf801117ed05a65d089ff183d04ae08487bf03b1028e09580a3148630dc0b489d50a3a014c2a781e91752043c1ec838b03962aac0a6834f0c22227c1d78779187e1f1c4868264839705a44ea81e917520e2c0518a43021e30dc28e80530a9e226465d81cb187d07a6029849104f1014e0b489d50a9e06e40518a43044e2fe40f08747244e014c2dd4169825607a40dc816883d322648368c3c82d3430c13c412b895e2fe2051cc37014606e45a9848b17f1028e13c80a317f20f9c5698b12814743b461b854f07ea10dc55580a303d22752051c54f07ea10dc0dc8b130b022c3c85f812b0736022c875910301462ea4618816904720e2435a826d052a3f5a0f4c90703d1067e338819f031e07ca170c4450a810abe2ba83870b090aa6550821b14650a1e0d486ca84f31b640168c370d9e2f6a126c4470be5072e0a3889e8383179c5e241af8f3627ba01ac171006905de8ab859f04f21694109415d960e07fa0a7c38b178904be34982e4816b15ac8bc40ad9fbe1144711404b9bf611447ac4021853247bc147401181ba100c8828aa9084610841da83b700220e8c010804b015a047c0978243127e322c17a40ad9552100c880842308420ed40088021009619ac1d186311d220d2c0e09105081603740f680ad03720abc50b8b31169a11b459e404b8846100c21083b5002200841db83a31d222aa4880840b01ba0b4405a8941037e06ec318866b015a06e40a7866f0eba05dc2db854900960dac0ae8460809703040254177874618c42cd83f90a75053e2bd8aa70f2902d6211840308420ed40088021076e0e8c554910101ba02d412686310cd6072c05680110a5e108c1d1840301ba3a44882840b03722c245748a0908da2bca05ac423080600442dd852f038e03bc060852d0746441420580dd08063a44211804b12122c6405a8a67022a279a05ac37915ee2bbc6e88b1c80e71904025cb0914da2bcc1a48b0a804312dc40b809d0b7615440df81c5020d00462018421076a102c06e8011024630e4010857d096e205c78f827f0aa205ec24081070169008606e8403024610841db84230042012c14080e505d9012e201842101ba048c61c802115524404335874700220eec1dc8e9108464414205840f009605ec8ce81770ede007433780bf01d201cc05686b080e71dbc33582e505a20a2414182a9093e01cc28683e30d3617a406782e080e719ac17281b903b214a417383c480972aa42019101004219ac17280dd0246004421083b7076a108c0c585b30b6201cc141804b05de0bb412184d71ab20ca429940738022102c03980ad037101ce3a385f10d2a110a025c0dd0806048c0088421076e3a442118aa90506012c176402185ca100c21080dd024600441db8e9108462aa488291010816103c18880d7004203c405f8029233a011c143828305de48bc039857b0b72154487084ee80e70c144848073030a06640d78e0b1c020ad46fe4073921219bc2f8856106be01cc34c869b190d01ce168814f048a1e743cf87bd23560c0c7aa80731c2d0d7e00184511c250c160dc81d91e163c1c351846e850f03c418880d7017e011c205919d05ca190433581b90be20a1c548876f0cde07643ae42879eaa3d4c1828f5c8043100c2118421076e0374091831100220ed4554910508160a1c146808701c2090c010876f02f63562010c40305ca3a4488082d100420d7a0d7ca17021e086c5394021a04619ac1b080210c6a06bc15982b51d01008618c866b0c6a0d74010821b0a610d8628582af0c660c621afc1b907b90c46176828101dd0bce3488f98815b10cc05687470c81)))) (q (q (q (ReplayFast.packedGroup 6 0x3a4195833b03620b541d1828904f60b9409d88f1031616c4029852b09d62b0428740538db214cc31080588097039c21282c6802700c4009805300960aec211404b81ae004c029808b006218c42df85b502b20094025862501f6041c17d8ae108762b7a083c67f05a60f5c12d40fb8cfe1b4483184ab078d035e0098053011600c431885bf0b6a009403f80850022041c0ef86d90ce6028e257838280a7087c02980fb05421c3c1f98211084e191c000841b00622c3c3f5862f004a18c406b80a281f7014c10f8211009619fc3f5862f075a0094318862505e9014e1f9803102b2004c04382111052020410f82e500962c3c2df805301f605bc08381ad03be05ec092825321f2445430a830281f700c42df9227006219fc0298159042220a4012821f00962c3c07d81710e620f5a0b8cfdf0d223f0207dc2e5032a128c25f86e30539014e01881590026021c1088829004a087c172804b161e26bc07d82a1054619fc0ba8053046a128c0dc40fb80260a04040875f135e08440b8821f07e61c3c16482c70cba03843f580fb074e00141aa8b3a843f00c41088829002600441328423220219fc13f87eb0d7226bc1df840104d20ea436c82810c4108462df868d006106e6247825a835b009456e817504460a1488e80e105e105d636c805307de19ca08ec00f002e0232083c05d048603b206dc6250049035e0b7831280a7096417380528097036c02580d70a660cd401840db806216fc2dc803101ae004c02581c7084605640458631004a16fc2da80db037a01fc0e1808507e615442c58f6b21f2017416383df007202260448b1a81d731ac25d835f0a423c3206dc6d905de19ca06bc5bf07e6035c38e40d980ba178206bc01302b2036406b85bf092e0b940188b0f055a1b0402584e5135e18c43148423050a1854136814f1e4e3cf46548f2a81b3423401840d785ca00c458785bf07e61c742dd87eb09ca2f1401282e1021e2982060cc910c62088c0438081058e2004152826709c214ca041c13f18fe0af486740738d461a3c827405f84920082009c013009716ec0184013802603ba00fc66107e6001418781a1198209aa009c159006216fc1f982ad0e1e012c168801101ae036c0b88083003e004c304802700e6077c2da80f10db2009411d812b092e18a431886030ba2173c30c830b0d9211a425786390372158c1c182c5020a06b402f82ff0f761ee488b8681048e098480340738096036c06b80310022009c0ef8073074e094c056c175004901ce02580db01ae009c00f808302b216fc387807304ce14ca039c04b05420fcc2e385cf0cba0b24124862b0255004e00f80830096036c0b880d7054205bc0ac8031161e16fc1f9870f00e604fc0758797004e004c63f856308d218fc11f8323059101ce00f80830096036c06b815900622c3c2df870f023a03c4059812b043e125c3ef8628803f020c02580db02e200c41f980d700220a840b780c1161e16fc2a8859b21f21c74078866100ba0b140ef801f00460ba405681070422071406c828f00e508461a0828f0c4d036608e834a815b05ec0df828f069d007e1f983bd061a007a041c04b006200440b781590b7e0fcc297852b0256125c31486310c2a2b740bd871d0fd61394108404b82b200c42df870f010614bc295812b092e18a42e7804b00d20ccc2ce80d5041e03c423490cd00b9012e0188083004a056429782e50a5602b444c826500961394484818503321802056c5bf0256125c01880830c52173c0ac8b0f0e1e03640b880ad0b3a035410a80f108d20ef402e80331ab102b6012852f05ca14ac05640d98062020c01281590a5e0b942958b0f01b202b61a4804b8cfe02b40258187846e05343ba40838b7e0fcc38e85bf052e0c441b080df0256125c2d38083006205648808187069508461d38328830f2c3c09580250c622904108883705ca0d24484804b088a061c70d436b989e0dac0888c6a86d710ac52b431186220d8605580f0869f18c40954311852e0cec0d880310b7e169c09583111e9e1dcc3184311881a0c44095834f06c226c4318436180622c3c09e83570c610d7e635811104390d3e2df812b092e0d2e8a9862886930b9433f84a30cc6107a19dc01d002e037a14bc29700610ca60e482e504a619c2191c55908d2041c1978ed2863f02cc88e81b0862316fc1f9871c860f1cc42ec8aa4860b12ac012430386061a7c34e9048860741cc351904a85eb41cc347907e85e71cc451b42ef8706022463742ed87963032173c6a10af10a561c68b0084f33f1c72381991e6509b65e28319021e20a410e42599f8612b47ed423b92120092111c28b0c6100a67ce8028840f081c34f82f2840f3dec3448f7883ff10cc01241eb887600920f0d09b1fd9076628e86108397060c10341b9888a112c72f41b3890e043c0d941ada0b2114472541a3898e2f5a0bac445072505be20581698abe1592095c6410049048e2318024821310ac01240a39f9a113c7e8407980f22f42012d0f5004a2fe2029cfc10d163f1a014d0fb027d009601280530a9e00940dc84050b3e32f40b7825904462be444c817501461dbc2828351005213cc7488423024619bc095813f0ece021c0ec8df90676170479440a3804a07ac0dc40258a9e028c2bd802503c2489a051c02503fe22640d640258396028c2a78265092a) (ReplayFast.packedGroup 6 0x2c3c02f40df8336063c77e40d7804a025e2fa825080fb0fcc2df801300621c742d8801f00a612dc387804b075a0a8c1528533010e02041bb405f8cfe009403e809700be0ada04bc67f012e3fbc0cd8f46812f19fc06b407d8cfe025c03e80d785a6123c1c38591178901f606b819b00fa3cca06bcf130b220c6204bc02501070adc128807d8d3e12ea027c5bf07e6004c018802321f2197438e85b1096e007c0738c9101ca014c0128b0f0e1e05bc80a82130cfe0efc20481bd058e012c172836500fa433c2c6804f0a56094c15b844900bd01e61138a6080bf3ce483f86910631013e01a860d03e9008e009801f01ca039c0188023012e013c2ce9015081206aa027c01f004600c400983f3096e014c587805f01060b940278081004a18c418980d6809f0fcc009801f0046017c0418097009e0104073808d00f2049428340798062004c25b83f3003e008c02f808305ca025c02780e500a6009458789dd09860d0c03c82a10cfe037c4d780d709760c1c10340df8cfe037c06b9017050a0dcc075c0190cad01e6018801300be2c3c00f83f30046020c4ee84c301ce12dc1a182e5012e013c0728053004a0b1c02581730446093406b80df000a1b6412984190a4e305c03c40df8cfe18b206bc5270a3d020e02080e700fe04c408f82cd100212ca02fc0970062004c25b8053004a12bc600842b067d012602080830119008e01885bf17e6017c0188013003e0fcc0298025161e16fc87c871d0b6e1544011808b009206ec06b82c10d6e12bc318867915fa281c08a8ae681af008c00f8013006216fc2db8553025a0fcc38e85510092058404580e7004a2c3c16382230cf221343128543088e037a024c07f010a07342c5804a804700c4009801f0b7e16dc2ce83f321f2039402984b7161e0b9401180d701d61e9c4d7804920160bc2075c0d7004600c400984b705ca007c2df85b70aa20fcc38e8053004a0a1c02583ab010e02042c540d7804600c400984b705ca007c2df85b70b3a017c0728053004a2c3c002867f009226bc06b80ea804700c400984b705ca007c2df85b70b3a0fcc38e805f01ca014c0128b0f006a05ec07d810306ae008c1df812f051a0a1480b836e825f093433c81f90396146c20c851e8047004c00f85bf07e61c740738c91004a0b1c0258023051606a41b483c90a3d03ee03285ca81bf1b64229909703ca031a06bc5270c4a145a024c67f0091017e01885bf0f65012631686ca806b0194402901d02f1007e2df8031002612dc00f80df0276012406b8053004a2c3c231849721c618c4314805f0042186430a824b006a03ec363844706e6094c64e40fb823e12bc169824305e100d622380348093037c00f80310026009425b8b0f0b7e0fcc07d859d21f21c74330813b0092118c0ac81cf025d056619780210c6104ee0e8817f05c903ee2df80310b6e037e06b801f0062004c25b85bf07e61c3c2d890f90e3a191c32e80010136158c270913b0eda132c08081c9033e0b9206bc01f0062004c25b8b0f0b7e0fcc387859b012e14b429590f90e3a0b94323865d0002099c04d849f033e0ec409e80b300920b1c1df82b0812f176c018401f8b7e0fcc00f871c806b112c733401f80a600c40098025161e16fc1f9870f003e03ec0b881590d721b0406f859b0b3a43e423d80d70542025c160867f01d20c7c19d84e908c614341f1813b0c62438c20c839b0069035e2ce8025096e2c3c274804902ea047c07e82e508c614341f184bb0c2a035a024c049063e15ba0bac1750b3a155c587813b004e06dc01284630c620e6c0fb822a82eb009405582c71196118a0b8c5bf07e6198487c41598062004c25b801f01be166c2ce815922a60cb401284630a1a18c41d0835705ca05ec4974159804a18a4231403585a60e0c01a84551ced03ee2a880df803e214401840358cfe0b4c1c1909c803f014c0188013004a12dc2df83f30e1e16c487c86470cba1984000809b09c244ec01a86c9241211ec150820506560b1c071801f0a5a0e8436c86310a9610cc20c84410706155204dc2db009b11a404d80e8806b16fc1f98013006243e432380010cc212dc2d88053004a2c3c156870f0cfe00d41df82a3054a0af404b84e122761db40749209042a037c2d3833b009a132c29682e501f6041c0ca84bb05e6086c2158524820f179471140fb85ca123c07d844b1c2d03ee348833706d63c1201ac5bf07e6004c01890f90c8e0004330865d096e16c4029870f006a14b413380fb0166038c16d82c500ba209c2b1913b093e01bc275847b042e09bc19281a081f716fc1f98013006243e432380010cba16c425b870f058e03a419584eb09aa158a01ac67f004a00d41638903085210cc244841905a500d6323800101c60b6c01a82130ac60166270913b0ed900d6323800101560b6c2b184e1227614cc26586c9002e0e54206803480a700c400984b7161e16fc1f98747002212541328423220219fc33083bf0782012c02980b305b60b1402c83a3073e03ec2d8852f0eb503ee318812280b3440420083c1077a226401282e500b216dc2cd817b0a1a0f8c06bc69101ae069c0c88e0c81af3e4c0c68e6680b30994012870f0b62158c270913b18fe1b24198863108661a44244405387e6004c0188265084644041df804b0802125432e80110cfe226425b8b0f058e)) (q (ReplayFast.packedGroup 6 0x65e08f8e1a805b07642358103012e0e8c1cb82e502f600b429a8197049e12e47c4402d8746076404b839702f611ac172828d0bee17e400885c50b8e19ec01681bb03ca06340c38e6e83cb047c705402d8c921a14016869b1ef507662b28109051a17dc2fc87fb03b20c5442641df823e38ca0ecc56518d207643a38fa3038205b20ecc7291819075e2c084f916be0764637809703ae312c62c8ac30c3e00445c541d9894a30520ebc4a522461f3460e872518dd03d608180f483ab0aa4110822713ed06c60ca864d142e089c10d81b0825f43ac335410f8b0216b2050c21b029a165c28e812f021e0e2c0ec80a1075e1de43708b4083a3191455141cf8e622a920e6c69703d1033610180cd0f2608ba0e5c11f1bc9072608f8e0882db05b408f8e5e82ab05543678f9b025a38420ddc11f1c4106e66278c5d0c9e2d620d8ca7508ce2a8a0d7c11f022a399207fc5d10b8a123402440138026005c00a846901fd06b601e800282db049c0b641ab83d6301a0d4c605068e285a0d3cc1d054e069c5a441998be206a40cc81851c1506a63558efe834f192c1128c4e83430f541e98a16833f29540878111977204445114193957e086c1108a3083231f5c33b418b892206262df836281b3040c06c417f823641ca06cc11b1fb502ee04b817a80c7278c1fb89e313b2194c4c4806302fe267a031c65313120b940c483e50b5e080425b80bb01e20c740768063003a062c00680d883170b942d784b7017603b407880630ebe108a0c4c0110b5d05fe2d782e50afa12dc00884231e3e269c4ef820d0c1626ea0bbcddd0572391209dc11b027505d6157827280d701ac578837d15cd05c608a811b1dd103d608f8e608133026407a4149823e05220b6c1031cbd052608d8e1e8233046c7f840fd980604245fd40f588f211a2021c043022a4032021c0430236403a021c14902d2047c71585b31f4a03d44d790090846105c07e89c30c86010c376901281fb047c71589af201203d40b48fa5031e066c7b38f1b01fa010407380e5006a14ac02f913681eb047c71581c31e3606f47b380f5038e40240c18631050a3ff440787050f4a404c88d8617023220d48084167811618c20a4c103000502d63988c00805b1b640c18149031a31c405a802c82931b6473a86e11ced051614d853f1c46064c7b0412f843607ea094c52d095d010e22690e28073071c0dd85710292071c2b8803907f206ec65d83990086036c0948b1a808718c40dd81c700862c72094c12f028a036c0948af482b3046c08a8fe48073056425780391601059608a902882bb036c5804159838e06ec2b881498b3606ba0a2c0db14dd04ee08a905a826f15d4018872c804b10b401241318a360092097c519004904b622b8024824f11440124125889e009208fc44b0049046e2248024822b111c0124103888a009207cc16702ed037e1f680f881af046c0934067887a019a060c16502d9025e0ea855e811315a401840858caa157a041c5bf190101fe3948c6080fb0e1c1c08ae480d70dec4c8405f8b023b3c020883280a70014334405187c60092027c2fd05f62b32025c21b021e0ff40a5804b0a7204da025c38b02ba09f43728270809343e4028863a808713d47c884fb212d00e63988b02805f12dc0b440238b360d4a00fc6070925004e2eb863f008500161f98031002612dc00f8053004a16fc38780230b6243e438e8661005e022c296852f007200142208625011100e603f808509661b2415e84c9100100160188b0f0026014c00f80e701ca008c027802f038e070c0de808b0c62001401282b704a23e047738b6b040610644f6400580460fcc2df80130062007c017808b0c6206f40e1852f038e14b402790f90cc2197425b80e501ce014c5878039082e012c00283830db201247cd404b802600c401183f30b7e007c017808b0c6212dc02990f90cba19840e3852f037a00e420b804f01ca19fc169845914d5012653482031d6a39ec0f2814880731c7435d8fc31eba105401c8591028a1ff41b98345005900be1f985bf002600c4011871d0b62007c07384b7161e1c3c01784e5134a0122017c70f07e616fc0188013096e007c07380230b621c7487c865d01820b9464880e5004a00bc26e84e10a560af4234804b003a00d402f80df012d017e1f980130b7e00c4011871d003e12dc2d8870f005e137415e804b01ce43e432e80c105ca013c0298025161e020c0188013005e12dc3f582e5004a18940a7402f8e1e0fcc2df8031002612dc00f80e7004616c438e90f90cba0304172804f00a60094587805f00d61aec2998103005e035c03e83790ace189414a40d785ca035c06fc0df1e1e06247ae402f8062004c25b85bf07e6008c87c865d0b621c3c133801f01ce1c74060804f19221db44158505057a00bc59d40d784ce0b9407280d700960a8c33f811506263fbc7878ec30b2212640eb407d896e16c4299826701ce0304587807d00960a8c08a82bd062613fc374802c822b021c040802680fb00942b3807c820700c400984b70b7e0fcc01190f90cba16c4387805f003e039c38e80c1009e03940298025161e0a84002804b219e068c03ec31304a1017e38783f30b7e00c400984b7003e039c01185b10e3a43e432e80c10cc2039402f82a1058e05cc36e82f080bf008c03e8031002612dc172804f00a6) (ReplayFast.packedGroup 6 0x16740b441458b7205a20a1c5b702d105062d98168827316040b441358afa05a2099c5bb02d104c6045863102b104b6311812d0201049e24680050555026e31f809a8243048473081251cd9048609681272115043e0d58c1281bf1dbc0b440d79fda11d4744404b8786012a06ac25f02d103465878168819f046c7c5406580ca03a205ec115023e387205cc35d159102de318839b000602c605780d10c5102be318800321c5023e08d8ea6810b165c28a407d800618c2036c49902363fba035c58703b6035407483bb0132480c085406781ca0822020c5990436052c4389134806318541c74013819e004c25b80b904aa019c05e854d01e20ecc05780410269004e00980310b3a160406b8ecf216202c4054808f0451004e018806b07da0b945a981db0b02055c269849d024204cc0878339161e02a41a882cf03ae0504098816f0cfe01b42ce8085191a004c87e81d280d704e406f82e516a601f40ba80b116a610d41d2806b1f7d01f65a98b0302de04e405b804f164101ae03e806a827343ac0a140df96a6037c07cd0eb06c5037e0188581016210d406f80e101ce0d6c61381b52161037e01880b1015205045a98435074a037c0b785810b3a0b940a1867f08e203e42188139028a1a1c59040f996a60b9423883a501f21b64289811f1cad04e6058813906a1050e5a983628273086416d8138828316041e183bb026a42c209cc3cf1ca6057c0c68f82826f040c0f441018236390a06fc0310b02037c21b81572162040407380e1036a309a080cb530062037c21b83a504aa0b942c090b102ae0404077815f026e38f40c68f76826f06940c78e00820300c42c080df2162055c05480b1026a0f0c1df8b53086e0e940b781dd01c6309c12081a302de19fc81b8edb209e0b8c042c0851641037e1fa8b5303a500c60188b5304ed03562c3917703f903061a680c10b5a03542a380df016208c2067cb53026d024e0e38fa880ef024c318401b803601dc30a8093800618a203bc6310037006c0728061015601dc049811b1dd9024e0798093037a019407380cf0ebe046c75484b5205d03ce08d9060819f06f4031809300ca039c16c811b1d5241f401b80910c26104c0cd884f04c6033c7a2820101e640bc1d891832146141437380068127046c8214077803601840de80ab00ca039c072861d02e603dc08d82cb20c23aa47768077205e106404987ef202903de14090ac81270acc2118a75168a032c067401b81ca024c30e80ab02363bb47cb801b0306022c01c82750cb211f4168833d0199006e0728eed01ce3aa4830817300ee40bc00d80f7031e3d140ad907c8157046c7f6409381ce039408d90611fda3aa4776909b208602443b54077a05e418404180e501ce01dc7768ea90596157c0b782b30bba0b6416f904321421eb4211847d1691020e08f8e6880ef40bc8308fed01ca039c75482cb0566177c2c984b1044207842c4806519860f9c2788ad3221d018608a811b21210136343802c808b047c72e4043822a426201ec11520b9000e00184230bf217dc01dc1f506c500ae08a905e803712dc1724003823e00ec0218283051a17ec2fb85e3022a006c0308e371c5238e40e2803d02721e7c3f9802b00860a342fd82831c5217dc71c82b50bf238ec00185b31c2a113434d871708322d8c2ea8c18805714dc266804c80371fb43cc803b0006010c14685fb0bee17e42e385e3003601dc01e8093027209142d484390056399418b8de1099a07140a0813f167e011404c85330a6e160401385b109c501de420828d1c5e01dc8128e3080ef1a1c31b8c450ca101862fc85f70bf60a34021807700c21a042a2881f05a21d447188043051a17dc3a88e6f056a04e43ce884500361a6c1b6407780c2077c738803d01560b7201dc04305060a342fd85f70bf2020c01d807703be38ec73882dd00c202ae3cc86810a8a207c16887511ce9020e6f68deb1bea018401e82dd0f321a042a2881f05a21d446fb407789b200ec0218283051a17ec2f1801b08721fb43fa86810e82054c71480610a8a207c16887511c61013600d8438800717ec081800300860a340d685f703d20b743cc868100860a0c1468103023e38d403b854505a21d42021c28d020600b4021828d00a1010e0418043051a05a42d9844d009a17dc3a883630b6216cc05583c10786158c1d1839d07a21d1c08082790d0a17aa080c6a70066040431e40ab86c60e8c1ce842107a20ee41dd83e70d4e09e42f586850e8d020e0b485b3089a0a0c812836304ae200a021c1690b6611342e185fb051a17dc0218634809b171c04c84b70099010e021811f02ed01de08f8e351ee23972016c11f1c7d006e00d839d0bf217dc0418362803705a42fd81030036000c01681d9021211ac14685f70bf2166c18a81e902da11d4324864d03ca02ac03b804503da2d7405b813f028614b40db88d883db00140f6823e81572ee40028b3480ef0c8408f8df08097108433e401b8bee17e40fa81d908d600b40fb864d0c92042414685fb0bee17e425c831517722d7462a8301161e170c05980ab14aa01dc55f801b05ca14b434d8050803711ac10d804b07e22f8c00d8b8883ef0a342fb85f9097207d418a81bb023e39c47228691083239bc26780110ea100b62fb85f9005a07d63fd8030805b00b41b141e9823e396a0f2c11f1bbd))) (q (q (ReplayFast.packedGroup 6 0x3e00780990b9e039c0378077029101be00780990b9e00bc7ff80e7013601dc0ff841900de1a7c059c1d9183501be08f80e701c6072c0ff8e691cd61a6c24c81d9180d017620c8c1a805343e41b1400f801e02cc0c8855d0ab600a4082805d00de140c05d406f81c601dc30c861501ce01440d7806b0d0e01ba02ec1910052003c03b85d100b901be1788115023e32346f18499170d01ae08a822a80bb050c0fd876c8053003c03b85c50ba218c4059802903f61dcc018c04906c500a60188063001e01dc30c80e301ce01bc0e985cf005202cc0c8855d0ab600bc0a1853309c200cc261806b0c76066402e801e8063018c00780770c32038c073806f03a600a405981910ab600bc26084e30216017407f801f0b560662014c00f016606442ae855b01ce038c01484c109c6131403b86310b8a185430c80bd037605d4281804900c601bc1b18fa30216076409f8685020d00a600780b30322039c05e80310172036c01440bf8fde079205cc00f0062038c05f80b88063038c2118011058618c401886570506006205fc077204a02dc30c82f101d502e607380bd016606442ae855b0a661384014c63b06c5003e07381490286003c03180b3032215742ad80e701c6034c06f850303a602e40668199005202fc0ec835d0d3e078205fc0e303a6039c05f40d38286003c059819101a6041405dc0db0c7602ec1b14101805e03460d380d1032a12ec324822c8177038c017842303b207b405d835902f2441421083e51915036e2ae855b0325034e0a1800f00c602cc0c880e7019a066426f8532819b039c05c80e303a600bc34d81d9097603447ce81a681730404096818d1ef1003e05981910286060c07380e302ea003c35486ad0c7605241b190df081e108c00881d903da430c0df80da801f05d40bb80e701c600bc3b684cb03a6052405c800f017f02fc066820302360722066c11b039502fe17b81d0801f003c00e80051f3a02fa05cc0e70292038c0e981750306103c00881d903d2430c36c80cd0cfe02e2059c19101ce038c017812702860754094840f084600440ec81ed0cea058c33583e5084210040598183041206fc069814901b7033405cc0b90bde1a7c22c40cd8eea08dc06d8155039607241fd80cc816700bc33580b301a2049c00880e303da07640ea80e700c619ac1f28421080212a433a86d702d6037c05d81490172081c10d814d0296289a0b5c4a902d61db463f8149040e06140c681f31bf1058e0c8802f028607540948127002219d407181ed08461574073800503ee137489d85fd2412077c0b1839f1f46018c0a482310396148c32f41d5805e08ba0dbc5d700a612a2094c129000a0d8a094c02f028606442ae80e701c619ac02c8129220644a4479913b0bfa482414c814906122c0a02cc1430aba156c0da821300b21c720c9c4dd10a504a607381490252037c0fd81a0825300bc0a180e70292064c1048129035303f40d4810903d62ff20d4c1eb1815064e0178063032604240ca41a182f6018a0c8c0c70002191c06383b921f20f0407dc42106c5031e2b183bb009502860ec867d0ac607740ed84ba809b05dc0b34041835206840998177036e0284020910108021b64341804d01f6018c0c880c71586086c0818f58835306840998177036e028402091010802018c0268ac302962f9a020c1b7034231640db813302ee01340b681450b1e028403181a11586075c21183790022144452d8b8b18e2086c06583ff04161e2c3bf825d087e027c5de80f1092201c40208be6834306dc0998177009a07ac55d813302ee0284031814d03d6108c0d08397162d06860db86d90cda06460db813302ee013405080fb02063e3a050c1b7014230540db80a105ad05ee0ea81eb032102860998177009a1cc4405807f82ee01fc55d80050fd61a0c0d08c59149e2ecc050806281f705ec2118011072e0ccc07d80ee809b054c099814502da14ca00fc01f043606a2022c103008a04dc081804c818706f42b18503020a030a0b1d10302c619aa112cc1b044e0872061c03506a2030a054c01d0152017a0cec11b1e7d05960e083191e8104be068812e811f08940b2819d0336023c83b82b30f6e03dc81f42318626036c0ec422f824e01da0d3c01f0442069a115c11f1ccd089608a8f4280730e8c01c4131835a05d40984167824600f60998167007a022c01c8423039b306c0ac8419027500f60458631039900ae01586850079073604580390262108c072802f035a0814093911502760734112804f000a210a112c02f024e019c203849b221219a20e6c5fd0399081609d81518d360182027c04f159e0be456d413183f6022c01c811502a2108c098415182360542098c131040a059c09d841301160892114c413044b2bf40848afa82d343f40b441d783ae05a210fd00102d104a6094816880bf017c0b44035806a05a2011c02302d108663538168802300440b442179e3e05a2108c2cf02d1083613f8168841327bc0b442059ce605a2100c4a102d107f6148816883f71e540b441f9902e05a2069c0d302d107de132816883db0c9c0b441e9892a05a20abc15702d1079680a816883bf08f40b441d98e8e05a20e9cc2702d107167678168836f20a40b441b586b605a20d6c59b02d106ae2d88168834714ac0b441778a5e05a20bac52d02d105b62bd816882a7) (ReplayFast.packedGroup 6 0x6c40f4801e803b409400bc647002a037c01880e5001200bc00b802b02ee01dc31885cf010e00ec234801d006a084434d8009002e00c44d7842301ca1a142f781ce8077003c0188009002e0054318808100ea26bc211867d0c8e06ac270803a80630054004800f005e03a4018805300a206ac0bb806300ee173c26a80490d361a1413c8d8d1b2200ca024c02f001e03a40298015001200c402880770b9e13540d5816d0002031c00a802f001200c400780e900a2014c03b80490986137c093817700c6068c0cc836300d20b0c0be405180d60142029c123006200540b68009005e06ac0bb8023002e018c04d8001029207fc06386910d3e137c32f402380a6005c011403180ae18c4017800b0061015e812800f01d201641758293006217fc02b40598ea2015c018c00903fe00940334015802a4094018802f024e01dc00a4043805e06da018c015005e010c0189069023e391407289af1dc2108c23e80588063010c004802b02820054342811f1c8e26bc211803100ed010e004869b00121a440214059893203f2021c02f002a003c7558ff5023e39bc07289af1de2108c8408229050a0a2c82284b5206100ae015869b0d22010a029c061002e418200ac0150012081400a811b0012014c030805900cf1a6c0414061802e1a44850405980a60054004869b0035014e01780150236002400790611d3607fc7e1801708ea039402e8edf00a601947bc82031569014e08d80e51dbe002400a9061002e01740078e9b005e11d47e18d8703560504063915b0e4601bc00e80531ef2080c55681eb155e05d4054813d210627c2029c01d005e06f41ba882b00c602a455b8194802b046c01780150012191c02b800100b2418c0ff813b1f8603940a081ab1dbe12640308065018e18fc029866480cb06f428081050069018610381d304062afc0848aac80b3191c000801500ae046c01780090d22045408f90931cd605040d580e500b2001425486650c7e031c3b6845903a62afc0848ab480b30024348811b002a015c017811f1cd6039408a9093035605042c884190c8e0004334866b0bae18fc06380590eda116455f8109153629dc00882f91501015e0178117000a01ea012c009004a015c00d869f0259015e34a8008804b002400b800900471a7c3449068803317fc2fe81f70b7a19aa00ac00921ba01f400b80150236006485090a90bfa1b8485340198d22419c83085fd0dc2419200bc6850d361a5483140158b8a172402b85c50b921b542e485c500fa008c00b8143004a0eec1dc83b30b8e003c01784ff0a0a099c2c180c700de085426a8469106603a400a808d156e018c86e8009039e1644110821b146d005e1d990dd0b8a0024007802f0a9216fc09c8141002e0564091813b02ce17fc33580e500c60f941f590b702e2006409f85090d3e023a02bc1ad0da900960ba86d48047009401180fa804b008c2c1840106c5008e2e385c50b7e015a00cc0090342164200bc151005500260049025002e003c0178c4f0166006403084190236105c82540198012003c0178c4f0166005c011801900ba071c031802500c3046c06b405d82de19fa012c009002e00bc05980190036076408084bb000a2d5a00cd0250031008e004802302de409403040238cfe002200bc009005e002e09391148013008c0ec802f189e026400482e5009a05d408482ec8013008c03880b30032039400480990356050400780250016208403c8016804b008c05981d9001e00bc0128419097604bc875810101e5009601180b30032039402e802500da2ae2012c02301660064072800900ba00bc62781090132032c0128c5280bb046c76140098046076402e81d90012306a012c0df00fd002604c80230236019401281c70012018a032c417082a3f0a012cfd10832412a004cb8f01ca0bc40c18173023600bc627802502de01c401181d9001e0a040ad80f700ce071420384bb22123b0c7d68e891eba0a7c0368233001100660a4841903fd005e05f80188017002c00b821106a2019204cc02303b20732030c02f02ce018c0ac81d9001e018409784ba80e3076401781270132050403880318b8a17440184071805e003c0ec80990a22049c2e78023189e05dc0d18063017201c407280a108d2007401a81d301f212ec10e857706c605a45e2814f0365028604c80ab02ee018c0d181ab0282076400780a109be071411240ab80460264017800f03b2050405c80e50cfa049c62780d7015602ec1dc8c9119be43e403681b8817706ac27086f5023102e60ec805d829201740ff4099805e049c01180b900c3059c03181d9001e056404c80608173008c0b3806303b2003c60d812302b2039411381b502ae298204cc4bb21d60402011c0770c32008c07282f1005e049c0ec800f135e088c318808b00c6026400c83631f3a05a42e981b5097502661658b79165e0e340f84023805e01dc2e7800f01d213540ec8023028206ac0938099018e0d8c024c141005e049c2e285d1009213740fa4099877200a2037c1ab02820034005846900ea031a011c1d900ee185c0118051017a1064087400f80de003c03b406b8d2201aa007c00f0356039c03780bd00a2106407186150c3201ac178869103b20b4a037c00f035601ba007c00f0282039c04c80b903b2014434d81ae81730624007409983aa0504037c0e70245)) (q (ReplayFast.packedGroup 5 0x2f541c58b9f0df21bb41bc83631836022435d87eb182200d40608033146e051c0188595181100d60e78307010900ce204810d06e100c60f782be805f12ec0d8800501a100ae00d8042803f007c06c4011801606b40fc400b8012002c008402783ce313a010c1031be1003e004800b805605d4005800f037e001c07880ef012a01a400980290c6202bc001802101ea00c405680470826009c0b08382801f003c05780b7001605d40158007014603d2007c0070256002e0de8039026200ac003803d0206022c10681c3038e18c40078135013a120423f81f901c222d400580d9006a00cc2a880c508262efc017400f800e18c4020802b001e1b8c0d44039807a040c04581c70072001c318800f0dc600ac0ae82d30cfe422201cc02b000e022c318820d0206080400b804f0015003e003804100563f047ed869f001d00ae024800708460e8c1cc80390c620fe4015404982ea0022021c5330011008e0038216803f007c0c28034803f040c067401d803a1a7434c8022803b007400f403f8206047c7024037806e044201dcf3f0d3e3cb201bc3170226067a009c103032d004600d8532801b04ac00d81bd06ea13c401f803b05ca003400980ed041e00d406c819b00660044748845e802306f401b400d837a0dd401f801b001a04741ba803f01b2017c189400d801a004418e403b837a0dd401f800d023a00ec415804301ba0c72021c1bd007613c42a6831301b100ee0de80d909e200d4031819b006600dc04b8b20806f006c3ec83aa806b040c0ce4033820605fa018c007005b040c016402f86362b9a015c513024100a6003812a804b001c09c814480471a8c830401f800e415c34f9086803b1a6c005401b800e010200cc007026d005e004801702ea213200bc0070082002400ac5330312085a007c0071f823f3420a805a8017001c08d9054801304cc003c03101ca00540b68009002e002c0078023005626bc2118007036a00a2003c0150012008c01889af084619f43188081010e01dc2e781ab02ee000406f816d005e001c0bc84f70185001e057800700ee1714058847d0705003e017812700ee005c000801501be00c4072816d005e01340078153036a079420482130286012c1ed860d228e030a007c0090016164400a804d00c600bc007812f024e005c00080df006203940bd80110032010c27e80550c7e05b408d801b0d22045484981ab0066031c7a380650ccd006e09d90630356061c0638065040d002e00b8031005e002c00d40178062039400a84cd0012003c0178647002e017400e804d04720094031869b1d363b7c2f6809108ea00dc21c87f10eca029c05282ad03c6) (ReplayFast.packedGroup 4 0x1e001c031800d00ee0044093801703d2000400c8005000600bc00940038002005c004800d00ee004409385d1002a000c003910308b6004c904801a800b003481280770022049c0038001008a00b400b81e9000a16fc38785cf001e018c005816f1836004c07782270302135406481d722ae0d9a00bc00d204a01dc0088127000e005400e828d008a1744001800f00c6002c0128041002e1b0c1ce813f0206059200ec42306c5006e0078063000e03c407780ad034a063c0cd803f02be008200ac631001b0004014400b801e06b40154001803600040078009000e0052000c0010016003c0318009000e108c0208fa3051a14cc0d6802503fa04fc18c860f02ca07040928f488003002c00780630012001c00f801d0c8e000400680411f46083406a8533035a00940fe81f90432009c182803b0e4a00da00fc081010e00c40038093204a01cc824869120e900361b185bf001e008c015400b8012006c007811d001606b401288f7000e18c4006801f00c500c67fb8031001e018a018c38b070a0e345ea8b9f006206b4003818b028900c6018881d10261f941c6838b173e1be460a8363183605a43f5864718220afc51b9123043e02d4604809f08ed00c61c68c15070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28046 : (runProg 6 (evenMask 217) (s28046,get4 s28046 0) p28046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h34 h35 h60 h63 h64 h72 h80 h88 h98 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7493,(R u1 Z3 1)⟩,⟨Z724,(R Z5074 u20 20),Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R Z6767 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z173 72),Z4098,Z7723,(R u72 Z173 72)⟩,⟨Z1023,Z5226,Z1023,Z1023⟩,⟨(R Z1972 u98 98),Z5935,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6912,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4366 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5369 u20 20) u120 120),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2219,(R Z6186 u88 88),Z2219,Z2219⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7185,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z564,(R Z4927 u100 100),Z564,Z564⟩,⟨Z1419,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1419,Z1419⟩,⟨(R u109 Z2359 109),(R Z6452 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,Z7347,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7541,(R u65 Z30 65)⟩,⟨Z783,Z5121,Z783,Z783⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5759 u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2626 u99 99),(R Z6788 u80 80),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z267,Z4162,Z7833,Z267⟩,⟨(R u93 Z1070 93),Z5262,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨Z2859,Z6987,Z2859,Z2859⟩⟩,⟨⟨Z491,Z4446,Z491,Z491⟩,⟨Z1327,(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),Z1327,Z1327⟩,⟨(R u60 Z2258 60),Z6252,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3208 u128 128),Z7208,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z580,Z4967,Z580,Z580⟩,⟨Z1453,(R Z5608 u100 100),Z1453,Z1453⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,⟨Z3496,Z7395,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,Z7614,(R u65 Z63 65)⟩,⟨Z883,(R (R Z5153 u100 100) u120 120),Z883,Z883⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R Z5792 u103 103) u120 120),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2714 113),(R Z6822 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4246,Z300,Z300⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨(R u109 Z2110 109),Z6050,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R Z7075 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z509,(R (R Z4558 u100 100) u103 103),Z509,Z509⟩,⟨Z1368,(R Z5450 u120 120),Z1368,Z1368⟩,⟨(R u45 Z2307 45),(R Z6326 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3328,Z7269,Z3328,Z3328⟩⟩,⟨⟨Z605,Z5005,Z605,Z605⟩,⟨(R u93 Z1491 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),Z6666,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3560,(R (R Z7426 u80 80) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3879,(R Z7673 u88 88),(R u35 (R u1 Z104 1) 35)⟩,⟨(R Z959 u20 20),(R (R (R Z5189 u63 63) u120 120) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1838,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1838,Z1838⟩,⟨Z2778,Z6861,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z380 72),(R Z4306 u20 20),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1160,(R Z5334 u20 20),Z1160,Z1160⟩,⟨Z2174,Z6114,Z2174,Z2174⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7113 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z541,(R (R Z4706 u63 63) u127 127),Z541,Z541⟩,⟨Z1396,(R (R Z5502 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z7303 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5050 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2521 113),Z6726,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,(R Z7465 u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3684,(R Z7501 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z747,(R (R Z5078 u20 20) u100 100),Z747,Z747⟩,⟨(R u93 Z1591 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),Z6773,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z181,(R Z4108 u120 120),Z7804,Z181⟩,⟨Z1030,Z5240,Z1030,Z1030⟩,⟨(R u35 Z1978 35),Z5958,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u64 Z2845 64),(R Z6940 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z459,Z4388,Z459,Z459⟩,⟨Z1278,(R (R Z5375 u20 20) u100 100),Z1278,Z1278⟩,⟨(R Z2237 u99 99),Z6210,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7191 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z568,(R (R Z4936 u63 63) u127 127),Z568,Z568⟩,⟨(R u60 Z1426 60),Z5570,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2363 109),(R Z6472 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,Z7370,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7546,Z35⟩,⟨Z790,(R (R Z5137 u63 63) u127 127),Z790,Z790⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6793,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4176 u120 120),Z7838,(R u72 Z275 72)⟩,⟨(R u93 Z1083 93),(R Z5271 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2038,Z6010,Z2038,Z2038⟩,⟨(R u113 Z2927 113),Z7022,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,(R (R Z4466 u63 63) u127 127),Z497,Z497⟩,⟨Z1347,Z5422,Z1347,Z1347⟩,⟨Z2264,Z6274,Z2264,Z2264⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7224,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z584,Z4979,Z584,Z584⟩,⟨(R Z1463 u124 124),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2453,Z6608,Z2453,Z2453⟩,⟨Z3503,(R Z7403 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R Z7635 u88 88),(R u65 Z69 65)⟩,⟨Z920,Z5163,Z920,Z920⟩,⟨(R u35 (R u34 Z1821 34) 35),(R (R Z5801 u63 63) u127 127),(R u35 (R u34 Z1821 34) 35),(R u35 (R u34 Z1821 34) 35)⟩,⟨Z2748,(R Z6826 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z317,(R Z4260 u20 20),Z317,Z317⟩,⟨(R Z1143 u88 88),(R (R (R Z5309 u63 63) u120 120) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),Z6074,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2996 u124 124),Z7082,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z513,(R Z4608 u120 120),Z513,Z513⟩,⟨Z1375,(R Z5460 u120 120),Z1375,Z1375⟩,⟨(R u109 Z2314 109),(R Z6336 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7280,Z3339,Z3339⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5013 u100 100) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5653 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6678,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,(R (R Z7431 u80 80) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R Z7678 u88 88),(R u65 Z125 65)⟩,⟨Z968,(R Z5196 u20 20),Z968,Z968⟩,⟨(R Z1920 u103 103),(R Z5848 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),Z6869,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4318,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1191,(R (R Z5342 u20 20) u100 100),Z1191,Z1191⟩,⟨(R Z2184 u98 98),(R Z6124 u88 88),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7152,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z546,(R (R (R Z4718 u63 63) u120 120) u127 127),Z546,Z546⟩,⟨Z1405,Z5516,Z1405,Z1405⟩,⟨(R u45 Z2331 45),(R Z6404 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩,⟨⟨Z684,Z5058,Z684,Z684⟩,⟨(R u93 Z1530 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z6749 u80 80),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3613,(R Z7471 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7509 u88 88),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z5093,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1620,(R (R Z5737 u63 63) u127 127),Z1620,Z1620⟩,⟨(R u49 Z2590 49),Z6777,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4126 u20 20),Z7818,(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),(R Z5248 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u35 Z1989 35),Z5974,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u64 Z2849 64),Z6951,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z472,Z4416,Z472,Z472⟩,⟨(R u93 Z1292 93),(R (R Z5380 u20 20) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z6228,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7197 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z572,(R Z4941 u20 20),Z572,Z572⟩,⟨Z1440,(R (R Z5586 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2383 45),(R Z6480 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,Z7377,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3759,Z7557,(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z803 u8 8),Z5141,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u34 Z1729 34),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6802,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4192 u20 20),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1106,(R Z5281 u120 120),Z1106,Z1106⟩,⟨(R Z2053 u8 8),Z6020,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u60 Z2958 60),(R Z7038 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z501,(R Z4516 u100 100),Z501,Z501⟩,⟨Z1354,(R Z5433 u100 100),Z1354,Z1354⟩,⟨(R Z2291 u124 124),Z6288,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7233 u88 88),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z590,Z4984,Z590,Z590⟩,⟨(R u29 Z1483 29),(R Z5627 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2466,Z6630,Z2466,Z2466⟩,⟨Z3531,(R Z7408 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z7641 u88 88),(R u1 Z90 1)⟩,⟨Z926,Z5172,Z926,Z926⟩,⟨(R u35 Z1825 35),(R (R Z5816 u63 63) u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2755,Z6833,Z2755,Z2755⟩⟩,⟨⟨(R Z323 u8 8),(R Z4272 u20 20),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,(R (R Z5317 u20 20) u100 100),Z1148,Z1148⟩,⟨(R u34 Z2145 34),Z6082,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3015,Z7088,Z3015,Z3015⟩⟩,⟨⟨Z525,(R (R Z4633 u103 103) u120 120),Z525,Z525⟩,⟨Z1383,Z5474,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,Z7290,Z3353,Z3353⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5017 u100 100) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,Z5657,Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z6683,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,(R Z7438 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z4064,Z7705,Z141⟩,⟨Z979,(R (R (R Z5207 u20 20) u63 63) u127 127),Z979,Z979⟩,⟨(R u34 Z1937 34),(R (R Z5862 u63 63) u127 127),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2787,Z6875,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4332 u100 100),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R Z1197 u88 88),(R Z5352 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2188 u98 98),Z6148,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3061 60),Z7163,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z555,(R Z4905 u20 20),Z555,Z555⟩,⟨Z1409,(R (R Z5531 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2335 45),Z6424,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3413,Z7318,Z3413,Z3413⟩⟩,⟨⟨Z695,Z5064,Z695,Z695⟩,⟨(R u93 Z1534 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6756,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨Z3635,(R Z7476 u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,Z7516,(R u65 Z26 65)⟩,⟨Z776,Z5104,Z776,Z776⟩,⟨(R u64 Z1626 64),(R Z5748 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2605 113),(R Z6782 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4136,Z7823,(R u65 Z227 65)⟩,⟨(R Z1041 u88 88),(R Z5258 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u35 Z1996 35),(R Z5982 u88 88),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u64 Z2854 64),(R Z6974 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z483,(R Z4432 u100 100),Z483,Z483⟩,⟨Z1315,(R (R (R Z5402 u20 20) u63 63) u127 127),Z1315,Z1315⟩,⟨(R u60 Z2250 60),(R Z6246 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3183,Z7202,Z3183,Z3183⟩⟩,⟨⟨Z576,(R Z4956 u100 100),Z576,Z576⟩,⟨Z1445,(R (R Z5597 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2397 45),Z6508,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3488,Z7384,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R Z7571 u88 88),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5149 u100 100) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5781 u100 100),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2687 49),Z6813,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4202,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1114,(R (R Z5288 u103 103) u120 120),Z1114,Z1114⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6034,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2978,Z7054,Z2978,Z2978⟩⟩,⟨⟨Z505,Z4546,Z505,Z505⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R (R Z6302 u80 80) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨Z595,Z4997,Z595,Z595⟩,⟨(R u93 Z1487 93),Z5636,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6656,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3545,(R Z7419 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7665 u88 88),(R u1 Z100 1)⟩,⟨Z933,(R Z5179 u120 120),Z933,Z933⟩,⟨(R u34 Z1829 34),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2760,Z6857,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z331 72),(R Z4280 u20 20),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1154,(R Z5322 u20 20),Z1154,Z1154⟩,⟨(R u34 Z2156 34),Z6092,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7100,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z534,(R (R Z4670 u63 63) u127 127),Z534,Z534⟩,⟨Z1392,(R (R Z5484 u103 103) u120 120),Z1392,Z1392⟩,⟨(R u109 Z2322 109),Z6370,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3363,(R Z7299 u80 80),Z3363,Z3363⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5666 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3585,(R Z7442 u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4074,Z7714,(R Z165 u20 20)⟩,⟨Z988,Z5217,Z988,Z988⟩,⟨Z1954,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1954,Z1954⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6894,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4354 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1205,(R (R Z5363 u20 20) u100 100),Z1205,Z1205⟩,⟨(R u35 Z2204 35),Z6164,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7177,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z560,(R (R Z4920 u63 63) u127 127),Z560,Z560⟩,⟨Z1413,(R Z5538 u120 120),Z1413,Z1413⟩,⟨(R u45 Z2339 45),Z6434,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3433,(R Z7337 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z719 u80 80),(R Z5069 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),Z6761,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,(R Z7484 u80 80),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,Z7494,(R u1 Z4 1)⟩,⟨Z729,(R Z5075 u20 20),Z729,Z729⟩,⟨(R u93 Z1581 93),(R Z5725 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6768,Z2575,Z2575⟩⟩,⟨⟨Z175,Z4100,Z7725,Z175⟩,⟨Z1024,(R Z5227 u103 103),Z1024,Z1024⟩,⟨(R Z1973 u98 98),Z5939,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6918,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4368 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z5372 u20 20) u63 63) u127 127),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2222,(R Z6188 u88 88),Z2222,Z2222⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7188 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z565,(R Z4929 u103 103),Z565,Z565⟩,⟨(R u60 Z1420 60),(R (R Z5558 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2360 109),(R Z6462 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3455,Z7348,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7542,(R u65 Z31 65)⟩,⟨Z784,Z5125,Z784,Z784⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z5760 u63 63) u100 100) u127 127),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2628,(R Z6789 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z268 u8 8),Z4166,Z7834,(R Z268 u8 8)⟩,⟨(R u93 Z1076 93),(R Z5264 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2033,Z6004,Z2033,Z2033⟩,⟨(R u64 Z2860 64),Z7011,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z492,Z4450,Z492,Z492⟩,⟨Z1330,(R (R (R Z5417 u20 20) u63 63) u127 127),Z1330,Z1330⟩,⟨(R u60 Z2259 60),Z6262,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3209,Z7210,Z3209,Z3209⟩⟩,⟨⟨Z581,(R Z4969 u100 100),Z581,Z581⟩,⟨Z1456,(R Z5610 u100 100),Z1456,Z1456⟩,⟨Z2442,Z6528,Z2442,Z2442⟩,⟨Z3498,(R Z7398 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,Z7618,(R u65 Z64 65)⟩,⟨(R Z906 u20 20),(R (R (R Z5156 u63 63) u100 100) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2719 113),(R Z6823 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,(R (R Z4250 u63 63) u127 127),Z314,Z314⟩,⟨Z1131,(R (R Z5302 u63 63) u127 127),Z1131,Z1131⟩,⟨(R u109 Z2116 109),(R Z6054 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),(R Z7076 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z510,(R (R Z4560 u100 100) u103 103),Z510,Z510⟩,⟨Z1369,Z5455,Z1369,Z1369⟩,⟨(R u45 Z2308 45),(R Z6328 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3333,Z7272,Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z5008 u120 120),Z606,Z606⟩,⟨(R u93 Z1492 93),(R Z5648 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6668,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3561,(R (R Z7428 u80 80) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7674 u88 88),(R u65 Z115 65)⟩,⟨(R Z960 u20 20),(R (R Z5192 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1873 45),(R Z5839 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2780,Z6863,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z383 72),(R (R (R Z4310 u20 20) u63 63) u127 127),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1167,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1167,Z1167⟩,⟨Z2175,Z6118,Z2175,Z2175⟩,⟨(R u60 Z3054 60),(R Z7114 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z543,(R (R Z4708 u63 63) u127 127),Z543,Z543⟩,⟨Z1400,(R Z5504 u120 120),Z1400,Z1400⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R Z7305 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z671,(R (R (R Z5053 u63 63) u120 120) u127 127),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5691,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z6741,Z2522,Z2522⟩,⟨Z3594,(R Z7466 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R Z7504 u88 88),(R u65 Z19 65)⟩,⟨Z748,(R Z5081 u20 20),Z748,Z748⟩,⟨(R u93 Z1593 93),Z5732,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6774,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u72 Z184 72),Z4114,Z7806,(R u72 Z184 72)⟩,⟨Z1031,Z5242,Z1031,Z1031⟩,⟨(R u35 Z1982 35),Z5962,(R u35 Z1982 35),(R u35 Z1982 35)⟩,⟨Z2846,(R Z6941 u80 80),Z2846,Z2846⟩⟩,⟨⟨Z462,(R Z4390 u103 103),Z462,Z462⟩,⟨(R u93 Z1281 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2239 u99 99),Z6212,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7194 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z569,(R Z4937 u20 20),Z569,Z569⟩,⟨(R u60 Z1429 60),(R (R Z5576 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2364 109),(R Z6474 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,Z7371,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7547,(R u1 Z36 1)⟩,⟨Z796,(R Z5138 u100 100),Z796,Z796⟩,⟨(R u34 Z1723 34),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6794 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4182,Z7840,(R u72 Z276 72)⟩,⟨Z1091,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1091,Z1091⟩,⟨Z2042,Z6012,Z2042,Z2042⟩,⟨(R u113 Z2928 113),Z7027,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,Z4494,Z498,Z498⟩,⟨Z1348,(R Z5423 u103 103),Z1348,Z1348⟩,⟨Z2269,Z6278,Z2269,Z2269⟩,⟨(R u64 Z3279 64),(R Z7227 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z585,Z4980,Z585,Z585⟩,⟨(R Z1464 u124 124),(R Z5621 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u64 Z2454 64),Z6610,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3505,(R Z7404 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3823,(R Z7637 u88 88),(R Z87 u98 98)⟩,⟨Z921,(R (R Z5164 u63 63) u127 127),Z921,Z921⟩,⟨(R u35 (R u34 Z1822 34) 35),(R (R Z5806 u63 63) u127 127),(R u35 (R u34 Z1822 34) 35),(R u35 (R u34 Z1822 34) 35)⟩,⟨Z2749,(R Z6827 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z320,(R Z4261 u20 20),Z320,Z320⟩,⟨(R Z1144 u88 88),(R (R Z5312 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2133,Z6076,Z2133,Z2133⟩,⟨(R Z2998 u124 124),(R Z7083 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z518,Z4616,Z518,Z518⟩,⟨Z1377,(R Z5464 u100 100),Z1377,Z1377⟩,⟨(R u109 Z2315 109),(R Z6341 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3341,Z7281,Z3341,Z3341⟩⟩,⟨⟨(R Z613 u80 80),(R Z5014 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),Z5654,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6680,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3568,(R (R Z7432 u80 80) u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4058 u20 20),(R Z7679 u88 88),(R u65 Z126 65)⟩,⟨Z969,(R Z5197 u20 20),Z969,Z969⟩,⟨Z1924,(R (R (R Z5849 u63 63) u120 120) u127 127),Z1924,Z1924⟩,⟨(R Z2784 u120 120),Z6870,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4322,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1193,(R Z5345 u20 20),Z1193,Z1193⟩,⟨Z2185,Z6138,Z2185,Z2185⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7154,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z548,(R (R (R Z4720 u63 63) u120 120) u127 127),Z548,Z548⟩,⟨Z1406,(R Z5524 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6408,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3384,Z7312,Z3384,Z3384⟩⟩,⟨⟨Z685,Z5059,Z685,Z685⟩,⟨(R u93 Z1531 93),(R Z5703 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z6750,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R Z7472 u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7510 u88 88),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z5097,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1623,(R Z5739 u120 120),Z1623,Z1623⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z6779 u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z218,(R Z4128 u20 20),Z7819,Z218⟩,⟨(R Z1038 u88 88),Z5253,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 Z1990 35),Z5976,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2850,Z6954,Z2850,Z2850⟩⟩,⟨⟨Z475,(R (R Z4418 u63 63) u127 127),Z475,Z475⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2245 60),(R Z6235 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7198 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,(R (R Z4942 u20 20) u100 100),Z573,Z573⟩,⟨Z1441,Z5587,Z1441,Z1441⟩,⟨(R u45 Z2386 45),(R Z6484 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3469,Z7379,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7558,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5142,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5774 u100 100),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6803,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4194,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨(R Z2055 u8 8),Z6022,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z2959 60),Z7039,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z502,(R Z4524 u103 103),Z502,Z502⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6294 u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7234 u88 88),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z591,(R (R Z4990 u63 63) u127 127),Z591,Z591⟩,⟨(R u93 Z1484 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2472,Z6632,Z2472,Z2472⟩,⟨Z3540,(R Z7409 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7660 u88 88),(R u1 Z91 1)⟩,⟨Z930,(R Z5174 u120 120),Z930,Z930⟩,⟨(R u35 Z1826 35),(R (R Z5819 u103 103) u120 120),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2757,Z6834,Z2757,Z2757⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4274 u20 20) u100 100),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1149,(R Z5318 u20 20),Z1149,Z1149⟩,⟨(R u34 Z2150 34),Z6086,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩,⟨⟨Z528,(R (R Z4636 u103 103) u120 120),Z528,Z528⟩,⟨Z1388,(R Z5477 u120 120),Z1388,Z1388⟩,⟨(R u109 Z2319 109),(R Z6354 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3355,(R Z7293 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z618,(R Z5019 u100 100),Z618,Z618⟩,⟨(R u29 Z1502 29),Z5661,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z6684,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,(R Z7439 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4065,Z7706,(R (R Z162 u8 8) u20 20)⟩,⟨Z983,Z5209,Z983,Z983⟩,⟨(R u34 Z1942 34),(R Z5864 u120 120),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2797,Z6876,Z2797,Z2797⟩⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨(R Z1198 u88 88),(R (R Z5353 u20 20) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R u60 Z3062 60),Z7165,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z556,Z4906,Z556,Z556⟩,⟨Z1410,(R Z5532 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R Z7320 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z696,(R Z5065 u103 103),Z696,Z696⟩,⟨(R u93 Z1535 93),(R Z5712 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z6757,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7477 u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7517,(R u65 Z27 65)⟩,⟨Z778,(R Z5111 u120 120),Z778,Z778⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5749 u63 63) u120 120) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z6785 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,Z7825,(R u65 Z233 65)⟩,⟨Z1042,Z5259,Z1042,Z1042⟩,⟨Z2001,(R Z5984 u88 88),Z2001,Z2001⟩,⟨(R u64 Z2855 64),(R Z6976 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z486,Z4434,Z486,Z486⟩,⟨Z1321,(R (R Z5404 u20 20) u120 120),Z1321,Z1321⟩,⟨Z2251,(R Z6247 u88 88),Z2251,Z2251⟩,⟨(R Z3205 u128 128),(R Z7203 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z577,Z4957,Z577,Z577⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨(R u109 Z2409 109),Z6512,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,Z7386,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3794,(R Z7576 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5150 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u35 Z1770 35),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 Z2688 49),Z6815,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4224 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1117,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1117,Z1117⟩,⟨(R u45 Z2084 45),Z6038,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R Z7068 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z506,(R (R Z4550 u63 63) u127 127),Z506,Z506⟩,⟨Z1359,Z5443,Z1359,Z1359⟩,⟨(R u45 Z2298 45),(R Z6306 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,Z7243,Z3320,Z3320⟩⟩,⟨⟨Z599,(R (R Z5001 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1488 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6658,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3546,(R Z7420 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3876,(R Z7667 u88 88),(R u35 (R u1 Z101 1) 35)⟩,⟨Z934,(R (R Z5182 u63 63) u127 127),Z934,Z934⟩,⟨(R u34 Z1830 34),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2768,Z6858,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z332 72),(R Z4286 u20 20),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1155,(R Z5329 u20 20),Z1155,Z1155⟩,⟨Z2159,Z6094,Z2159,Z2159⟩,⟨(R Z3049 u124 124),(R Z7107 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z536,(R (R Z4690 u63 63) u127 127),Z536,Z536⟩,⟨Z1393,(R Z5490 u120 120),Z1393,Z1393⟩,⟨(R u109 Z2323 109),Z6371,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3366,(R Z7300 u80 80),Z3366,Z3366⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5041 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),Z6704,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3586,(R Z7462 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4084 u100 100),Z7716,(R (R Z166 u8 8) u20 20)⟩,⟨Z1017,(R Z5218 u120 120),Z1017,Z1017⟩,⟨Z1960,Z5879,Z1960,Z1960⟩,⟨(R (R Z2835 u120 120) u127 127),Z6895,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z429,(R Z4356 u120 120),Z429,Z429⟩,⟨Z1210,(R Z5364 u20 20),Z1210,Z1210⟩,⟨(R u35 Z2209 35),Z6172,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u60 Z3066 60),Z7181,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z561,(R Z4921 u20 20),Z561,Z561⟩,⟨Z1414,(R (R Z5541 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z6436,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R Z7339 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z720 u80 80),Z5071,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5717 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R Z6764 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,(R Z7486 u80 80),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7495,(R u1 Z8 1)⟩,⟨Z745,(R Z5076 u20 20),Z745,Z745⟩,⟨(R u93 Z1582 93),(R Z5727 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6771,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4102,Z7797,(R u72 Z178 72)⟩,⟨Z1025,(R (R Z5234 u63 63) u127 127),Z1025,Z1025⟩,⟨(R Z1975 u98 98),Z5947,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u64 Z2842 64),(R Z6932 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4380,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5373 u20 20) u100 100),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2225,Z6202,Z2225,Z2225⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7189 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z566,Z4932,Z566,Z566⟩,⟨(R u60 Z1423 60),(R Z5560 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2361 109),(R Z6468 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,Z7349,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7543,(R u65 Z32 65)⟩,⟨Z787,(R (R Z5126 u63 63) u127 127),Z787,Z787⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5762 u100 100) u103 103),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u60 Z2645 60),(R Z6790 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z269 u8 8),Z4170,Z7835,(R Z269 u8 8)⟩,⟨(R u93 Z1077 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2035,Z6006,Z2035,Z2035⟩,⟨Z2893,Z7012,Z2893,Z2893⟩⟩,⟨⟨Z495,(R Z4454 u120 120),Z495,Z495⟩,⟨Z1337,Z5419,Z1337,Z1337⟩,⟨(R u60 Z2261 60),Z6270,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7212,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z582,(R Z4971 u103 103),Z582,Z582⟩,⟨Z1460,(R Z5612 u100 100),Z1460,Z1460⟩,⟨(R u64 Z2447 64),Z6604,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3500,(R (R Z7399 u80 80) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,Z7623,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R Z5157 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u35 (R u34 Z1819 34) 35),(R Z5798 u120 120),(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,⟨Z2731,(R Z6824 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z315,(R Z4254 u20 20),Z315,Z315⟩,⟨Z1140,(R (R Z5306 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z6058,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),(R Z7078 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z511,(R (R (R Z4586 u63 63) u100 100) u127 127),Z511,Z511⟩,⟨Z1370,(R Z5456 u103 103),Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R Z6330 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3335,Z7278,Z3335,Z3335⟩⟩,⟨⟨Z607,Z5010,Z607,Z607⟩,⟨(R u93 Z1493 93),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6674,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,(R (R Z7429 u80 80) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R Z7675 u88 88),(R u65 Z116 65)⟩,⟨Z962,(R Z5194 u20 20),Z962,Z962⟩,⟨(R u45 Z1886 45),Z5845,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2781 u120 120),Z6864,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4314,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1172,(R Z5340 u20 20),Z1172,Z1172⟩,⟨Z2178,Z6120,Z2178,Z2178⟩,⟨(R u60 Z3055 60),(R Z7116 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z544,(R Z4714 u120 120),Z544,Z544⟩,⟨Z1401,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1401,Z1401⟩,⟨Z2329,Z6390,Z2329,Z2329⟩,⟨Z3375,Z7307,Z3375,Z3375⟩⟩,⟨⟨Z682,(R (R Z5056 u63 63) u127 127),Z682,Z682⟩,⟨(R u93 Z1528 93),Z5693,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z6742,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,(R Z7468 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7505 u88 88),(R u65 Z20 65)⟩,⟨Z750,(R (R (R Z5087 u20 20) u63 63) u127 127),Z750,Z750⟩,⟨(R Z1604 u127 127),(R Z5734 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2588 49),Z6775,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4118 u63 63) u127 127),Z7810,(R Z191 u100 100)⟩,⟨Z1035,Z5245,Z1035,Z1035⟩,⟨(R u35 Z1983 35),Z5966,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2847,(R Z6944 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z466,(R Z4392 u103 103),Z466,Z466⟩,⟨(R u93 Z1286 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2240 u99 99),Z6214,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7195 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z570,(R Z4939 u20 20),Z570,Z570⟩,⟨(R u60 Z1432 60),(R (R Z5580 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2365 109),(R Z6478 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,Z7373,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7550,(R u1 Z37 1)⟩,⟨(R Z798 u8 8),Z5139,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u34 Z1725 34),(R Z5769 u100 100),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6798,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4186 u63 63) u127 127),Z7844,(R u72 Z277 72)⟩,⟨Z1095,(R Z5277 u103 103),Z1095,Z1095⟩,⟨Z2044,Z6014,Z2044,Z2044⟩,⟨(R u113 Z2933 113),Z7028,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,(R (R Z4510 u63 63) u127 127),Z499,Z499⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨Z2275,Z6280,Z2275,Z2275⟩,⟨(R u64 Z3280 64),(R Z7230 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z588,(R Z4981 u100 100),Z588,Z588⟩,⟨(R Z1465 u124 124),Z5623,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u64 Z2455 64),Z6614,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3506,(R Z7405 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7638 u88 88),Z88⟩,⟨Z922,(R (R Z5168 u103 103) u120 120),Z922,Z922⟩,⟨(R u35 Z1823 35),(R (R Z5810 u63 63) u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2750,Z6831,Z2750,Z2750⟩⟩,⟨⟨(R Z321 u8 8),(R Z4262 u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1145 u88 88),(R Z5313 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨Z519,(R (R Z4618 u63 63) u127 127),Z519,Z519⟩,⟨Z1380,(R Z5466 u100 100),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6343 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨(R Z614 u80 80),(R Z5015 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5655 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6681,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3569,(R Z7436 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u20 20),(R Z7680 u88 88),(R u65 Z128 65)⟩,⟨Z970,(R (R Z5198 u20 20) u100 100),Z970,Z970⟩,⟨(R u34 Z1931 34),(R (R Z5856 u63 63) u127 127),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2785,Z6872,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4328,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R Z1195 u88 88),(R Z5347 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2186 u98 98),Z6144,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7158,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z550,(R (R Z4730 u63 63) u127 127),Z550,Z550⟩,⟨Z1407,Z5526,Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z6418,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,Z7313,Z3385,Z3385⟩⟩,⟨⟨Z686,Z5062,Z686,Z686⟩,⟨(R u93 Z1532 93),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6751,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3632,(R Z7474 u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7514,(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R Z5098 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u64 Z1624 64),(R (R Z5742 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2602 113),(R Z6780 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4130,Z7820,(R u65 Z221 65)⟩,⟨Z1039,(R Z5254 u120 120),Z1039,Z1039⟩,⟨(R u35 Z1994 35),Z5978,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R u64 Z2851 64),Z6956,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z478,Z4422,Z478,Z478⟩,⟨Z1304,(R (R (R Z5389 u20 20) u63 63) u127 127),Z1304,Z1304⟩,⟨Z2246,Z6242,Z2246,Z2246⟩,⟨Z3158,(R Z7199 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z574,(R (R Z4944 u20 20) u103 103),Z574,Z574⟩,⟨Z1442,(R Z5588 u100 100),Z1442,Z1442⟩,⟨(R u45 Z2393 45),(R Z6486 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3470,Z7381,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,Z7559,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5144 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5777 u100 100),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2681,Z6810,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z286 72),Z4196,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1108,(R (R Z5284 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2056 u8 8),Z6024,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z2962 60),Z7047,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z503,Z4532,Z503,Z503⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6298 u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3317,(R Z7235 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z593,Z4991,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5632,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2483 u80 80),Z6644,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3542,(R (R Z7411 u80 80) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3868,(R Z7661 u88 88),(R u35 (R u1 Z92 1) 35)⟩,⟨Z931,Z5176,Z931,Z931⟩,⟨(R u35 Z1827 35),(R Z5821 u103 103),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2758,Z6835,Z2758,Z2758⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4276 u20 20) u100 100),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1151,(R (R Z5319 u20 20) u103 103),Z1151,Z1151⟩,⟨(R u34 Z2151 34),Z6088,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7092,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R (R (R Z4646 u63 63) u103 103) u127 127),Z531,Z531⟩,⟨Z1390,Z5479,Z1390,Z1390⟩,⟨(R u109 Z2320 109),Z6358,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z7295 u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),Z6692,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,(R Z7440 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4066,Z7708,(R Z163 u8 8)⟩,⟨Z985,Z5211,Z985,Z985⟩,⟨(R u34 Z1943 34),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2803,Z6878,Z2803,Z2803⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1199 u88 88),(R (R Z5359 u20 20) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u35 Z2197 35),Z6154,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7168,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z557,Z4910,Z557,Z557⟩,⟨Z1411,(R Z5534 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z6428,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3427,Z7321,Z3427,Z3427⟩⟩,⟨⟨Z714,Z5066,Z714,Z714⟩,⟨(R u93 Z1536 93),(R (R Z5713 u100 100) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6759,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3641,(R Z7479 u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,Z7539,(R u65 Z28 65)⟩,⟨Z780,Z5116,Z780,Z780⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5752 u63 63) u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2614 113),(R Z6786 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z4142,Z7828,Z244⟩,⟨(R u29 Z1044 29),(R Z5260 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u64 Z2857 64),(R Z6979 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z488,(R Z4438 u103 103),Z488,Z488⟩,⟨Z1322,(R (R (R Z5407 u20 20) u63 63) u127 127),Z1322,Z1322⟩,⟨(R u60 Z2252 60),(R Z6248 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3206 u128 128),Z7204,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z578,Z4961,Z578,Z578⟩,⟨Z1450,Z5606,Z1450,Z1450⟩,⟨(R u109 Z2412 109),Z6514,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,Z7390,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3799,Z7581,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5151 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u35 (R Z1787 u33 33) 35),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2708 113),(R Z6818 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z4232,Z291,Z291⟩,⟨Z1119,Z5296,Z1119,Z1119⟩,⟨(R u45 Z2089 45),(R Z6042 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2989,(R Z7069 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z507,(R (R Z4552 u63 63) u127 127),Z507,Z507⟩,⟨Z1360,(R Z5444 u100 100),Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R Z6308 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,Z7244,Z3321,Z3321⟩⟩,⟨⟨Z600,(R Z5002 u100 100),Z600,Z600⟩,⟨(R u93 Z1489 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6660,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3547,(R Z7421 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R Z7668 u88 88),(R u1 Z102 1)⟩,⟨Z936,(R (R Z5186 u63 63) u127 127),Z936,Z936⟩,⟨(R u34 Z1832 34),(R (R Z5833 u103 103) u120 120),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2769,Z6859,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z334 72),(R Z4294 u20 20),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1156,(R (R Z5330 u20 20) u100 100),Z1156,Z1156⟩,⟨Z2165,Z6096,Z2165,Z2165⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7111 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z538,(R (R Z4692 u63 63) u127 127),Z538,Z538⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨(R u109 Z2324 109),Z6372,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3368,(R Z7301 u80 80),Z3368,Z3368⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5042,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2518 113),(R Z6719 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R Z7463 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4092 u103 103),Z7718,(R (R Z167 u8 8) u20 20)⟩,⟨Z1018,Z5220,Z1018,Z1018⟩,⟨Z1966,Z5899,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6902 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1216,(R Z5366 u20 20),Z1216,Z1216⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z7182,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z562,Z4922,Z562,Z562⟩,⟨Z1416,(R (R Z5547 u100 100) u120 120),Z1416,Z1416⟩,⟨(R u109 Z2357 109),Z6440,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,(R Z7341 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5072 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z5719,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),Z6765,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3647,(R Z7489 u88 88),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3682,Z7499,(R u1 Z12 1)⟩,⟨Z746,(R Z5077 u20 20),Z746,Z746⟩,⟨(R u93 Z1590 93),(R (R Z5728 u103 103) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6772,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4106 u120 120),Z7803,(R u72 Z179 72)⟩,⟨Z1029,Z5236,Z1029,Z1029⟩,⟨(R Z1976 u98 98),Z5954,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2844,(R (R Z6934 u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z455,(R Z4384 u100 100),Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2236 u99 99),Z6208,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u60 Z3072 60),(R (R Z7190 u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z567,(R Z4933 u120 120),Z567,Z567⟩,⟨Z1425,(R (R Z5562 u103 103) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2362 109),(R Z6470 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7351,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,Z7544,(R u65 Z34 65)⟩,⟨Z789,Z5132,Z789,Z789⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5763 u100 100) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2651 u20 20),(R Z6791 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4174 u120 120),Z7837,(R Z270 u8 8)⟩,⟨(R u93 Z1082 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2036,Z6008,Z2036,Z2036⟩,⟨(R u113 Z2921 113),Z7016,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,Z4462,Z496,Z496⟩,⟨Z1343,(R Z5421 u100 100),Z1343,Z1343⟩,⟨(R u60 Z2262 60),Z6272,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7216,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z583,(R (R Z4978 u63 63) u127 127),Z583,Z583⟩,⟨(R Z1462 u124 124),(R Z5615 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2450,Z6606,Z2450,Z2450⟩,⟨Z3501,(R Z7400 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,Z7625,(R u65 Z67 65)⟩,⟨Z908,(R Z5161 u120 120),Z908,Z908⟩,⟨(R u35 (R u34 Z1820 34) 35),Z5800,(R u35 (R u34 Z1820 34) 35),(R u35 (R u34 Z1820 34) 35)⟩,⟨Z2734,(R Z6825 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z316,(R Z4256 u20 20),Z316,Z316⟩,⟨(R Z1142 u88 88),(R Z5308 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),(R Z7080 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,(R (R (R Z4588 u63 63) u100 100) u127 127),Z512,Z512⟩,⟨Z1374,Z5459,Z1374,Z1374⟩,⟨(R u109 Z2313 109),(R Z6334 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,Z7279,Z3337,Z3337⟩⟩,⟨⟨Z611,(R (R Z5011 u63 63) u127 127),Z611,Z611⟩,⟨(R u93 Z1494 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6676,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,(R (R Z7430 u80 80) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R Z7676 u88 88),(R u65 Z117 65)⟩,⟨Z967,(R Z5195 u20 20),Z967,Z967⟩,⟨(R u109 Z1906 109),(R (R Z5846 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2782 u120 120),Z6865,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4316,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1186,(R Z5341 u20 20),Z1186,Z1186⟩,⟨(R Z2183 u98 98),(R Z6122 u88 88),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u60 Z3056 60),Z7122,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z545,(R Z4716 u120 120),Z545,Z545⟩,⟨Z1403,(R (R Z5508 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u45 Z2330 45),(R Z6402 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,(R Z7308 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z5057 u20 20),Z683,Z683⟩,⟨(R u93 Z1529 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),Z6748,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,(R Z7469 u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7506 u88 88),(R u65 Z21 65)⟩,⟨Z767,Z5088,Z767,Z767⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6776,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z194,Z4122,Z7813,Z194⟩,⟨(R Z1036 u88 88),(R (R Z5246 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u35 Z1984 35),(R Z5970 u80 80),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u64 Z2848 64),Z6948,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z471,Z4404,Z471,Z471⟩,⟨(R u93 Z1287 93),(R (R (R Z5378 u20 20) u100 100) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2241 u99 99),Z6218,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7196 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z571,(R Z4940 u20 20),Z571,Z571⟩,⟨(R Z1434 u20 20),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2382,(R Z6479 u88 88),Z2382,Z2382⟩,⟨Z3464,Z7375,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,Z7552,(R u1 Z38 1)⟩,⟨(R Z802 u8 8),(R Z5140 u103 103),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u34 Z1727 34),(R Z5772 u100 100),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6801,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z282,(R Z4190 u20 20),Z7846,Z282⟩,⟨Z1096,Z5279,Z1096,Z1096⟩,⟨Z2047,Z6016,Z2047,Z2047⟩,⟨Z2946,Z7029,Z2946,Z2946⟩⟩,⟨⟨Z500,(R (R Z4512 u63 63) u127 127),Z500,Z500⟩,⟨Z1353,(R Z5427 u120 120),Z1353,Z1353⟩,⟨Z2281,Z6284,Z2281,Z2281⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7232 u88 88),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z589,Z4982,Z589,Z589⟩,⟨(R u29 Z1473 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2457,Z6622,Z2457,Z2457⟩,⟨Z3528,(R Z7406 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R Z7639 u88 88),(R u1 Z89 1)⟩,⟨Z923,(R (R (R Z5171 u63 63) u103 103) u127 127),Z923,Z923⟩,⟨(R u35 Z1824 35),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2754,Z6832,Z2754,Z2754⟩⟩,⟨⟨(R Z322 u8 8),(R Z4266 u20 20),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5316 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u34 Z2144 34),Z6080,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u60 Z3009 60),Z7087,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z522,(R Z4632 u103 103),Z522,Z522⟩,⟨Z1381,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R Z6344 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨(R Z616 u80 80),(R Z5016 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1499 93),Z5656,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z6682,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R Z7437 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4062,(R Z7683 u88 88),(R Z139 u99 99)⟩,⟨Z972,(R (R Z5204 u20 20) u120 120),Z972,Z972⟩,⟨(R u34 Z1936 34),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2786 u120 120),Z6874,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4330 u100 100),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R (R (R Z5351 u20 20) u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2187 u98 98),Z6146,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z3060 60),Z7159,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z551,(R (R Z4732 u63 63) u127 127),Z551,Z551⟩,⟨Z1408,Z5527,Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z6420,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3410,Z7314,Z3410,Z3410⟩⟩,⟨⟨Z694,(R Z5063 u100 100),Z694,Z694⟩,⟨(R u93 Z1533 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),Z6753,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R Z7475 u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7515,(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R (R Z5101 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u64 Z1625 64),(R (R Z5746 u63 63) u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2603 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4132,Z7821,(R u65 Z226 65)⟩,⟨(R Z1040 u88 88),(R (R Z5257 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1995 35),Z5980,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2853,(R Z6971 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z481,(R Z4430 u100 100),Z481,Z481⟩,⟨Z1307,(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),Z1307,Z1307⟩,⟨Z2249,Z6244,Z2249,Z2249⟩,⟨(R u64 Z3169 64),(R Z7200 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z575,(R (R (R Z4951 u20 20) u63 63) u127 127),Z575,Z575⟩,⟨Z1444,Z5593,Z1444,Z1444⟩,⟨(R u45 Z2395 45),(R Z6488 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3471,Z7383,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3767,(R Z7567 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5147 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2682 49),Z6811,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4200,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1111,(R Z5286 u103 103),Z1111,Z1111⟩,⟨(R u72 Z2071 72),Z6030,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2965,Z7050,Z2965,Z2965⟩⟩,⟨⟨Z504,(R Z4538 u120 120),Z504,Z504⟩,⟨Z1357,(R Z5439 u120 120),Z1357,Z1357⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6300 u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨Z594,(R Z4992 u100 100),Z594,Z594⟩,⟨(R u93 Z1486 93),Z5633,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6654,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3543,(R Z7416 u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R Z7662 u88 88),(R u1 Z99 1)⟩,⟨Z932,(R (R Z5177 u63 63) u127 127),Z932,Z932⟩,⟨(R u35 Z1828 35),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2759,Z6837,Z2759,Z2759⟩⟩,⟨⟨(R u72 Z329 72),(R Z4278 u20 20),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1153,(R Z5320 u20 20),Z1153,Z1153⟩,⟨(R u34 Z2154 34),Z6090,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7093,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z533,Z4666,Z533,Z533⟩,⟨Z1391,(R (R Z5480 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u109 Z2321 109),Z6369,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z7296 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5028 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5664 u100 100) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3582,(R Z7441 u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4070,Z7712,(R (R Z164 u8 8) u20 20)⟩,⟨Z986,Z5213,Z986,Z986⟩,⟨Z1948,(R (R Z5868 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2810,Z6879,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z420 1),(R Z4340 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1203,(R (R (R Z5362 u20 20) u63 63) u127 127),Z1203,Z1203⟩,⟨(R u35 Z2198 35),Z6156,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7173 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z559,(R Z4911 u100 100),Z559,Z559⟩,⟨Z1412,Z5537,Z1412,Z1412⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3432,(R Z7332 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z718 u80 80),Z5067,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R Z5715 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z6760,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R Z7481 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,Z7540,(R u65 Z29 65)⟩,⟨Z781,(R Z5117 u100 100),Z781,Z781⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5754 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2616 113),(R Z6787 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,(R Z4160 u103 103),Z7830,Z247⟩,⟨(R u29 Z1056 29),Z5261,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2031,Z5988,Z2031,Z2031⟩,⟨(R u64 Z2858 64),Z6986,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z489,Z4442,Z489,Z489⟩,⟨Z1323,(R (R (R Z5411 u20 20) u63 63) u127 127),Z1323,Z1323⟩,⟨(R u60 Z2254 60),Z6251,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3207 u128 128),Z7207,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z579,(R (R Z4965 u63 63) u127 127),Z579,Z579⟩,⟨Z1451,(R (R Z5607 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z6518,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3495,Z7393,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,Z7612,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5152 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u35 (R Z1788 u33 33) 35),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2713 113),(R Z6821 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,(R Z4240 u120 120),Z298,Z298⟩,⟨Z1120,(R (R Z5297 u63 63) u127 127),Z1120,Z1120⟩,⟨(R u45 Z2090 45),Z6046,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2990,(R (R Z7070 u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z508,(R Z4556 u100 100),Z508,Z508⟩,⟨Z1362,Z5445,Z1362,Z1362⟩,⟨(R u45 Z2304 45),(R Z6318 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3325,Z7266,Z3325,Z3325⟩⟩,⟨⟨Z601,(R Z5004 u103 103),Z601,Z601⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3550,(R (R Z7423 u80 80) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3878,(R Z7669 u88 88),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z957 u20 20),(R Z5188 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u34 Z1834 34),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2770,Z6860,Z2770,Z2770⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4298 u20 20) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1158,(R (R Z5332 u20 20) u103 103),Z1158,Z1158⟩,⟨Z2166,(R Z6110 u80 80),Z2166,Z2166⟩,⟨(R Z3051 u127 127),(R Z7112 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z539,Z4702,Z539,Z539⟩,⟨Z1395,(R (R Z5498 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u109 Z2325 109),Z6378,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3370,(R Z7302 u80 80),Z3370,Z3370⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5046 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5682 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6723,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R Z7464 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4094,Z7719,(R u72 Z172 72)⟩,⟨Z1019,Z5224,Z1019,Z1019⟩,⟨(R Z1971 u98 98),Z5923,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6905 u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5368 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2218,Z6184,Z2218,Z2218⟩,⟨(R u60 Z3068 60),Z7183,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z563,Z4923,Z563,Z563⟩,⟨(R u60 Z1417 60),(R Z5549 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2358 109),Z6444,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,Z7346,Z3452,Z3452⟩⟩,⟨⟨Z722,(R Z5073 u20 20),Z722,Z722⟩,⟨(R u29 Z1567 29),(R Z5721 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z6766,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3649,Z7490,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28046 ok28046)
