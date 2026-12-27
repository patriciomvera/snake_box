import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s17101 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 112161729380396) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1507384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101304989) (lf 3383707)) (node (node (lf 3020136461) (lf 123158993305676) (lf 3020136461) (lf 3020136461)) (node (lf 12685058221) (lf 134154915053656) (lf 12685058221) (lf 12685058221)) (lf 6912794663) (lf 116559171977288)) (node (node (lf 7822230220957885309074) (lf 101164197019656) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 57729796874249) (lf 16443416757) (lf 123155503644696)) (node (node (lf 999903581552427150) (lf 107761669537806) (lf 999903581552427150) (lf 999903581552427150)) (lf 9003002018649834406084) (lf 3309863) (lf 95668115193886))) (node (node (node (lf 2483200005) (lf 105564793733166) (lf 2483200005) (lf 2483200005)) (node (lf 101716973740197) (lf 118760409858116) (lf 101716973740197) (lf 101716973740197)) (lf 15101321431) (lf 918841536836894748)) (node (node (lf 918828892453707908) (lf 7896161332227578953792) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 17114325151) (lf 8560262142076933308496) (lf 17114325151) (lf 17114325151)) (lf 16040960235) (lf 702645109585575960)) (node (node (lf 963857191877664902) (lf 7969885227341442498568) (lf 963857191877664902) (lf 963857191877664902)) (lf 130305886822541) (lf 16443580601) (lf 7084261378811794538524)) (node (node (lf 8412490009117514285188) (lf 134150351650836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 119311441748167) (lf 3522881) (lf 864777994706092062))) (node (node (node (lf 4764917767) (lf 9371900848231422787630) (lf 4764917767) (lf 4764917767)) (node (lf 1405154423310975000) (lf 7969741127546529169444) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 123709823844560) (lf 918828892922937388)) (node (node (lf 5435940873) (lf 81372987424776) (lf 5435940873) (lf 5435940873)) (lf 97926681115941660810297348) (lf 8523735087) (lf 7084306412609045069848)) (node (node (lf 119307280507029) (lf 1146892) (lf 119307280507029) (lf 119307280507029)) (lf 1712209) (lf 1148553160883421374) (lf 7084360458003596869660)) (node (node (lf 57727112241161) (lf 101165136543766) (lf 57727112241161) (lf 57727112241161)) (lf 53332287348809) (lf 3424597) (lf 9371954882630858309662))) (node (node (node (lf 40134926082057) (lf 7896125296833490157620) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564851) (lf 108863999754296) (lf 1564851) (lf 1564851)) (lf 7047258149) (lf 13691805772)) (node (node (lf 46732801155093) (lf 90169080578056) (lf 46732801155093) (lf 46732801155093)) (lf 48933166964805) (lf 15973810384) (lf 7527055291976643887128)) (node (node (lf 103364630315148) (lf 9076473702282449567758) (lf 103364630315148) (lf 103364630315148)) (lf 16309215443) (lf 3391773) (lf 7822338307344378200092)) (node (node (lf 11611234443) (lf 8560172038198548529174) (lf 11611234443) (lf 11611234443)) (lf 123709622493337) (lf 3514795) (lf 7896071247040891846696)))) (node (node (node (node (lf 1597573) (lf 7822284272944942678060) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 1769560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1008927826794610844) (lf 10939990040)) (node (node (lf 95118293049483) (lf 123159664394326) (lf 95118293049483) (lf 95118293049483)) (node (lf 1564735) (lf 8560226100085774745656) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 963882483530252364)) (node (node (lf 1237015) (lf 118756383326216) (lf 1237015) (lf 1237015)) (lf 13758980235) (lf 16577880279) (lf 9371810764144247308312)) (node (node (lf 1368227) (lf 7969885230639977381902) (lf 1368227) (lf 1368227)) (lf 9003002018649834291348) (lf 3506477) (lf 8264925058224903012382))) (node (node (node (lf 10000343173) (lf 123156980039726) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025301) (lf 118760544075846) (lf 134702591025301) (lf 134702591025301)) (lf 14967038111) (lf 774708756708950046)) (node (node (lf 385039) (lf 1144030862041055304) (lf 385039) (lf 385039)) (lf 106115624304824) (lf 1071986469458493610) (lf 8264843990133075312664)) (node (node (lf 31337759301653) (lf 7969930263337716285448) (lf 31337759301653) (lf 31337759301653)) (lf 8707854109071898132620) (lf 135256306679992) (lf 9371657643955939688476)) (node (node (lf 96218610196615) (lf 101165002326036) (lf 96218610196615) (lf 96218610196615)) (lf 135804116164759) (lf 3162439) (lf 8265006123018195828766))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (node (lf 12416622761) (lf 134151425392676) (lf 12416622761) (lf 12416622761)) (lf 1876163) (lf 1144021519279570988)) (node (node (lf 1225023080049508360) (lf 7674512142180183867400) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 954875284410613892) (lf 16040911023) (lf 9371702677753190219800)) (node (node (lf 119307280490633) (lf 114358605185036) (lf 119307280490633) (lf 119307280490633)) (lf 6510223433) (lf 3482023) (lf 8264952078723155656732)) (node (node (lf 101716168335525) (lf 118757322850326) (lf 101716168335525) (lf 101716168335525)) (lf 53332287332377) (lf 3211609) (lf 7084333443002902364200))) (node (node (node (lf 756688309476966532) (lf 12885491776) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362575925) (lf 114362363281476) (lf 4362575925) (lf 4362575925)) (lf 15906709733) (lf 17046986878)) (node (node (lf 99516339626131) (lf 107761266884616) (lf 99516339626131) (lf 99516339626131)) (lf 57729796874311) (lf 16443662547) (lf 9371729699350954491928)) (node (node (lf 990895282651824268) (lf 107761669537806) (lf 990895282651824268) (lf 990895282651824268)) (lf 64327135043605) (lf 3522845) (lf 9371954881531346681884)) (node (node (lf 8633859947400709554314) (lf 8560262110191096102934) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 778315) (lf 3342697) (lf 8265060171711282511912)))) (node (node (node (node (lf 1597575) (lf 1008900880974020652) (lf 1597575) (lf 1597575)) (node (lf 1071961176664227982) (lf 2015350) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8523620447) (lf 918841536568459288)) (node (node (lf 112710479093893) (lf 954868679756546112) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243487) (lf 8560226106682844512324) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 1144037461594194016)) (node (node (lf 87421443301511) (lf 7674674271766769500168) (lf 87421443301511) (lf 87421443301511)) (lf 12249124497688531386380) (lf 1144050111280365782) (lf 7896125281440327368728)) (node (node (lf 29140078370853) (lf 7674521155976508391444) (lf 29140078370853) (lf 29140078370853)) (lf 65426915254343) (lf 3506479) (lf 9371756724247253647390))) (node (node (node (lf 11074117765) (lf 7822284274044454305838) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 134153707094086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585320401457315920) (lf 864780749256523806)) (node (node (lf 783713206178758790) (lf 9371909871923351961676) (lf 783713206178758790) (lf 783713206178758790)) (lf 12953551032) (lf 15906726061) (lf 6641539518842936737816)) (node (node (lf 31337759285257) (lf 8560262102494514708488) (lf 31337759285257) (lf 31337759285257)) (lf 5436399631) (lf 958573) (lf 9371702679952213475356)) (node (node (lf 1035920284480454790) (lf 7969822183543728963604) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8191327264458147414166) (lf 3457357) (lf 1144001175227007006))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (node (lf 12416524441) (lf 8560262117887677497380) (lf 12416524441) (lf 12416524441)) (lf 1892547) (lf 1008913530592428078)) (node (node (lf 10134659219) (lf 9002677715489687502856) (lf 10134659219) (lf 10134659219)) (lf 5839069255) (lf 1144045712696983726) (lf 7084324427007554584600)) (node (node (lf 972878684850667656) (lf 118756651761676) (lf 972878684850667656) (lf 972878684850667656)) (lf 5436448841) (lf 3293449) (lf 112160655638556)) (node (node (lf 828755251310133384) (lf 8560027923010472411158) (lf 828755251310133384) (lf 828755251310133384)) (lf 12691760790363645214744) (lf 3440987) (lf 8264952085320225423400))) (node (node (node (lf 92369178402950) (lf 123158187999296) (lf 92369178402950) (lf 92369178402950)) (node (lf 4094074909) (lf 134153572876356) (lf 4094074909) (lf 4094074909)) (lf 15906676933) (lf 918841539252813888)) (node (node (lf 99516339658901) (lf 127552476479496) (lf 99516339658901) (lf 99516339658901)) (lf 57729259986953) (lf 1108019665060905138) (lf 7527082313574408159256)) (node (node (lf 1288081174635470870) (lf 127552879132686) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 119311307530389) (lf 3473695) (lf 9371702681051725103134)) (node (node (lf 11068532857727317475340) (lf 108862657576996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1810643) (lf 3449251) (lf 7084333445201925619756)))) (node (node (node (node (lf 1335443) (lf 9371909854331165917228) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 118759604551736) (lf 1482805) (lf 1482805)) (lf 6376054815) (lf 878297595318222876)) (node (node (lf 918820095354028164) (lf 7822338327135587500096) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953575583) (lf 8560262136579375169606) (lf 12953575583) (lf 12953575583)) (lf 1908967) (lf 6420169582758764707864)) (node (node (lf 711652314142883974) (lf 7969876220142187741192) (lf 711652314142883974) (lf 711652314142883974)) (lf 130306155323589) (lf 16577798361) (lf 9371909843336049639448)) (node (node (lf 125906229469349) (lf 108861583835156) (lf 125906229469349) (lf 125906229469349)) (lf 65426780905495) (lf 3211577) (lf 116558836432926))) (node (node (node (lf 13221798021) (lf 963865983540854830) (lf 13221798021) (lf 13221798021)) (node (lf 35737953542185) (lf 127557845188696) (lf 35737953542185) (lf 35737953542185)) (lf 1013431976714764496) (lf 11275624488)) (node (node (lf 95668115988614) (lf 76974940848136) (lf 95668115988614) (lf 95668115988614)) (lf 1630403) (lf 15906480301) (lf 7895918115857467949080)) (node (node (lf 10330573028832560988180) (lf 81373255860236) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12322848423588385046542) (lf 140204243271902) (lf 9371720694350722990108)) (node (node (lf 22542605918217) (lf 8560181044298291658772) (lf 22542605918217) (lf 22542605918217)) (lf 1777753) (lf 3408207) (lf 8265096195010743402526))) (node (node (node (lf 1122313) (lf 8265006135112823734324) (lf 1122313) (lf 1122313)) (node (lf 516147) (lf 134151559610406) (lf 516147) (lf 516147)) (lf 1990819) (lf 954862087988478004)) (node (node (lf 945853788350218387) (lf 7305586267904576503816) (lf 945853788350218387) (lf 945853788350218387)) (lf 117661100425350) (lf 15906709713) (lf 8264916047727113371672)) (node (node (lf 156132597465100) (lf 8560181039900245147660) (lf 156132597465100) (lf 156132597465100)) (lf 15034097868) (lf 3490065) (lf 7896071240443822080028)) (node (node (lf 1044936279962468488) (lf 7305739397988488773654) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 15101272279) (lf 3375457) (lf 112161460944936))) (node (node (node (lf 11476787339) (lf 15033172040) (lf 11476787339) (lf 11476787339)) (node (lf 499741) (lf 129755660517446) (lf 499741) (lf 499741)) (lf 15369543845) (lf 1008911880586788928)) (node (node (lf 117108525670533) (lf 7969732104954111623176) (lf 117108525670533) (lf 117108525670533)) (lf 48933166948361) (lf 16443662549) (lf 10201137176)) (node (node (lf 104464276177038) (lf 7305649321597894688782) (lf 104464276177038) (lf 104464276177038)) (lf 119311307415701) (lf 3195173) (lf 7527046288075924013086)) (node (node (lf 846771849111306380) (lf 101166210285606) (lf 846771849111306380) (lf 846771849111306380)) (lf 1728715) (lf 3416479) (lf 7896017206044386557996))))) (node (node (node (node (node (lf 1138821) (lf 117659287601196) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 1605700) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14832804045) (lf 3473791)) (node (node (lf 5167620109) (lf 139651667968076) (lf 5167620109) (lf 5167620109)) (node (lf 12685058205) (lf 135254426697816) (lf 12685058205) (lf 12685058205)) (lf 16040927463) (lf 139651063988296)) (node (node (lf 7822230218758660702340) (lf 107761266884616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 57730333745161) (lf 1103514964915290292) (lf 139648178307096)) (node (node (lf 303139) (lf 118756785979406) (lf 303139) (lf 303139)) (lf 8117540287063797563540) (lf 3326247) (lf 7084333437505344225310))) (node (node (node (lf 4630683653) (lf 11677532206) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447589) (lf 127556503011396) (lf 103916265447589) (lf 103916265447589)) (lf 17114603743) (lf 1008895937198424092)) (node (node (lf 1171471) (lf 9371900858127027437632) (lf 1171471) (lf 1171471)) (node (lf 1144019871287591070) (lf 9076843038133824847960) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15906726091) (lf 7526974227183351070744)) (node (node (lf 963857191810515078) (lf 8560181037701221892104) (lf 963857191810515078) (lf 963857191810515078)) (lf 8707854109071898132676) (lf 16443449529) (lf 7526983236581629083676)) (node (node (lf 8412526037914533249156) (lf 7231862348601457147924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 119311441748119) (lf 3547567) (lf 7527136360068471586846))) (node (node (node (lf 9597689991) (lf 8265105211006091182126) (lf 9597689991) (lf 9597689991)) (node (lf 106115288703145) (lf 101166076067876) (lf 106115288703145) (lf 106115288703145)) (lf 1892581) (lf 963864889196724268)) (node (node (lf 5435924489) (lf 6051198663690790535176) (lf 5435924489) (lf 5435924489)) (lf 97926681115943859833552900) (lf 17114718443) (lf 7822176175558769311768)) (node (node (lf 101715094462601) (lf 101164465455116) (lf 101715094462601) (lf 101715094462601)) (lf 5436448841) (lf 1040481) (lf 810733699665920028)) (node (node (lf 57728185999397) (lf 107762206408726) (lf 57728185999397) (lf 57728185999397)) (lf 53332287348761) (lf 3539285) (lf 7084324435803647606824))) (node (node (node (lf 79791760605869319544422404) (lf 7896161325630509187124) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1564843) (lf 127555697705016) (lf 1564843) (lf 1564843)) (lf 7315693605) (lf 14362632278)) (node (node (lf 46732801187861) (lf 91268592222216) (lf 46732801187861) (lf 46732801187861)) (lf 57729259987013) (lf 15839592656) (lf 7822203197156533583896)) (node (node (lf 120956816359564) (lf 90169483231246) (lf 120956816359564) (lf 120956816359564)) (lf 14430134419) (lf 3440925) (lf 8265096193911231774748)) (node (node (lf 15772000427) (lf 7674737329858134196246) (lf 15772000427) (lf 15772000427)) (lf 14564368537) (lf 3539297) (lf 8265006128515753967656)))) (node (node (node (node (lf 1138823) (lf 7896071249239915102252) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 1900648) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1826911) (lf 864780748853870616)) (node (node (lf 112710479093899) (lf 139652339056726) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362592303) (lf 7674737355146901635140) (lf 4362592303) (lf 4362592303)) (lf 16040911047) (lf 1144026468625399884)) (node (node (lf 47830836387863) (lf 127552476479496) (lf 47830836387863) (lf 47830836387863)) (lf 1053954476615417994) (lf 17114783975) (lf 954846689523990552)) (node (node (lf 1400995) (lf 9076689875064563744782) (lf 1400995) (lf 1400995)) (lf 1761367) (lf 3359023) (lf 9371729702649489375262))) (node (node (node (lf 11074084997) (lf 139649654702126) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 127556637229126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 17114587295) (lf 783715955963707422)) (node (node (lf 3154370575) (lf 1144031961552699464) (lf 3154370575) (lf 3154370575)) (lf 106115624304824) (lf 1941613) (lf 9371648634557661675544)) (node (node (lf 48929945346069) (lf 8560226073697495678984) (lf 48929945346069) (lf 48929945346069)) (lf 8707854107422429315212) (lf 135256306548920) (lf 6641584557038233780252)) (node (node (lf 127005338443943) (lf 7231952420594004721684) (lf 127005338443943) (lf 127005338443943)) (lf 135804653068487) (lf 3293511) (lf 9371810767442782191646))) (node (node (node (lf 10134610055) (lf 12080185396) (lf 10134610055) (lf 10134610055)) (node (lf 12416622745) (lf 7305739405685070168100) (lf 12416622745) (lf 12416622745)) (lf 1876131) (lf 864786796906020910)) (node (node (lf 149538950201356) (lf 7969660047360073564168) (lf 149538950201356) (lf 149538950201356)) (lf 1026932878448541828) (lf 17114718383) (lf 6420241640352802766872)) (node (node (lf 119309428007049) (lf 118756651761676) (lf 119309428007049) (lf 119309428007049)) (lf 663625) (lf 3514795) (lf 9371756723147742019612)) (node (node (lf 128104447402121) (lf 127553416003606) (lf 128104447402121) (lf 128104447402121)) (lf 48933972287513) (lf 3277145) (lf 98967321215016))) (node (node (node (lf 83572078723204) (lf 112163071557696) (lf 83572078723204) (lf 83572078723204)) (node (lf 4362575917) (lf 118760409858116) (lf 4362575917) (lf 4362575917)) (lf 15638241477) (lf 105564055601216)) (node (node (lf 117108525670547) (lf 108860778528776) (lf 117108525670547) (lf 117108525670547)) (lf 44535120453641) (lf 16577880275) (lf 98966247473176)) (node (node (lf 1302559) (lf 108861181181966) (lf 1302559) (lf 1302559)) (lf 12544308436063486623764) (lf 3359007) (lf 92369580261406)) (node (node (lf 1417261) (lf 9076843001849941131286) (lf 1417261) (lf 1417261)) (lf 680011) (lf 3285391) (lf 9371864816135868874792)))) (node (node (node (node (lf 1204363) (lf 1144008871808401452) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 107764488110136) (lf 12148170899) (lf 12148170899)) (lf 6510338079) (lf 1008895936929988632)) (node (node (lf 112711552835717) (lf 963875879145504832) (lf 112711552835717) (lf 112711552835717)) (node (lf 8523341871) (lf 8560262135479863541828) (lf 8523341871) (lf 8523341871)) (lf 15503777959) (lf 1144037463741677664)) (node (node (lf 118208171548823) (lf 8560117987306438590472) (lf 118208171548823) (lf 118208171548823)) (lf 114912724082885) (lf 16577896681) (lf 9371864807339775852568)) (node (node (lf 88255274414891845003001860) (lf 1212436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 48934106488855) (lf 3522863) (lf 105563719991326))) (node (node (node (lf 13221601413) (lf 7896071250339426730030) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 135253218738246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123710025179345) (lf 878307491057238046)) (node (node (lf 86871016292486) (lf 9371954907919625748556) (lf 86871016292486) (lf 86871016292486)) (lf 565315) (lf 130307900154029) (lf 86871619387416)) (node (node (lf 48929945329673) (lf 9076770936559321677832) (lf 48929945329673) (lf 48929945329673)) (lf 7449747471) (lf 208914994790460) (lf 6420241642551826022428)) (node (node (lf 1035923583015338118) (lf 8560117993903508357140) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9076798002144061571222) (lf 3490125) (lf 7896125284738862252062))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (node (lf 864792845361676440) (lf 101166210285606) (lf 864792845361676440) (lf 864792845361676440)) (lf 1892515) (lf 12080930868)) (node (node (lf 14161191059) (lf 82472499068936) (lf 14161191059) (lf 14161191059)) (lf 98531217821732469624815622) (lf 16040960233) (lf 7527046284777389129752)) (node (node (lf 972878684850651272) (lf 129751768203276) (lf 972878684850651272) (lf 972878684850651272)) (lf 6510223437) (lf 3375377) (lf 117658213859356)) (node (node (lf 1044936279962468516) (lf 8560036930209727168534) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 123709622509781) (lf 3473755) (lf 9371756729744811786280))) (node (node (node (lf 92369178402948) (lf 139650862661696) (lf 92369178402948) (lf 92369178402948)) (node (lf 499765) (lf 114362497499206) (lf 499765) (lf 499765)) (lf 15906676901) (lf 954870336271843392)) (node (node (lf 117108525703317) (lf 134149546344456) (lf 117108525703317) (lf 117108525703317)) (lf 57729796874309) (lf 2007157) (lf 8264952076524132401176)) (node (node (lf 1288081174635470862) (lf 129751902421006) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 134704470319301) (lf 3490079) (lf 6641602572536254922782)) (node (node (lf 11068532865973856059404) (lf 118758262374436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1810635) (lf 3187075) (lf 8264925065921484406828)))) (node (node (node (node (lf 1597587) (lf 9371954890327439704108) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 127555697705016) (lf 31339638464533) (lf 31339638464533)) (lf 1040479) (lf 10940022812)) (node (node (lf 918828891447050372) (lf 7896125303430559924288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114341567) (lf 9002983994349209714758) (lf 17114341567) (lf 17114341567)) (lf 1908965) (lf 6641530511643681980440)) (node (node (lf 7895918115861830975622) (lf 8560172030501967134728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 114912724033677) (lf 16577798329) (lf 6346391615862070296604)) (node (node (lf 125906229502117) (lf 114359142055956) (lf 125906229502117) (lf 125906229502117)) (lf 103367511432038939215151174) (lf 3350935) (lf 117658348077086))) (node (node (node (lf 2617319431) (lf 1008901980485648430) (lf 2617319431) (lf 2617319431)) (node (lf 35737953542169) (lf 134155988795496) (lf 35737953542169) (lf 35737953542169)) (lf 123709958095064) (lf 92369916067880)) (node (node (lf 783713206178758790) (lf 7305541231908302716936) (lf 783713206178758790) (lf 783713206178758790)) (lf 1663171) (lf 1067481769849749676) (lf 9371657641756916432920)) (node (node (lf 10330573028832560971784) (lf 82472767504396) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12322920481182422974478) (lf 140204243271870) (lf 95667980976156)) (node (node (lf 57727112241189) (lf 8560226080294565445652) (lf 57727112241189) (lf 57727112241189)) (lf 53332287348821) (lf 3457359) (lf 9371900839435329765406))) (node (node (node (lf 2751668233) (lf 9371810779537410097204) (lf 2751668233) (lf 2751668233)) (node (lf 1564861) (lf 7969885243834116915238) (lf 1564861) (lf 1564861)) (lf 8929278100447367282850) (lf 1008905283517022260)) (node (node (lf 1220629) (lf 7674521149379438624776) (lf 1220629) (lf 1220629)) (lf 126457193447558) (lf 15973843176) (lf 9371720692151699734552)) (node (node (lf 156134677913620) (lf 82472901722126) (lf 156134677913620) (lf 156134677913620)) (lf 5839167571) (lf 3522833) (lf 8265006121918684200988)) (node (node (lf 1044936279962452104) (lf 7674674279463350894614) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 123709622509721) (lf 3408225) (lf 117659019165736))) (node (node (node (lf 13624270987) (lf 17046683720) (lf 13624270987) (lf 13624270987)) (node (lf 12953559221) (lf 134153707094086) (lf 12953559221) (lf 12953559221)) (lf 9003074085041038983332) (lf 1144019869408149568)) (node (node (lf 117110136348821) (lf 91268592222216) (lf 117110136348821) (lf 117110136348821)) (lf 57729259970569) (lf 16443662517) (lf 112160387203096)) (node (node (lf 122056462221454) (lf 91268994875406) (lf 122056462221454) (lf 122056462221454)) (lf 134705007206597) (lf 3260709) (lf 7895981169550786134046)) (node (node (lf 1062952877763674276) (lf 108862791794726) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 122060556353738) (lf 3473789) (lf 9371756731943835041836))))) (node (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1622086) (lf 1433647) (lf 1433647)) (lf 14832803997) (lf 3506559)) (node (node (lf 5167751181) (lf 123159530176596) (lf 5167751181) (lf 5167751181)) (node (lf 12684992669) (lf 7674728341350577111096) (lf 12684992669) (lf 12684992669)) (lf 15638257863) (lf 954875284275494988)) (node (node (lf 7822230220957683957892) (lf 108860778528776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 630859) (lf 2023543) (lf 7527136356769936703512)) (node (node (lf 319523) (lf 7674674275065304383502) (lf 319523) (lf 319523)) (lf 9003002018649834406036) (lf 3391789) (lf 7822203200455068467230))) (node (node (node (lf 4630814725) (lf 112161863598126) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 134153572876356) (lf 101716973625493) (lf 101716973625493)) (lf 15101321375) (lf 1008913529384468508)) (node (node (lf 3154370575) (lf 9371909865326282195008) (lf 3154370575) (lf 3154370575)) (lf 1581121) (lf 16040943819) (lf 7822122132363240767512)) (node (node (lf 1253401) (lf 9002902895471056437256) (lf 1253401) (lf 1253401)) (lf 8117504253868195217548) (lf 15638143161) (lf 7895918118056491204636)) (node (node (lf 8412526040113556504708) (lf 7969732111551181389844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 122610110881991) (lf 3195205) (lf 7822284265248361283614))) (node (node (node (lf 10134560903) (lf 9371909855430677545006) (lf 10134560903) (lf 10134560903)) (node (lf 106115288703129) (lf 118758262374436) (lf 106115288703129) (lf 106115288703129)) (lf 1925349) (lf 1008900885470511148)) (node (node (lf 149534520999944) (lf 81372987424776) (lf 149534520999944) (lf 149534520999944)) (lf 125908377247941) (lf 16040943791) (lf 7895963151853741735960)) (node (node (lf 119307280507017) (lf 107761535320076) (lf 119307280507017) (lf 119307280507017)) (lf 6510223437) (lf 1040449) (lf 7527082315773431414812)) (node (node (lf 57727112224777) (lf 108861718052886) (lf 57727112224777) (lf 57727112224777)) (lf 48934106505241) (lf 3359063) (lf 7822194198753371848744))) (node (node (node (lf 92919001325703) (lf 8265096207105371308084) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466539) (lf 134152767569976) (lf 1466539) (lf 1466539)) (lf 7852564517) (lf 15033720928)) (node (node (lf 86321931657363) (lf 1114120) (lf 86321931657363) (lf 86321931657363)) (lf 40136939708425) (lf 7986913395) (lf 7895990173451506008088)) (node (node (lf 120958896808084) (lf 91268994875406) (lf 120958896808084) (lf 120958896808084)) (lf 8929188018558074372242) (lf 3473693) (lf 9371900838335818137628)) (node (node (lf 11745452171) (lf 8560181045397803286550) (lf 11745452171) (lf 11745452171)) (lf 15101272217) (lf 3211625) (lf 1008898681950765096)))) (node (node (node (node (lf 1204359) (lf 8265006130714777223212) (lf 1204359) (lf 1204359)) (node (lf 1071952929991475342) (lf 1933420) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510338135) (lf 878307490654584856)) (node (node (lf 112711552835723) (lf 139653010145376) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362592287) (lf 7969885260326791331908) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 1144030866671910996)) (node (node (lf 87421443301523) (lf 7231952413996934955016) (lf 87421443301523) (lf 87421443301523)) (lf 59928551710789) (lf 17114783959) (lf 1143997876692123672)) (node (node (lf 1466531) (lf 9076770939857856561166) (lf 1466531) (lf 1466531)) (lf 48934106587207) (lf 3408175) (lf 98966650126366))) (node (node (node (lf 13221568645) (lf 864786790799114286) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 129755660517446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1843297) (lf 10940039198)) (node (node (lf 96217938911371) (lf 1144037459110920264) (lf 96217938911371) (lf 96217938911371)) (lf 12953567420) (lf 7315497005) (lf 6346391613663047041048)) (node (node (lf 31337759301641) (lf 8707800026287440527368) (lf 31337759301641) (lf 31337759301641)) (lf 8707854109071898083468) (lf 135255501242552) (lf 7822176177757792567324)) (node (node (lf 783718705347707014) (lf 7305739396888977145876) (lf 783718705347707014) (lf 783718705347707014)) (lf 135804116066455) (lf 3375437) (lf 963857187447832606))) (node (node (node (lf 11208351879) (lf 112162266251316) (lf 11208351879) (lf 11208351879)) (node (lf 12953526441) (lf 7969885242734605287460) (lf 12953526441) (lf 12953526441)) (lf 1925351) (lf 963865988708352046)) (node (node (lf 149538950201352) (lf 8559955857719852957704) (lf 149538950201352) (lf 149538950201352)) (lf 1026937276495052932) (lf 140203773485231) (lf 6641602569237720039448)) (node (node (lf 972861642219094152) (lf 127552744914956) (lf 972861642219094152) (lf 972861642219094152)) (lf 794705) (lf 3547567) (lf 105563585773596)) (node (node (lf 101716168319113) (lf 135249997512726) (lf 101716168319113) (lf 101716168319113)) (lf 53332287234073) (lf 3359067) (lf 7527082322370501181480))) (node (node (node (lf 92368171745412) (lf 116561118134336) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362575901) (lf 127556503011396) (lf 4362575901) (lf 4362575901)) (lf 15638241445) (lf 107215269199936)) (node (node (lf 117110136283283) (lf 114358336749576) (lf 117110136283283) (lf 117110136283283)) (lf 57730333745223) (lf 16577880243) (lf 7084360455804573614104)) (node (node (lf 1288063580368977934) (lf 114358739402766) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 12544308434414017740820) (lf 3408159) (lf 7084306415907579953182)) (node (node (lf 59926403915789) (lf 1343524) (lf 59926403915789) (lf 59926403915789)) (lf 190221820510282) (lf 3482023) (lf 9371900844932887904296)))) (node (node (node (node (lf 1335435) (lf 7896125292435443646508) (lf 1335435) (lf 1335435)) (node (lf 16308936883) (lf 108863999754296) (lf 16308936883) (lf 16308936883)) (lf 778327) (lf 1144021517937393688)) (node (node (lf 112711552966797) (lf 1008911876090298432) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341855) (lf 7969930297422576746566) (lf 8523341855) (lf 8523341855)) (lf 1621353597059760168) (lf 5829873772398985314328)) (node (node (lf 118207768879239) (lf 7305793433487435923464) (lf 118207768879239) (lf 118207768879239)) (lf 114912724082829) (lf 16577896665) (lf 8265096191712208519192)) (node (node (lf 99517413531813) (lf 101165002326036) (lf 99517413531813) (lf 99517413531813)) (lf 65426915254295) (lf 3424565) (lf 10603790366))) (node (node (node (lf 11074183301) (lf 8265006131814288850990) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 127557308317776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709890961617) (lf 1008895937332641822)) (node (node (lf 95667109314694) (lf 9371954912317672259668) (lf 95667109314694) (lf 95667109314694)) (lf 581699) (lf 15906676941) (lf 7084261376612771282968)) (node (node (lf 48932092846101) (lf 9076842994153359736840) (lf 48932092846101) (lf 48932092846101)) (lf 7449665551) (lf 2089087) (lf 94568469331996)) (node (node (lf 1384489) (lf 7674737328758622568468) (lf 1384489) (lf 1384489)) (lf 9076770979996205891734) (lf 3539277) (lf 8265060166213724373022))) (node (node (node (lf 13356032135) (lf 7527136372163099492404) (lf 13356032135) (lf 13356032135)) (node (lf 516157) (lf 118758396592166) (lf 516157) (lf 516157)) (lf 1925315) (lf 864790095440904244)) (node (node (lf 12013723795) (lf 82472499068936) (lf 12013723795) (lf 12013723795)) (lf 127008023044231) (lf 16040960209) (lf 7822194189957278826520)) (node (node (lf 1286173) (lf 7674674273965792755724) (lf 1286173) (lf 1286173)) (lf 6510223433) (lf 3408145) (lf 123155772080156)) (node (node (lf 1044928033423917192) (lf 101165136543766) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14564384981) (lf 3539291) (lf 105564391079976))) (node (node (node (lf 9597722763) (lf 13690830920) (lf 9597722763) (lf 9597722763)) (node (lf 4094009373) (lf 118760544075846) (lf 4094009373) (lf 4094009373)) (lf 16443547845) (lf 963875884313002048)) (node (node (lf 117110136316053) (lf 90169080578056) (lf 117110136316053) (lf 117110136316053)) (lf 44535120437257) (lf 7852433461) (lf 9371756720948718764056)) (node (node (lf 10551960982613777367054) (lf 130851414065166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 117112149942421) (lf 3522847) (lf 94568603549726)) (node (node (lf 90673421238057828838834188) (lf 127554355527716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1827027) (lf 3219847) (lf 7084360466799689891884)))) (node (node (node (node (lf 7158066364012550996100) (lf 98967723868206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987297813) (lf 108864805060676) (lf 64324987297813) (lf 64324987297813)) (lf 778271) (lf 864780749122306076)) (node (node (lf 918828892453707914) (lf 8265060184905422045248) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819226783) (lf 9003056051943247773766) (lf 12819226783) (lf 12819226783)) (lf 15638241449) (lf 85772107743256)) (node (node (lf 963857191877664914) (lf 9076680864566774104072) (lf 963857191877664914) (lf 963857191877664914)) (lf 121510062301325) (lf 16577667257) (lf 6641539521041959993372)) (node (node (lf 6641602578041397330052) (lf 118757188632596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103366625961301253300994070) (lf 3375425) (lf 123155906297886))) (node (node (node (lf 4764803079) (lf 1144009971320029230) (lf 4764803079) (lf 4764803079)) (node (lf 31339638497305) (lf 91270471270436) (lf 31339638497305) (lf 31339638497305)) (lf 123709958095056) (lf 1144021519011135528)) (node (node (lf 1006739465) (lf 78074452492296) (lf 1006739465) (lf 1006739465)) (lf 1728707) (lf 1957999) (lf 6641584554839210524696)) (node (node (lf 84122774184073) (lf 90169349013516) (lf 84122774184073) (lf 84122774184073)) (lf 12322920488879407054862) (lf 140204243140798) (lf 7895990175650529263644)) (node (node (lf 31338833174537) (lf 90170020102166) (lf 31338833174537) (lf 31338833174537)) (lf 48934106603593) (lf 3539279) (lf 8265105202209998159902))) (node (node (node (lf 4899151881) (lf 954862082686779444) (lf 4899151881) (lf 4899151881)) (node (lf 1548467) (lf 8560181054193896308774) (lf 1548467) (lf 1548467)) (lf 7852597349) (lf 12886237248)) (node (node (lf 29139004497941) (lf 7969669054559328321544) (lf 29139004497941) (lf 29139004497941)) (lf 1035945575395639430) (lf 130857723298000) (lf 95667712540696)) (node (node (lf 156134677913612) (lf 7305586271203111387150) (lf 156134677913612) (lf 156134677913612)) (lf 14430150867) (lf 3424537) (lf 9371810766343270563868)) (node (node (lf 3154485291) (lf 7305793441184017317910) (lf 3154485291) (lf 3154485291)) (lf 14564384921) (lf 3440993) (lf 123156577386536))) (node (node (node (lf 909820592747806859) (lf 116561923440716) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953559213) (lf 127557845188696) (lf 12953559213) (lf 12953559213)) (lf 7047274567) (lf 1144021520621748288)) (node (node (lf 6641530511650192507012) (lf 7305658325498614562824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 57730333810761) (lf 16443547861) (lf 116558433779736)) (node (node (lf 122058542669974) (lf 7674593210272011567118) (lf 122058542669974) (lf 122058542669974)) (lf 121510330671253) (lf 3309861) (lf 8264916051025648255006)) (node (node (lf 1062944631225090188) (lf 127554489745446) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101305045) (lf 3506557) (lf 105564659515436))))) (node (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (node (lf 11142112669538808283150) (lf 1704016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 14832738461) (lf 810737553325326360)) (node (node (lf 42334217805837) (lf 139652204838996) (lf 42334217805837) (lf 42334217805837)) (node (lf 864795044384964764) (lf 8560172056890246201400) (lf 864795044384964764) (lf 864795044384964764)) (lf 15638257831) (lf 963882481382768716)) (node (node (lf 7822230220957885309060) (lf 114358336749576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 15772262603) (lf 17114783987) (lf 8265006119719660945432)) (node (node (lf 1351843) (lf 7969876223440722624526) (lf 1351843) (lf 1351843)) (lf 9002984002601856041108) (lf 3457325) (lf 7895990176750040891422))) (node (node (node (lf 9463472261) (lf 117659421818926) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025317) (lf 114362497499206) (lf 134702591025317) (lf 134702591025317)) (lf 17114587351) (lf 1144021518205829148)) (node (node (lf 253967) (lf 963882476215304264) (lf 253967) (lf 253967)) (lf 1441187619047702584) (lf 16040943787) (lf 7895909108658213191704)) (node (node (lf 13745439023113) (lf 9076689871766028861448) (lf 13745439023113) (lf 13745439023113)) (lf 8707800064226900869260) (lf 135256306680024) (lf 8264852999531353325596)) (node (node (lf 10847144904496058220550) (lf 8560027921910960783380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 119311441649815) (lf 3293509) (lf 7896071241543333707806))) (node (node (node (lf 11208302727) (lf 9371954891426951331886) (lf 11208302727) (lf 11208302727)) (node (lf 12953526453) (lf 127554355527716) (lf 12953526453) (lf 12953526453)) (lf 1990885) (lf 1008913530458210348)) (node (node (lf 1225023080049508360) (lf 7305577260705321746440) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 1026937276964839618) (lf 17114718439) (lf 8264898033328603856920)) (node (node (lf 101715094446217) (lf 108861046964236) (lf 101715094446217) (lf 101715094446217)) (lf 663629) (lf 794689) (lf 7896017197248293535772)) (node (node (lf 57728185999369) (lf 114359276273686) (lf 57728185999369) (lf 57728185999369)) (lf 53332287332425) (lf 3473751) (lf 8264916056523206393896))) (node (node (node (lf 92919001325701) (lf 9371909858729212428340) (lf 92919001325701) (lf 92919001325701)) (node (lf 104466222563498) (lf 108864805060676) (lf 104466222563498) (lf 104466222563498)) (lf 6778560549) (lf 15033983072)) (node (node (lf 117108257235091) (lf 101164197019656) (lf 117108257235091) (lf 117108257235091)) (lf 48933703852103) (lf 16577896691) (lf 8264925054926368129048)) (node (node (lf 120958896808076) (lf 1163278) (lf 120958896808076) (lf 120958896808076)) (lf 48933972254741) (lf 3490077) (lf 9371909845535072895004)) (node (node (lf 15772016811) (lf 8560226081394077073430) (lf 15772016811) (lf 15772016811)) (lf 1008925627905638552) (lf 3309929) (lf 1144006672785145896)))) (node (node (node (node (lf 1335431) (lf 9371810775139363586092) (lf 1335431) (lf 1335431)) (node (lf 1071961176664260750) (lf 1998964) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 794719) (lf 89620398800920)) (node (node (lf 95118293049477) (lf 918839882200711232) (lf 95118293049477) (lf 95118293049477)) (node (lf 8523358271) (lf 8560181070686570725444) (lf 8523358271) (lf 8523358271)) (lf 16577781959) (lf 1144031966183538774)) (node (node (lf 118207768879251) (lf 7305739390291907379208) (lf 118207768879251) (lf 118207768879251)) (lf 12248998395249496195084) (lf 16577781975) (lf 7822338305145354944536)) (node (node (lf 1351717) (lf 82473304375316) (lf 1351717) (lf 1351717)) (lf 48934106587159) (lf 3457327) (lf 8264952079822667284510))) (node (node (node (lf 10000375941) (lf 7527136368864564609070) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 130855172161606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510288977) (lf 13087522846)) (node (node (lf 96217938911367) (lf 8265096220299510841420) (lf 96217938911367) (lf 96217938911367)) (lf 12953567416) (lf 15906726093) (lf 6420178589958019465240)) (node (node (lf 48929945346057) (lf 9002947931467330224136) (lf 48929945346057) (lf 48929945346057)) (lf 7449747527) (lf 134155989614776) (lf 8264898035527627112476)) (node (node (lf 1035923583082487970) (lf 7674674278363839266836) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9076798002144061571270) (lf 3391821) (lf 1008893184392626206))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (node (lf 12953526425) (lf 8560181053094384680996) (lf 12953526425) (lf 12953526425)) (lf 1990887) (lf 1008901984982138926)) (node (node (lf 149538950184968) (lf 8707529810309797806088) (lf 149538950184968) (lf 149538950184968)) (lf 1630279) (lf 140203773452463) (lf 94568200896536)) (node (node (lf 972878684850667668) (lf 129751768203276) (lf 972878684850667668) (lf 972878684850667668)) (lf 53331750395977) (lf 3178761) (lf 10469572636)) (node (node (lf 128105521160357) (lf 90170020102166) (lf 128105521160357) (lf 128105521160357)) (lf 12691792317210438565912) (lf 3391835) (lf 7822230227550390878248))) (node (node (node (lf 756688309476966532) (lf 117660629778496) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 532541) (lf 129755526299716) (lf 532541) (lf 532541)) (lf 16443613413) (lf 918839888039215168)) (node (node (lf 86321931657349) (lf 118756383326216) (lf 86321931657349) (lf 86321931657349)) (lf 48933166964745) (lf 16309182643) (lf 810731500642664472)) (node (node (lf 1288081172555022350) (lf 118756785979406) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 119311307530437) (lf 3440927) (lf 8264898036627138740254)) (node (node (lf 11068316684945203691532) (lf 107763145932836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1827037) (lf 3277173) (lf 95669054717996)))) (node (node (node (node (lf 1597579) (lf 8265096202707324796972) (lf 1597579) (lf 1597579)) (node (lf 1089970077883973778) (lf 114361557975096) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 8523604055) (lf 878288799225069596)) (node (node (lf 774704907278172292) (lf 1144019866924679232) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953575599) (lf 8560226107782356140102) (lf 12953575599) (lf 12953575599)) (lf 13282128667113555558440) (lf 6346382606463792283672)) (node (node (lf 118208171532435) (lf 7674728314962298044424) (lf 118208171532435) (lf 118208171532435)) (lf 121510062301381) (lf 16577896633) (lf 9371900836136794882072)) (node (node (lf 125905692598437) (lf 107762072190996) (lf 125905692598437) (lf 125905692598437)) (lf 65426781003799) (lf 3522869) (lf 112160789856286))) (node (node (node (lf 13221666949) (lf 9371810776238875213870) (lf 13221666949) (lf 13221666949)) (node (lf 1515577) (lf 130855843250256) (lf 1515577) (lf 1515577)) (lf 1013431976714764496) (lf 1144021518340046878)) (node (node (lf 95668115988618) (lf 9371954913417183887446) (lf 95668115988618) (lf 95668115988618)) (lf 1614019) (lf 15906676909) (lf 7526983234382605828120)) (node (node (lf 10330428896601853558792) (lf 78074720927756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12322920488879407054918) (lf 14093884494345342271550) (lf 8264916049926136627228)) (node (node (lf 31338833174565) (lf 7969885233938512265236) (lf 31338833174565) (lf 31338833174565)) (lf 9076798002144061472918) (lf 3359055) (lf 9371864810638310735902))) (node (node (node (lf 7305658333200028598407) (lf 7896071253637961613364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 499755) (lf 127554489745446) (lf 499755) (lf 499755)) (lf 1925283) (lf 98966985834548)) (node (node (lf 14161207443) (lf 7231799291609604079624) (lf 14161207443) (lf 14161207443)) (lf 126458200121538) (lf 16040927441) (lf 7895981166252251250712)) (node (node (lf 1279055281468375052) (lf 7969885229540465754124) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 15101206733) (lf 3457297) (lf 139648446742556)) (node (node (lf 8560118005452542083208) (lf 118757322850326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311441764505) (lf 3318163) (lf 11274879016))) (node (node (node (lf 13624254603) (lf 14362001480) (lf 13624254603) (lf 13624254603)) (node (lf 499757) (lf 127556637229126) (lf 499757) (lf 499757)) (lf 16443547813) (lf 963877535526600768)) (node (node (lf 99516339626117) (lf 7305649318299359805448) (lf 99516339626117) (lf 99516339626117)) (lf 57730333745221) (lf 13724904574675183108148) (lf 105563317338136)) (node (node (lf 105014031999119) (lf 90169483231246) (lf 105014031999119) (lf 105014031999119)) (lf 121510599237781) (lf 3178789) (lf 7084324430306089467934)) (node (node (lf 11068532865973856010252) (lf 1359910) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1827019) (lf 3391869) (lf 810742495758942252)))) (node (node (node (node (lf 2483101701) (lf 7896017207143898185774) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337364) (lf 114362363281476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8523603999) (lf 878307490923020316)) (node (node (lf 7527046286980775231620) (lf 9371864829330008408128) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 17114325167) (lf 9076843028238220197958) (lf 17114325167) (lf 17114325167)) (lf 1908905) (lf 7084252369413516525592)) (node (node (lf 963853893275631750) (lf 7674737322161552801800) (lf 963853893275631750) (lf 963853893275631750)) (lf 130306155323533) (lf 16443580633) (lf 86871887822876)) (node (node (lf 8412526040113757855906) (lf 127553281785876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 103367511432038389123694614) (lf 3408193) (lf 139648580960286))) (node (node (node (lf 2617434119) (lf 8265060175009817395246) (lf 2617434119) (lf 2617434119)) (node (lf 35737953443865) (lf 7305658340891777351716) (lf 35737953443865) (lf 35737953443865)) (lf 123709958062288) (lf 864785697394393132)) (node (node (lf 5435940877) (lf 78074452492296) (lf 5435940877) (lf 5435940877)) (lf 46734412161093) (lf 69826438291503) (lf 92369177608216)) (node (node (lf 101715094462613) (lf 91268860657676) (lf 101715094462613) (lf 101715094462613)) (lf 12322920488879407022094) (lf 140203706269886) (lf 8264925057125391384604)) (node (node (lf 57728185999399) (lf 1228822) (lf 57728185999399) (lf 57728185999399)) (lf 48934106603545) (lf 3391829) (lf 9371909846634584522782))) (node (node (node (lf 4899282953) (lf 7822338320538517733428) (lf 4899282953) (lf 4899282953)) (node (lf 1548459) (lf 8560262118987189125158) (lf 1548459) (lf 1548459)) (lf 7047258181) (lf 1597512)) (node (node (lf 46731190542357) (lf 8559964864919107715080) (lf 46731190542357) (lf 46731190542357)) (lf 44535120453701) (lf 15973843152) (lf 783709902878392344)) (node (node (lf 121508719730837) (lf 7969669057857863204878) (lf 121508719730837) (lf 121508719730837)) (lf 14295916691) (lf 3375389) (lf 954848888547246108)) (node (node (lf 11745468587) (lf 7674728322658879438870) (lf 11745468587) (lf 11745468587)) (lf 15101272277) (lf 3473761) (lf 864783492264230952))) (node (node (node (lf 1155085) (lf 117661435084876) (lf 1155085) (lf 1155085)) (node (lf 12953559197) (lf 129756868477016) (lf 12953559197) (lf 12953559197)) (lf 7047274535) (lf 112163272884296)) (node (node (lf 7822122132367603810436) (lf 7969741112153366380552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 48933703852041) (lf 16443547829) (lf 117657945423896)) (node (node (lf 122058542669966) (lf 101164599672846) (lf 122058542669966) (lf 122058542669966)) (lf 134704470204565) (lf 3162407) (lf 9371720695450234617886)) (node (node (lf 1062952877763674252) (lf 134151559610406) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 15101305037) (lf 3539325) (lf 11543314476))))))
set_option maxRecDepth 524288 in
private def p17101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b4112c22503452dd60298af6962312145914599860e12a2120c599048117460a28b108047008c10d8182807f00fc0c245c186d617042e84b7388ee068a5b8c3ef07652dbe1408ada96db11e40d14b6b88f206822f2c045028601a22bcc04900d912562bc85e509292da6016806c865b03c4141840702c90c9e19383f306590df6009811e86ef1234578437186ee0dc2020c04106f92d9e0f3845a96cb0a641564b45807e2d125b1c2a116c310ac0bf40ed81da03625afc87702161e525aec02d16b711ac1654b5987ee10f25abc27f02c92d5614c8178937b26f44f8437586ea290a5a9c42502f526f64f9839313790dfe1bf855096a3012457a4b4d80920b4a568c42b03011806184807c8bf3122c57445ed8a5e139c29645e18802058a2eac3f507090dd652381bf14790b4e2428ae885872b341ba403d85e200f20d9c1890365064e15b8b4c8307060c0c942b385660b0a15ac2b505a5168e14e8ad085830bdc16045758b4615d22b4c5a30ad1156e2d1855a8b6717842d945b18bda16c22abc5ed0aad173e2fc85ce8b5f17e42d745cd8c0217321f6c5d507d917462e883ec8ba7174c1f645cd8b9a0fb22e7c5cf07d92cc624582d696470ae459843a3830e2c8a15ec2bd07452c0615d8b00969f10745834b0f83862c3a582c2b716090b6602982d886f70adc1bd41e9831607a20d7c189035d0c2e15d830a834b061c0d241a3830e068a0cfc187033d06860c381a0835b06240d642c9856e0b2210bc18d042d0d9615e8364833b061c0ce42cb856e0b2a163c2b7058d17d615b85f4969b0c6c1654b4b86ba0eba101c10d003907f60fe825f04050b0601182c0969303f40098096968f122c2b545ab88e216aa5a2c1bf16892d0e1f883ae964f047c00980b495e701a400180b495cf062424881ae8b7f101c593456183122bca22fc5f90b7d0b06159845f058113a62b082a686fb0ad45a1437589d20fec06b836480ab015457341a786fa0dd20c2c185034d2d160c2847f034d2d0e1c982d2967f051c59f437186e20fea5a0c48505b70ae402482da967f00a403745d788d6175a59ec4230879175e1bc85d696770a6c1564b39850208ca0a4c149005201aa571c18915c50e2609e806e870f0e1c1f88388859b0adc1664afb880a058a2d5c2b715f516062c085aa95f700cc19082ca9583141c22d41b1831206c22f4c13f15f5175e15b85d68bcf15642b645d7806e0b322c1c2a1085605f223ec47d0b0516062eb8580876f0fdc19143b5876a0fd41db449380aa124a2cdc35d07650b061b382c08aa30adc560447d8b3617a424a403d88fa00f42f380630bae154259bc02716392c3e0c18b0e966b001400081189667000408d42d785720b5a598c04f05b508d6286811c846308d412e823095c701545714b2f822610a41d9412181e610141c2411d8242003408e48e1918223cc10e88e0965b061c018819c965708f411c86f69653034407e4b278026022c56145878bf6125e2f6858688fb11f424b4b2583ba0822591c47903490dd61ba83fa9643096c58fc42502fd2c7603a809a959f2b3c1fd4b1b852e2baa58cc24d00e5110613182ac887f11041f7843e962f093415445f380ea02622f8c075016517be0c581e1003917ae14b82a88b5315ec2f585ee8747035c1d183648a9f16a42f9854e8b8317c42e04b15856e00b41664b1393da282c0dd89f69623011403544e989d20fea587c21b08c200840c94b0d81a203fa585c11308520602050c42b054214fa04ec09d00060282584c35301952c1e14882b1815605ca157c423020f0a6c29f4101820200140834227830e00ac23b8227039a068a039c2b104b60aba038c073000201c2582c03705912c0e1b1801b001a0ecc1d8848f05b52c06252830a85bb014c16e4aff8a0e14f41fa84f095fb17742aec5f10ab90b7615c83ad091e0b721bdc46b058d0dce1b9837b07f516662bc859895f7034408f42d985720b6257cc35d07f517d623c80390595169e2eb85a68af317d42bc42d9874e0b6257bc4850ad5172e2f585ca95eb0ae416c456b85720b6a249c2b9092503e607c856a8a8315242b841b38366123424885408927124c16d4af3892206c2578c18903652bbe2008aae95db0a1455345b78b6e03e630085d881d703e4075801c95d7077c1074aa7880a2a9a574c2b905b92b9e15c849305b92b9613f82ac8b2f18042db454d8a9a165a571c4930361171630085c48b7715642ed45498a9216ea2c2c5f90b092b8620385c984fe059a2d2c27d15b50f461e885a50bea1722558c407156116562ca85f10ac52b7e0ef820a956b016c4724245848a2ad256ec18b031a099a56dc1df03fd2b66021806d000602ca56bc5490aae032a2b0c59f0ab317e42b0454b8a96156256ac19515a70a040fc4ad1815e05fa567c0d702f92b3615d82bd07f52ab613b8aac95970ae4245805305b52b260ef828104cd2b1e1418ac581e20592561c16702c60a0c0814ac188ea0b322bfc5f30afd02e60528966816f02dc00580b88b4315342d045938a9a164a55fc2090c06163e2f6858e8b1718042c54abd81a2007255dc35d070917de2fc85f69573167455bc6010ad515ce2f08572956b09ec1544ab3850207ea558c095155f0a140b345678a96159a556c08102ba2aae0658aa98ac217e42aa4aa781e60592552c3070645) (ReplayFast.packedGroup 6 0x31f603f8c608f7b1ebc16887bc98f71fcc41d873f18f30d2c5564c778fe62fbc39f4aeb95d620125d9c10d176531d61a582d1067131ce0508c4e98e321e43ce87dd00be31be1a58c1898db127c0ca81d298cf054c0a7804500d9095e196889c815f02bc63340f781ee095a20cc0a505221062635c0b712cd2fa60408bef17d2316e24b856498ab1674397cab70e5d312e6288bda95d72fbc3aa4625854210ac5758c4a8c47028426186250c46171a628c17f00ea3122625c4c709860a04150842b02fe31246288075178b0a0425b819b04012dbe62a856c95d705fc03cc07918911fa60ee8bc517dd03a607480f700391cbe3ce841d0f3a316c0b945f18996077c5758bb50be22dbc56a84ab09721fa4625872f18c715940418c62988312b46204b6786b60fb25b0cad10a16132c60d829f03be2bac1848bb50be22b520d9c28b051a1e22026c1b3009a2d82132c26504be2d9a634c26504be08b2633c0ad0039191e0be8acf023d13c6380888902161e7210ac21509e11916322864708b52bfe10a84fb15fd3196109801c97ab13fc2944bcd969e0a445ea4bc5979a157a2d9c1dd04ee12b40428c2d0b1216cc5e24c638b622f122dfcab702e503ee14180fb0b7e3122630c40702d131562ac8bee83d30a0c2038add159a116c10a84eb04ce07a41fd43098416315410741e9860e0c240f44c5f92ca258c0dd897096cf2b745b3826698bb029c60c4c5b814e1e7262cc28d0f39315e145882898ab01340d84b1d82ce05940178b1c98a7030c4a04aeb853e2baa628c42b054205fc6248add002e01e422d821504cd313e05b8967189b02a4053878898971fa4606872e989305f40bf804b01692ae655c82a6964f10ac1508c1502fa05fc286804b164d311e021839c988b029c20e8172844308841334c4381520d1c0664c41810a2f161a38bc4985b12b46164c3f816e02a44b34c3d83c6166220cc41902e530ee142809503fd13362668598987316741534c378996136a61ac57507d930ce054820898630a0c07d4c2f81ea0e1a5d4cba904c22b22616c08503e514462218510985716cc2c444c98992136a614c4890a21309e0ef81fa8a9f02145fb44c9898a132422d44818522153a01fc481007d2e2e13a8b8a8b7f000c2df4c0b88ca302a612c3451789300620c8c00973b09c45ce4ba985022ea25ffc27517fd308e13c815c980b01246024bcb84ee2f2a07dc40501f52dae01c8b6a874700e41d141ab853e133c0d58ade87c310941f0843a8b5717d42d581f89843037c60fc27902b510de1ff8357086d307613582a697730a145dc41a98352074c0e884d300860832564cc1d08b608545644c1d8356132456f4c1b8996028260cc173056a033260bc419021605c260ac42b054214f21f6c30507d9304e1c8895e98230a6c4344c0f8a1a14aa606c08302b92b4614f84cb0a752b0620e853d0a720a2425e860302e525ee2858ac08b8f0a8421580a10a7a131c5604581832a076a1cec2a115a1010620a835b0b8e0e7201ec01f08c200f201fc0410b0200fa4bbc97712f606e445f4c0b843a060a604c04d0be1008e2338022980f03fc1194c05804e01b2601c41f02e53006085816e97ff021c0ae4bfd895e12d422d4b8b868a021c0ae8b8b17892fee238846f0701129625283fa97f30adc15d832297ef016c0674bf5881a10444524bf38852044c0bd45c7867215242e34bf18852044c0be45e38ab6178a1fcc05f019d095e048816883ef0fe41fb83b283e307dc12b81f097df09d4040815c95232a4449582e5152d128e251830a877f0d6c1df836a8bf717ec5e54be984d62fa20d2c47703492fb6286849f0a592fae14f82118a1a109c29e420d8422098c1064afb81e62bea5edc28317b52fa60ee81f28b9b0d6c2e64be789962f9614f853e958f10045634be3898208225f0c29b04892afe2608abf0a6d087e27a821e97bf0a5c2bfc24f0afd2f7602681ac97b703c40b045938412164c19e4bd981a62f5e275836497ab2f441044bd3848e0aaa0cfc473033d2f462b98590979f0d5c1ff8b3c971b0ff45c64bcd8b1608225e5c4ad0a652f26211843a978f096410f4bc5860a0c425e1c3e508752f0625b84b108b52efe1fb8328977b11c41664bbb87f20ca25dcc40115de0594017808901ca00725dbc4750595123624681ae976b132c14f820b009a083a21cc42308712ece1af80d8976306e452b4baf8ad2170a5d6c24f05512eae23981a2975306541164ba784fa2e525d2c35d07612e8e21083db08752e8606d822e973f093c03946038a820cf21cbc48f05ad05d6055841d09820cf42dc85bd0a92173c2ba860302ea0e5c29b4b9d81ba056a5cdc423171d03ee07d81649733091c0394b9788420f6421d4b95852e0ab25c9c40116ad2e362108b8c9723038c0ab4b8f87be0ff421d4b8d87a610ea2c9c5930b792e2e2d885649713123c16d4b8788ee067a5c2c30b07f517ee2fd85b106212e0e01a819c970311b40cf45c9880217225bfc40102cd2c260298af48a9f0214052817316120ad62ab857080c700ec177848100c6153c15a4abd80962af25bec04f168d15fe13f82a8830b15fc0c243a588f20e920e7c035039d2dee214817e96f300cc16443a580720b321d0c3a507420fea5bbc37916090dfe01b837e832700cc0c945d3862216c42e941cf839e)) (q (ReplayFast.packedGroup 6 0x10460d8477048e010401d8c1b0a6d09ae2808ba0808309ac02082370c4a20144388c5918aa3072135c2470083010413585370a960a0c01d832d09962f941f78167093e136c18f84e08a97189457588710abe3164397404184d6010229bc26b08ef22342a28870865b28042d4887084d700ec13d85ea83cb0794045860084af15742b741a185a229ca0ccc6790a8a1a4209cc22b04ae068201dc139008200ec1248198841323ec47841e9854231420ebc0010169066656a87e50e0106562a287c0808301044384139848e00ea07dcc4700d503de1b183fa819f157409c403b81f60104104862500760a0c627842b0542028460a84c3098e065402680cf080e07a445b849d0332075c62380f700d5095e1158477045d033e06781dd051612f4619826b0b1a16146168880819f1b9c41f883b18820d1c042805d0b6a156c06741958c4a201207dc0730c4a203441a8209007602a42d98895113a095c0ca842b054203ea12bc4070506059c3d4883500fe32045a74209911a095c29b854500760a4c3128073101a0774054841b157e15dc282889d0a520cb424f820915a9095e44685370c4a01cc63c84f304ae07742a2854a8aef0a4c05484c108360d1c18285928a972f2c2c8854b04122b1444a453780e6321a12bc03b0c4a010441a880d03ba161c12b44bf80fe2b82103c085095a07c20f9c6050a6d07be0e981db008e2bc20c2c1dd0b0d031662d81f28077031401d875b008206145938c4e830b031401d875b0a8a1da2062c27b18f600ec13d8769055200ec39f82930c4a1cdc0ee8727056215c42c78bca80770614062803b03de2fa42988a0e83df061406282a5008218942a2881b03de081a062c0410c4a1fcc63b80810abe159455b85570a8a211c37384bf16c620ec051805d018912fe0d98c450f11118e0258118830b01cc438403b8eaa00ec0398be3030a07bc103846303ba02045f788e30abe0824050858b05162b22231c0730076061431281ef0b7d08265df8706840f189440686d90516204402e8207054210ac6258c49000601ac47242078db2204402e877d083a31ba0f7c0a316c631320c2cbe30c4a193c32886e70fe6020441d805d09fe171c62688e2807701cc3128c79190e3224446808104ea08645f7829303ba157c2b2858b0aae125c1048207018a07cc0f784bf007606e4231801f030606142bb4c8980e602a4643c8350a8a211a63cc80d0a8a206a5f1c625008220d44068895015231e25e5c29301522f8a2c3c2771796161c6164c85893e138a641c3dd0a59295e0e18a5698af15a462b4c7d8102238a63dc29b055512be26184ae8b7f2bac3ce855f052210742df49f98abe0a4c55b82b0838f071c47389f90382286a5d8c347155302a40654a479552033a51eca3d148e2ec44854a3d91f607040e28a3c91f723d40dd88fa98e7002400d80fe98e309e460646258c4a2e6443844fb86c2142427d821498cb0f741da4c6185c6247a623c045188d315e2ff8532989705f4025817e986301a45ed802902c12f6e013806893fb009c03548e398462aa406241c7838e06fc0de88f0838f27f40e388e295e7010c5794bbf80ba22525d4c045023d2d862468ae70a752cde002811e85530a6415441b1808e06c24a8c951121202f44c14377808e0dda585c3cb02752b5603888e4959312f410447e580b601743f24ac581520d2c06646258a8a189245bc5a9140122d6053841d183118964468b610c4916a6380823f0fb913de2d484f6809b10ac150804c8b33125c2b844af895e166207ac50101ea08c2459c4ff033208c2456c4b903f9171e05084c30b8d1ef60538ad68be3179c60643eb81022502100c26304010cde1368c0c8083092c0204195854210ac62540f18086012c0a640418a8a0cdc0ca83eb008203c462c85f105061ef4456881b0f820d2c0538c450ada15c42d785571882032c63e88b28f7b0a0c2658ad117ca0fbc2138169072e01fc3de80a7188a15c42ab80cb0682210e24f84e08f7b1ebc3de834b093e29cc26d831f863e0d622f8c88d09962f94205879d18b2029c63841098b3a2adc622404181e20a0c14e832d17b62b146188bf107de05fc0be80a3166e04240a983b9183622b445988b5116e0d4418282d1008112c61468c4487d715140ca8337111a306c62c8aeb0e5e157a0d4c49f09b506562a2833703be0a0425880f10be20fac0ca8ad503f606a41158089011e1a4e0c68c648be32d8434943eb8a8a0a04078839f07d612460ef849089630cdc2a281df050209bc42181b5032a07ec25c84b1096e16ac5648a030be21a4434988ad11662ea415f850111692b260ef8281032a07ec25b84b1053a306c34886931591210e0ef888d09230a7c2658ad10612124456f464587de2efa311c1e304cd0cde19b82028563107c15843eb990622cc4568aed116a0b1c15f8a028407151444641118222080a1cfc09518c10cde627862518e612f421582a11896188c05181811616042405487f310761cfc421834b17de0b4420a855f0b2e171419b83eb073e141460a4623854210ac625862518f631cc150842b1896315c31284c7098612f457f8c850c461fa43224c85989613fc24d852f190a08c40a0817c990b11cc2718341100a2ab43aa4625989e18946394c83833613fc1184c8186962b5e56b857098ff032c2c4c54b0b11) (ReplayFast.packedGroup 6 0x32c657584d0995f150c30a467d8a86151c33e4cad95ae05ca629cc5305720adc50f8a2705c628d2655cbbf02b532a665486768aff0a6c2bf4ca985a219b2653c2b9056e329c54882e3122f0bc448b490785720adc4834ca785720adc5458c4f152d0c8e15d82b709ae134c1914ca585420842648cc9d169d18be648862f0022005c0598ca3814e259a3b4c01b0022005c2158c1b05422b143b44c91802e3242650c0a90679327e21885bb1739327607c84309937101c56645e78522179a64cc51b09c52f4e13d829b17a526161488984985f14041f18c2e992310ac6484c978322290a5d7c15b175e0daa4d0c4f513412f360ee80ab179932565bd811e8d0b09ec3424c35883a0d6c61a8b4899270a845f84c919836323e1508c488d0b0a645e946118d0a037c3084c8d867a165c2af4b8b895a2e2a0bac305068e05d2541c4011505197e62b865e9917140c2974c89814e256a4ebc9d714e9321e21083b096f70a645bd4c81884a31de200843a98af315c15b8c7705c2280a63bc2b91409315e62b849f18ed19ce33882bf0ce531e61f7816487370e6c2ec4c77856e288463b82e3147131de15c8a2898af0024008806d18ad2a4e54982ef06060be45474c6d884e0fea62dc2e105da246a62bc2b718ae316c17782e111d1318617b892298b7315c62d82b9056e0be450e4c5b857223aa62bc2b9056e31565108a2905ca23ba5fcc3ff17f1314e15c82b718a628741748a2298a70b7c1798a2a989f0bec630429384f60a4a626c29d02f9311e13d82ac9507108c56649d795060e644eb47cf81c2037439646bd8f9e1cac06f86bc9877050c5d44aeb84fe2e52533c425087528ce5338aea939b27344e28395146527361c983911399193e31a80ab0c9d1fb62a187ec98670014000811e844b00d41124c1d914a130441940d181a2050408f4c0b8a1e0eba604c48f1645300e1ab809d12810e8621a83a08ae711d455d4293848e17aa0f9c41f05262d3c260857303e5091615082449803109414c817c87130114014838887570eac1cb4be9808601aa5f2c8770a1a21ea482c3ff1791240e48182e112092f8e2108ba49797100c1c0432d801a0cb2155c27b15c20aaa5d9c3fd17652efe2dd843097670e041fa843a95770ff41e98aba97630f9421f45e7973a179c60b4ba1853e14ea5c8c48505ad2a86055860294cf2a8417d82f114cd2dce1248c6c807b071401e42a984fe0aa2073c0e7176513360f384cc87c30ff41f04b6d8042302a0bac29502e91f863ef83c10fc12d9613a815c81eb092c07a4a7397fe1ff2534c411082610343df490794d2241c1728a7296930a3460b48138db60f344094b3780660b2a550ca6d05ca29da48cca9312322a844984b0d80a605ea575c90b12060b8c4824ae184c2096c1164a9581a603fa1afc18715c103b61af80ec81d303a40b24a93952a2a4c1728a9895c3062c0fd4aa185c6248254ac2f105f62a3252fc5f5058e2c1423a823094a311ac1664a41852220aa494ca4514aa06e448448ff8496054a349c2830d2608bc116818701d10c8e20383228e37020c38d42138596001c22d40ed842603b2391c353111d030e54a8aa105e224a2060c471058d02fe06180bf129202f447640bf817e030445c417181f205c2061c96d126e030c45e454b92ce152c5034223810a020439142218446088247cca5111f206ec0e288fe91f323e40e08a4094a3294449881b914bd17ee5038c5311c917160db89ec873717141cd437d80160df22c6c4ad04ee17ea27cc00d000204120c0c4f90b19035606a8180864f2dac0cf8b2d064d04260848c1c95ab2cb45c1816088c709fc59d40d581aa099a009c01308c5163e2c787dc916709244594ac9811e03bc0b04ac58542084408f481b9036085a55fc94111ca02f44b341d78006075a507c29b0e4d13b600180010165004e009800d0161035606a821789da085a41fc41b015220fa237c27117210e7e0c887e284af11bc2814091880e03bc048416d850a0e7a09bc13704ae05b24c2c0a518310ac614982b08ec703743b145418a820cf22cdc4290b3525560c889ec812302440b148b78a1222da47dc90912160bb448248e38a12143c5e048b78a1e2ff21dfc0e1077d15de0ee8576913b0a54446489584fe2d92423c4b9187520fe260833c907709cc29945f18be2311241ac19703f9074e0cb81d288f713f423d481b8026003405a47378a1a1cda408c27d0b291fce2b285571761165614d8b16843f09c40ad8595043d13be2778363042d1f962af8ab70c090e161c1838509fa0b2a3b1c0e10ec51ea60c3818903a50cf6182834706791da605a81808e7f09f458b473787aa166a397c2990e4f09f41564707851e2232373c0e3127106960e981a503b11a460538c008ca3086c5004563897a136a067c0cf0ac518960178b48834b00ac0d24605852a31122dfc1fb006300c4236c46d034516a655b841888f70b1423d421f81c6087a2c9c4fd0a5d056e13880e302b503f601480fc8b23043410b403980722db22c7c851047221c2034c005001a01a22c6c4fd08b5162e13c8c57184516160ff81fb00622dca2b7c015000e02622a5c0c111c914de4aa8911017a261218fc31f166e026a196c00101fd04e65868138841f083c604820a863f002c000809a812f005c004809680830a54601403b8076))) (q (q (ReplayFast.packedGroup 6 0x6340c383df0a46301a28ac51d0a2a08c2339c6690ce20a842118015189119a62a286688ce3108c5f346598ce6253c33889408caf0a34316463b8a3a3052307c2a115b907462098b06816702cc524406f83a206240da8007001e183c4fb85c50372093c03788e48c1f061c4f641d183a22c64003800f173e01ba0e8c189030e18e412681d0816727fc0dc88f28133112c003809906be0f7c166801902061164281800f00d6183c31d805d016518ee0c388e91182238447983690cb1183e00380190206112c22c85030c1e195c34080e113410d7e003800f00d6115c229844b08b210fc1ab87a904260aec307835f156a18ea1afc189030e127c0ea42bb857631520bbc425001e00545a980b582fa0a7405a40b38c120266059824f06be0f9421f87cf0d1e001c0c5800f003206340c3801506ae1ea40368099116e0fc41f787bd029a238c26c851b03fa0ebc143812304ce05dc55f48e38312061c51e48b7800e0f9421f835708960b2c347800f00da02cc1af87cf031200640c38a67172e048c0a681051766148451e40b386be0f9421f868f000e003c00a88b714ce0d5c059806d01322afa45bc3e50d1e001c00787bd00da054a1afc00f002a0f942008a67016610fc3e7868f0312001c0c3835700da28f426c8abf01360a141af47cf8c721a3e128868e8f7b001c00c83fd080204123d4c453001e15aa3b4c06b03a9174e20e85d28e6f017458546bd939a275a349c2390cb9174e18285d28d1f127c3d4468d884e1cda116c007003206340c3822d0456140407f468b943210bc50b462b8152029c315403f927e252c4a3893b129a251417b803e8d13086c587813504811a0e2b583b48b8b1714500467f8312061c49e893f036e250a33ec4cb041519de4b181ed12e519ce506867183da27b22e2c189030e17144fb466d810a020c39c46678cce236c4ed81311321199e33388c9025a26ba333c129024e2442330cc5b1229197e00580010131192661785f501e918f620983cd193d18de14e8b1e8c673234606462f882a0d2c168833e8c4f31141a687bc8c4310ac64744cf8a16133c5d045e387ca17ba066c5e30199187e25e82ae822f0d8c08b83b28c332ea400285d08c2b108c14d853c8b4710942d14611884e14e2306caa1169d17be2008bc8805f038c5d7400980ea00bc00445d5809e2bd22e3c2a1159d15062108b4a89a72e3c1ef85d482e3104c0b884308013002455e42138012084a074c00901d113260048692830300240c041118012044224ac009116d121e00488e2815f002405742658012099222dc0090b8d1156004897a88a300245dc444980122f021fcc00909910e060048bfc81d700240754375801217ba1a1c00908b50076004801c866b15ac226830a864b109c28685388577240c17c82ef1439072e01682c88363121c0e581b0857311fc24a41f18052011409e806a81630d741e9838080c306440f8401b9382239c0938994802f1f3c35e4011800a2cca004c0090cce18bc030867c8013329c03080090c7a199a004c65f0022002400b82b9159a0ff41ff8435080202c405983d9003601ac3088343120d0ae632f8011002e10cc21280b30161046e211853880370184336801b01420c92058c0b10036046a04bc29715bd018658c801108a2018457880970cce18bc224800900e6091c0d184d319660cd45894061974e018215bc5e30861018604b86670c5e2e7c65782b700c20d042a186270c922fbc04085650aae2fdc58c84d2856f2e7c0308341012e199c15c801100120adc3178caf06ea101c64d840b00d632cc1e684310bbe155c15d84d914650aee317801b05760adc195807f07f206a4269437588aa112425d80970cce18bc00d8cb300e6136c19ac52518ad0cce02d8c1886630dd42a081b714ad0cbe14d853a8237046c51b833512d902c600d811b065e0cc44ba40978162197c21a809686470ba418089148237006c15c8a2712d60ccc51740618036018432f40b1959a197c21980978036018630b84e08037115422880610cce025c5418cb1012e01843338401159a02c40308667084232d400d8011084a046c32f8433012e0ae415b83df0c321854319860d1952042c4ee89e305e619cc19189e48c2b0184333865f0c320f7c2128433084232d404b8a830a8a18541918c528c3301843338097150619b4192c5450d0502c603086670842025c541868f0a8a19da04bc0b100c2199c1ab8bf909720adc15d83ff012e0c92058c0b100c2199c497865e816302c422a84510c322e9c50784d08c3302c422a84490976197c27186178a4a01ca058c0610cce002400b80b10ce2187c04c808315720d4433646158d161a3c3468615186a18da308cc7305721884344867f0c220b444cc454194a606ec53140b180c2199c0048017013215140588ab90ed2005c00884cb016a2d8c25e86610106185c30c80ab083a15045a747698d16020c31340b18a8a0d0400b80090132004465a83470d16132c3b480b100d602fa65ac0610cce329e1f2865e9573197c4a4892f886a10cc56646738ce619b2496cab9169118f6317867c89a7150c31e406180c2135c317867d19662c6415c801100120adc0368a3280c318bc33e8b9f0c5e32d42a1863d1966315c1a68011001232bc0378061194e134c28f892d0a6224ba65ac62f163219f2659c5430d05) (ReplayFast.packedGroup 6 0x1465ee81ad00a22d5203bcb930b92100421182af0c2a2cf42f7807704262f641fd44118a16046a1fcc0ab12b50e76208834507030c145a780ab0982180a1b8c40102b900d60ce8b8700690d0e56a89ec8503123c140428386c20072140cae905ba013c1ce40f587c6092c61780f50a0211e4295852f013e192424f84c309662daa119c50f0a1200720bcc475058d03c6263832481cf0d14218408b81e62a9c0488afb04ba022c07380ff0032096c1f180f102f108ae14e80af02f108a61ab8bb0842710cc2008b570b920abc03b837083df0b5c57a844300020b2a0d0c2cb0161014e029856a83330b5c1cb84c7023506362c1864106fa2c020c5c2a10b060df43404189809201aa003c401050a2bbc0038164830f0ffc33d4185884a100421e413b80b608f409d4173860a05cc2b685710b5e155c2a4830f018e0b9419c4183863203020c0c4b90b4905de04281dd18fe09da0aec3e514cd04d609a815d0d42038c385415d81ba03843af41358e861bbc06f885c823f009c02185f3003e27f2004c21d09ee060a003c007001103a600380e88223001c0c040ff800e0442075c007092902ee0038486815f001c05740b3800e116a04fc00708a90266003844880df001c1fc4063800e0e0201fc00701d5007e0038450803b001c1a14019800e007200ac3050c51003e2608bcc800f01bc01f8063000e0054286809907b2092c1094007800e00fc12580990331001e01f801f0c7206d40c4800f030e001c59f8a3c800f00fc0318007001e006428d852503dd018e331803f000e04d404c824b046e197432b826f054e167455b862d1692182200ac007003e18e40da8189001e061c00a8b3f033218c40ae80bb12ee193c2a3864a807f171431c40078c7206240c3803f0662001c0cc80a10542084426b866508a6003c57486790cd619d41a481a0800f007c01f86390312061c1988007003210940318b8f01fe13246404063884a00fc31c80990312061c198818b0d0e0f94563843b087e0ffc04f84d9156500fe01f858302ee066201fc019001e007c09f8ac50c7206d400385e904a610a4114819907b210dc640806301fd007e31c8189001e00640c380b3003e066401f825b0422048c08f8c15030a050c28d8a3c830b18e40c481870662144c1188459148608cc4d4403f82ba18e40c4800f0032061c00a860f0232048c19283dd017600fc22c8185066225fc26b868b0c9d06160078015017618e40c48187028618ac4bb403f831a061c125822a803f02cc31c81b50312062c0078019030e026401f824b0232047c21283d9190210dc00f809f030a0a0429081f917b628f204fc4570896001c00a84bb013e187431f863512a500fe04c80b30c7206240078019031a061c198822b046200fc141851f003e181c21b84250842048a303c639000e005404f861d0cfd02ce31c818703122c4c0c380b30a4a147c1188099026b199432e40b38c7206240c380b3148a29540dc865b121102ce4c980b3030e273c0958606816702cc303812b026a2752119c187046208cc10e80990ca9181e304865d0d0e1992119c639031229640db8a64816718e40c481870cb61a3c1198521016508ce279821d031a061c305866f0c0e151c1198283003e184a337c24b0d0e1952305c66f0c151a3e095813311a9196e31c81b5000e003c03646558caa151c32d46398c720624003800f030e1a3c24f87688d2713640fd466f84961952332c5470cc918d6256866e8993001c00780150132147c29284c88c6318c42a386348d0f0264563801e8c9702ac325461d8c7e1874043866e8ce710841ec8436833319cc0cc4681884a19c4624467d8216322215ec2bd07f519ee2128357087919ce2a385430cf519a60cb8c26806b2dac01a83868a73123457385388943138425084e28ca731e40be4619828a1862326c03716b5164e24d859280ef01dc18a8b0086df0d5c21f431785960b3418b831306de0fea29fc34d0a7d171e21585c68c8f0bbc62d464385e6313a240c413090115061e98540822f10a408b40b187fa02c2132c26304c912ce2598c3c8c83312c323431f86fa0c7a074c28301d118a620a8c7484ef09dc616461b8bb22adc34845ff853608420aec189031605722b7c34d155114fe0548aac8a2b09c460644598d26194a1afc365170908b60e880a515ad06ee47e81bb1245057614f867c807f06340c382810455007e01f83d902ba007c01f86690427003c00c8ca503df04643d483b482bb00fc286866880c7115c229844b08b20ff410980b0803f00fc04c824b030e0f6c09284210716186c0c5843f086e1ea42b78ad30ade0d041368189030e07bc0ae893d129624fc4a3867f003e018a0aec1ef148e05720f7c081010619020f6c2d113e106160c68187167100fe04c851504b600fc1f2822c807f19a4482856f0c3619cc28a800f08a62ba41af8453120a116422b844b0426096c3388019001e108c0918657013209b40c48007031a061c1258ae103de08ac0a884f30a72036c0368513183e06d45b98569007e17fc0c28533137a07b431485f10c81145633486710032003c21186730246026429e853f0a2a1a0412581ee830b190c32681850d0d07be2298007001e061c21f815109ae07bc03646818cd20264211853d06be14560038019030e0f941ef80ff0a2908b611680070032)) (q (ReplayFast.packedGroup 6 0x329410883250c0602dc30880f7069a181a07bc4b904c6096c21384d7182207fc4b88093063a0c6c18a896901ee0b8c17d84dd12d6012445e4611884e2f9c65280b70a8e180c216834d06b225b2307c30501562b02305cc0d10d5181e05b86068c1321b443582bf10d1181e4b68603814e02a43c144b3897212cc26d8499003917ce27f849b0a5d0a3e147879e8bdf103c1828345067117a61ea835d084e1434346861115960eba2cdc3b3075e04545a344eb87aa166c1ea850f09d517161d281fc8b7f113c221850f0b73140c29345158e261bd428a86aa89bb137404680188b4b0a14047837501de05a22cac3f116e1066e0cd8c691789137626e801880af01c402b453b89a2136a290ca910c86245c54544f786c20eca252c4a5096513ae1ae811104660b145e544dd86ea1802264c3550e45123e044810f822a043a047c089011d11be03585d1008605ea229c5430f55043e08780188897150c35d414f821e03940a7430f86ea099a08bc08900fa0fcc557407587ba12fc5f9811318ca045c597804f07e2006403a8aae8453013c00c41e584e217c2081c00d0002040a0d7c09f098e0cba0d5cafd0275069605486328317027c5d0408f811e006206bc4eb01ae0d920c0c28d0be1055e0d584cb053e127c61b853b0a0e026208fc5af188103b61ac84dc8193026426d40a3821a03943294031834a14ba00fc02d02a5001e0038b9f000e123c0188671003e08a41f28545116203243b38083066e157c55b80a30316114a051c425053a05fc21f80a3068201da064c3e51902062c3df81af00fe02145778818803f2294114889b01921e9c14a80ed11360f942008ac70876215c21f83f50682029c182801f101602142c684f309ea0484450401f91262b1c42b840111360f9425f8aed003e2abc16488a109ea0afc4c08a710096047c2ea81510a4228ca076c75901d309e42f840c991360f94212829d02fe028c182834719020f843ac88a104f2020c44982bf061e16d42ad8569019211bc0ab805910ae036c47f4031891e001c26480e903020f940f2836f092a03b401841e587ca109421f8437068215144228479116106060c083e5120a1254076887e83030a84340800316c6028c5e783e107ca02cc21f82c909360d0450180771412282c04182f7114d03a6264848f000e13dc0c08371080207941f2843f06ae151442288b10f7e16cc0d780e9089513de24780070bc61d4a264c4c9091e001c27b875904f2229441983e5183a02a420d863311360ffc21b835702ba1e9c158800f0ada202c2ac84b9184601fc32244f7891e001c200815d016e12544b344c9800e123c41983e5120a226c2f184c90eb103b61a380ec8993020c3f98c70891f22242a3848e83cb0a3c0f244bf850a2b22154c24f055112ee12785ea894f126c26d4495814e02a43c3448f800e2e7c437448793f231c223cc083015201da22dc0a30c6d116615885710a9220fa003c0070dfd03b60418076800f001c05c80ed0a8a19c44454453988a1efa0d7c8ab014e10741a3817283170a3c14687be81db001c05c80ed179e151444540ed817203b400341818a8a1d9a076c87f01da209c3cd845b0ae2155c43b805d188503b62a2818b111500c62a288b0800f1bfc05c800710de1d4c22c8031030e0d5c33881810526114c2af8ab7091e1e6a018c0b90ea611640c3803101da200c5b7845a80630d5c0c383ff04fa00c463d86150a3a2412076c7870f5a1dec054805d18f900c605b827d0972137c271811d0906127c26882d7035e01c42538aa500ae02fc0fd8093011a00c41d280ed0031116605c8753090e19c4149845908f222c443087b30fca2e7222cc0b90ea6121c63880830abe116455b879b0ce2123e302888a890f121c43f4479853211643938478890f31c4041855f156e116422d879a88b3109414c86850e4e2e3c04e810108b224e223cc0811029116e20e8b07104d116606e80df10c5115e27a883a83030a4c14b827d0972077c0c0873f0b7e138a22ac51d00e509de0ee827680ef2aac61140078172001c22a85c900ee01fc57580b70f36029c08e895b16be222c02e834b056b010415a80c688ab001c05c87a708ae19c44528295014e107c22a4457800e1e9c20e88330522029422ac89300ba31ba074c07f155d02b65bc8b050bc1001e05c8401084a225422a829d0b4618dc0be80ad000e03a44058857030a0d041ab8b8f11362284042830509ea163222ac0b9112a10942008833030a0d041ab889311360c142d9880b155e01fc0c588a5107e16e42d78b8f061e0afc45040b9817222220f2c28b108902be05781e486fb025445640b988aa02e42248c1b0b060a84215837d1891115644480b9112a1bfc1a68299188e1d4c207884f193e0f3443b445397de2e743fc40b99112151c05c886e88a30294635444b9032151440544498a86151c45240b9911202e4109820b852e132c5d08b3b00e6097c5da820b049a1582109c543111502e61098a0f01721ae437286d70522120429f86270e2212fc35340b98426118c05b8a0f08922cec13d80b90e7a207c1a6863d1071112639287870a7e1dea109c4490896150c109444b8896150c38c444b8892150c422876703a215b42ac8b9d1732219a224c5430f7d084e37f88270426104c3ed834d0359084e13f8595111506b605282910665) (ReplayFast.packedGroup 6 0x37406f885e8427021c2a18882831f020440040e7847609a415340878a8e021a067c0dd019d021e043864101cd027e60a80a10986027c24d8507098e02641ac84e282b309f463d40e780c2039c003842d010e063c56884c9046a05641ac89c6831f0184073818f000d039e043821304fe01840038aeb0786103405b822f06a6047407383c3081a17642cb8781194202a425e895f065e147463d422f82160f0c206829b162e1e043b58345056e186a109cbd3141e027403080070786084c08e89c91276091c117852a848f1154568422f816e0fe4259421387861034085871f0b561e320fac2d110d1063e1e1840d068a1104218415982161e4a05cc3451921021e04380b9112a0c7205cc0b9010e0c745cc80610426150c08e8159021626fa0acc6290efd021e05c8061010e063c5fa8158831f05ac3428543069d021e05c8061010e29a40acc61d0c2e11245ff83c30b7d021e030854314d2063c1d38293048e311c130828903ea1dfc394878b095a021c0ee858b09e605620fac3c3021617a20c7c81917161d9a0acc27504f60aac117818f01b605642b2849703e909ae27a83be8173150c05c872f10e502e6030842d0a8609ac05c8873050a2e540308a69069a0f0c21885d9156e12443cf426b8a8629a4445854304d621cc14983a787860d14225843084d70f0c2a1826b08a620dc08582910bd109ae1e180e704fa17642ed8ab70ab2124439483a7188e091c130826a8923290460b415782ae124203cc42b054201e45b1464198362c9a30dc05b18850d4e1e18353081a186c218425584aa3032220c5d9156e110441041c983922eaa225c5db0ab2112c3ab43a78e522e743c840f797f60992030c0f700c2150c5f5888280c30d34030411f875a0e9c293406181ee2fac030811f0b13150c329411f80c203dc2c4889500262fac2a1864080c303dc5f58061002618742a1811f081e10c41e68beb0a8e225a08fc11f0bb501862c480f70cae150c5f58013112a19b41498b8b0e960c14256858d00c213cc27a87310eca127c12683d50a5d195e07b801317d619562a188068b1303dc5f585888c9f017c47a45898b12150c32786538a8e1c22327c0f7052e2b943558ba70db6021c5ff85650b621b6c2568c248c9715942d88c408c93151c30b461d8a86151c4074611810a1cd22c4c5890c21114e2a384528c23151c30880f68c2f150c3ae461197d60c722c4c0f7052e2b942c445e9868a05c22c4c0f70a8617fc3ab85430bfe16242f48b8b0efd17a62a186170b13104c14985ff0b120d142f445898bb61564225cb9d10a503de07b85ff0896153e2a1882a80c302142a7858900c114de40984308897112c2a1853701ed112e07b85ff0a86184430e844b0e5e2254320c6db17161aaa30ec61101ee150c5cc861c8c5309fc44a8b190f221dc456a89548c3b17fc1a7c79f10f6214c44a834f079a1d5c2078c9e84d7308460f826b0f75185e39785ff0f3d184607b85ff0a861c0c2ff8413068a2d3c55b85d90bd313ec21845bf868a2efa2d5c345193d152e1c086ac8a6f17fc441452b810a1c6a27dc3cd10f5134e38682bf0e2d12ce04180850e650dd63748b4f0d7501f61ba807c893b10045e141af889a06ba147c28d051d1236009800688db070c34443c987fa134a07bc5470992151c410854701ed0e76207843081ef03dc1e484530c220e7443943c981ee11b4213850d0f26104c5a7860f156e176421883c90bd22262236c6b50e0a11b41ce870888db109c35a850d0c1d11065a78792876f29cc3a640f78a8e32943088ca501ee150c41b83b58b66203a1d7c543112d0c462aa85570b5e177c18883e908610df63f88085105d0c3e27d84ff003903ee01380fa8533109c29c4233842e0c3a0fdc5f50b5607ea0dec537037a25f2104c4c10c65073e1f783b681270d7401c801700d500e601680290705005e02280491749004e07b8ba7002603dc30b801307ba0f540e780f70bfe09f42168073048e09342918093089e110c00b848d09c212cc1ac40178886113c038842d0c5a0a641ac84b90966122c00b820900b600e45198232802f0404315801700ba234429888ce853301c427084e3091612e406086290a4218ac02d8233820204d609a88c4802703dc009807283ff029c054878a802703dc127824d048e09f421680710026126c24c851b03fe0ab424e80b704c611b4349854a83ff09f421482990c3a078e1d783b28027093c1268071048e09f42ff80930a1e16fc293835d00260d6425c84410b09004e28784e10916302c1da84290026152a049c37d06b212e426d84d1088a078c0ff81fb0126068a088c233022214aa1d7cb75075d18fe09688c08a77197c4fe420980b608221bec4e1094213420e7c0f700e603dc5cf824d112a17fc5d381ce844b0f241e685431151073e31f84b902da211c1be822503c6073c221853a8c7f02dc038842d0c7b0d642a546398826324231bc5ed191518d62a1870c8c63150c364462d8a861c0a315c5430fcd18a61a9835510e911ce0ff847303f113be277826680fb0064047807c822f078408b461d86c213bc311801c893b000459a868283a712740e943c7878e32aa309c29503c918462a1889e8c0f150c42d40f781ee13762a3831d8a8621ca0d5c0e1079206ac2184315896e111422186690a7503de2a3842717ce)))) (q (q (q (ReplayFast.packedGroup 6 0x9d613a8087043205c414985470ded09d610c817104ea151c10c817105260c7213ac29f09962b4457f850b00c61334253818a818b09d40628b64875f151c1d741c7838e10c21a2c919068a2a4c3238c6087d70bac54c43cd926623741cc8920874f0fc45dd43a387760f0c37e42318a3e08c21cec1290c7d0e062a1871686ef111c28843758a861e7a0b8cb990a8e05c218fc3bb0df905c637b831f028201442a383c30f260a44085834d02e10d4e2098b4f0692327218fcb99063d0cf624f852e86731264031431f800e0c7c0a08547063a123419284bd179a1ff218fc051061f151c3c94245849603c4122832509860c3a155c3dd17d909161ee8c0e81f30f0c07c41418282207207cc0f90d2105065cc814081f303e413b41c78b762fba028c051038e1a1440e41c780a205062a3882080a305042a380510e5e2122028c0510282151c0e38051055201440a085470fea181c04585b310a9071e5cf87f50a7e1d02028c64100a1066e0eb8be880a3151c0a086070e5e151c0a08607038e09340288245033614fc155831f0672067451e4339800a00040eb8c9516a90c7e12682ab1702149444a89290d360f343a142ab8a861f4a122caf300d22d545bd8c3a838f05042a380730c0d066e2a187fa82830aac18f819b05560c7c122854705560c7c649824b0166013424d84ff0be62f54140858302820514459823116d6071c51987de8657016c066431f8c820aaa157c3bb07822242155c68509b903361a680a9019a09da0f4c74707821d0a0f0c1e10c01022e2c1810d16c6324c21584070116188403d83fb06ca111c059419b8856092c05984ff03d2066a13cc5b70c5d09de1a6839c84bb0a344964239899613820c2cb2d0309036612e80d8824700140008122825f26744c7812f1181082649580c305da247a0fec0370595067e0cf877c83f71df40cf878e803b122400e41d598662ca20dec239192d067e0c8876e830b0e8c0cf832a82e72f44592409d860a02720adc26d02b503a605480a70d5d03462d986d4813b10542e6405989962b442858308802b1c0400a809d174e1bec397805901a203a43578695015209e420d820881d3107c14a80e9068e0e02068c0590e5e02dc13e85c900fe1c9c13181730d65016639780d1030a06f435d86af04f20abc2ff80a9097a0164003418581a21cbc0c28c710abe2adc36e8375083217fc00340d181a20a2439341bd941e1aaa0c2c6990d560d1c1578305083a11020b9c41f060a0d1c30280a70ae20ad42a481fb107e0ce44b482e50dbd03462e4807f112a118c06881ff068e10740b9870c813b0054380818515d602740de81fd0da506f60ea818505262bac04e82ab04ee1a5c0de86130d9909de0c28aeb03aa0a4c1fc8276862b10945c7427785561a6c1a38305188216342d684f5156e1a9430283fd07be299c34a41d5830a2bac338871308b61b6a0c2c1850da607543704185830a02741558940837b1a5c35684250d0a2e3c08083a681d303a434c4185880222545cb8007030a105c0de82770aee1aba13bc2770db906160c280d083ab075404e81d503fb0fac35141d5912a118c35b800f0e2506f636583470a9506160b581850b92118c0ff807f15ca0d1c20e82891959061615581851846157c55b8197969e1b720c2c6970b661a62068c89508c61aea00ac701002a1bdc2a280d081f71afc11c86ea81a319c438140158df6005437b4059882a18ca017c4f5005d005638080d10a8a01640c2805901f61acc32086c90e1a02a402f8c430aa615542cb8559002a31c400386ab07b2320202cc6dd01f6029402c8341060a1074258860d130a15c425e8549032e046c00380150df1016602c869d087e0cdc1ec855f0b52001a02cc0fb04de0294146816b080202dc1a38305083a12c43068985195a2adc2ba84bd00fe1674153823700b2065e1a986c880b301642118439023614e41ef81bd089103ee2a2833d01f6061637486410d5d03ee19e8c3f030a0c541a080fb08f21aaa07dc49f0166013425b819703fa03ec0ea4315990a210c25584b7063e0ddc0598c630a290616212849f08020a143208185062a2abc5c7819309a6280a19ec49f08aa1ba42118411060a0d1c20e84b1014e2b042b885070a9202642b1833c88ab05ac2284441897a18321bbc6ab01661a5218fc49f04922dcc1bb858081a31c0422080d10e0a19c42a2871281a319c418f86d10e1231042d685b5156e15a43028c710d6a034434f431f8ce211542a286da81a30a74212840119022e5c2d1817d01a20c7c2f0445b87f21aaa22ac545010a19c41a38c410b5a16d455b855b0962032c22d86ba88a713b45f4434f869e0b5a225c0c106f6138a224c6c516ce1b0a220c6fb0dba16cc3674411898e10420adc15b047213a21fcc64b17fd09de158859904ed0e9e36686e70da90d4e02f870c869f175415b434592322a4c33042b78916124c10642ab810a020c34b418d81423294200818c8237143408d4087813e021c155418d88560a840c642ab8a8e21aa04fc21308c6027a13dc4c90861027e2a3808710d6084c13d8087085a306c04f8751104a14fc400427b84260a6c6238061010e084c43f83c3081a091c42687510f2e033c64f85e7047a0d0441287d90996210a067c0cf173900262328008848f042c3cb422f845e1d140708760845f) (ReplayFast.packedGroup 6 0x446207834d038e13ec3164021806208e407b80070042150c018880717de15942d88c41110500861eb82970976093c12f80eb0936127c24c8021098a0c22075c52f0a5a17b427e80eb00dd03c65cf854301e200c43ab40f181e603c401880e90c69021604284ad081a31042e980a70b5a16bc55b85db02de0e3c21840f78a8e03dc086c031063903c62dd80f081ef00c407b8111173e18b207bc0f7028a043207bcab101ed0516018865501ee2254018814502b2003c1ba41598062103c1a6837510f601744c24145973e048207fcb2d170605a207bc0f7006208e207bc0ff091a00c407b854e824300c431640ff806203fc11c410d8a8600c441540ff973e150c018862d10f60d5402b40f7806214fc32a40f380622fbc5ce81e681e30f0413b40d590360352051c285189612fc051823281d30d3402b40d181521e1205cc1d1014a0a440b940578786103464f403180ae00c4046cb9f0c81015e01881af0536015c2658b3b04be2c641844057806217fc003808d01a2047402b8031141e02dc05c867d0db902e6052895b02161a7421c86ce80af00c406885ff000e02e4126805681a300c412780b9006205642ff8007011a03443f7834d014e2ab439d40d1881e05645838ab70bb20a44313827707820fe205cc08d006205643c087750a7e1c7a02bc0570f010236018827f053606bc58b80b9080a023456884cb17ce17ac283851b09b60fd402c851d01ed0236018857f0bfe09fc207800705362c5c046878101f21b72046c05701f20d3435f898500be1be202bc6b307860cac3b5403f811a05b401f82d700ad033604382130862176455b81970d6502e601885ff081e001c14d827f0afe06bc05c815715a2132c2f585070a36136c08980630682021c066831f0861033604385db0b5e1bec62086ce817300c42ff80070afe02e406683c307761b8a066c0310bfe001c13b85d90bb62adc22f80cd01f2065a066c6af04d61e1205cc0b9006217fc207800704fe15fc066840707460d3431c84310bb6177c22f85570f320d6c2b7807f02d2036c27a836a819b001c043821301d2033431c83bb01a21c3a066c6b702ee1ab205cc031016e17fc003829b04fe2c5c2bf8095010e02e436e4095885a02541d1807107ce254205cc007010e084c359831f0c7100f60c78382806300c43208547006202e45f5803d0f2502e605b85470c06259a01ec00701f21bda018c42d007a00c4026c29f15a2132c26781a90a0e018c1ac8112806300f4128849f00ee02e40268251093e00c40a281d8806302cc0e9849f043200c203bc50d190500f601e801317d63294192850d07ba0a6425e80cb043201dc08685470f922f343e140cb864a130c078842709360a0c1db40778a4e2e1c589403d807a001c206854700ee306c05084bd01960d343e487e10fbe02a413c84308197306c003882110d20f0402f80cc80ef001c10c807702ae2b445f383ef07ee06141cb87d501961ff40fa8869014e064402f897915b223da065c7a103da1dda05cc54700ef001c1a9830e807b00f41398007081a01dc60d80a1097a02e41e08547105a1d340d2886a817309cc2a384c90862176c2ac860b0e9901de05c807702ae151c3a6886b17161ff203bc42f00ee151c139882105221d342f8886a80ef151c39087a30106180c03b40b9881a02e40ab854701fe09ea05cc0b9061d00f60038219007a10bc1dd80cb183602cc21580a1054201340be8447093601e46248c510b22000c57d8267050a06745038b1309aa19643e240cb877610bc1dc80cb02ae2f9c1fa854710d621b43fe8121010a0c14279858c81970eec217830f0a8e21ac410886d045a03cc202807f090205a414287fc81572d3c2b885750a9202aa01ec03d1836055c0af830f0a8e21ac3fe84ad010a029c18880ca813b151c04e403d807a057e2a384c8807b00f4003828102be02e62a380b8850318e4187415f8a8e1e0a086c5470ed900f60928219016610ac60a82a1050205f4223849b00f231246288b63021a1644001807b15f62f5c13383fb050a057c0ce89ed132600f43284163965a2e0c0b1418b899e11240c5403d8bca18ec53e890914ea00f4522434987da18d41c08349078d02ae20680ab0719116e2a1873088ab150c42942398a861d5a0f3c5430db5044e11c811303ce127c02c442989ae146c197422b8a8608aa1f6c5430d5500be1ad802e85030a0460a435390d20f041a98820871b0fb41c685ee8173103443580b9104103fe2ed855901fd106e27a85c083db06440f640af815e2bea04ec86b013a21b2115c22b0e710ede28683dd0b360c920c6c5e303190a5620e860c813f049404f4213869a00520f0c28d0529021e0928086835f110c0d74171843205c2046c08d03c10446092821280430f540884009804200221c1c6110ea10a5614a8291106d08ae115874a860f132c1f18be707ea0fbc0c5849b17f6136a115c1910e61044e2658239083611a40c540ff876e21aa06cc11308060d7421484eb060e0fea057c3e301e61014090838309fa2cda048c3050b19022e045809101b2043405780fe81b30a74115817d01ca028c1fa80d880a3306c028444984ca12a2220cb9f04e910e65b78418883f20241dd880a8837132c26f441791360eec44c42238a56088c3bc4145828a160a1fcc7ff01021d3a0c7c083031d)) (q (ReplayFast.packedGroup 6 0x13601a800715620a141ee804d00ea039409f81470b2a059c047804f0c7901d625f828502ca05842478594809b00d4003803b097e077c1428aa707ba053c0268089155e05842ca813d15b611cc2fd84d90c6d01361ee810f003231940a882d505b500ee0098035000e00ec286804d06e211da026c035000e0f740268063884231da026c035000e00ec28682a30176143c25f8ab1050a0f7405b8117021e01d4128851b0132018c026816502c205341f78c0507610266142800d042e188c26880ec80eb004c01a8007021e053c0a8801900ca163c04e403b806a001c03a80b7006a001c25f83dd022e043c2ca8b97006a001c03a84bf022e043c63283dd0b2a07dc1428165007601240a882370132027601f80130139026601a800707ba12fc08b810f03ee0a142ca81650076319416a804902a209442138c6d06c214f406585270132098c2c2404f822a013c632409d8366065403ec4b1156e09bc61c4063850a03bc0728232809b0a141f883630b4a13ba01dc0ef01ca01f201ac013006a2b1c01d4035806a2f7c026849d07ea0f9421f8357015e02b42f1803507160d3c031854510f6220c44382bf077a2882031c60910da07d443483bd151901360098851006a2f7c026406180261f72026c013006a00fc2a2809d00c2223400984cb18362f9c0268ad1099e1df41f783f70b1e067c283809f0f6a0614031818b0756126c23d87af0f720ef41688a4b0a3a293204fcc411856081a030c013051a0184026858f0212201204ec013007e151401a81571119025600984b10f39022e128833c806b022c01a8095158e207204acb9f012a022c56380350a8a212204ac08b0802057404585e3006a2b1c22887908123004c01d408b802600d401d808780262142028c25b163900d601a837100260144414406180262232028c01300c2080c0284061802600d410c808b08560a846288c1515f6028c03088af0b66205a030c01309ea015c0ee85871101015e009880480a3004c01a82a910e100d6028805700c20f942f1849d087e02dc1fa8357015e02b42a287bb0f6207fc01a87b680c3015c02cc0130f39015e02c83e300c2015a042c0131051018624e843f07ea0d5c057405980a2015c1f285e308a202dc2a28841107a07fc0424057802611444144051973e015c1f285e3093a10fc05b83f508160d5c05780ad00c2180c0288059010e20c202cc34109ea01643f8882f06fa024202cc05902ea0252028c357015a0184200828502ca036c0284061816e1e843d187a50c0600d2028c0b70c060144418882d00c220ba028c08700a20256042888e80a30d6c028856d0831021e4518175113102161de898280c30ef4182835b083501661da889e80af2e7c01f405189ea117c2fb85cf06da0c3422b403f802621c201ac2bf077a261a009c0510a8e00d4009803f0f25014601f84dc802700fc26e834d0026055c01f805104ea091400380f500ae01642a3841f010a105a02cc413007e10c404e85d880af004c5f383f715a2141c28284cf099600fc0288275048a001c12580f50826018c0c585f30772151c43681f508620d6c1cd4013869a004c0a08547007e014413a8245000e03d4157863880a3151c01f8013109100fe220803f0026115201fc03f00a22f845758170807f00d4009805900ae17fc00380610d621dcc04f8157007d01862ff800700ae01640098061010e055c0a040878026016402b85ff000e018401a840f040a00fc04380cd01561bc2030c0f90d9900fe01a80b700a209fc14d8b17035e17fc04a811d16c200fa02cc03500261e3402b805104fe0a6c00985ff035e2c5c003805902822b4426581130bd6141c18483410852099426d84b5010e0214378405980ae004c2408059010e1bc202cc05104fe0a6c58b81eb017212f408383ef01fe0cbc2838035040a02dc05281af00b20d34116405980c619da02bc57f00a300d40098051141e09d402b86cd0ee617fc07c800680af014401a8275002617fc58c8007081e082c0a08059002610e405282910d360d34199872a80a32f4c2ff8007085a00d414d87270026015c0a080510ee60d3431c83c10fed0146009842d00ae050401a805100b314fc38e40578536015a028c5ff000e0a6c009842d00a2050402bc04d0976097c02c405183a210e455b85d903d209da01ac01300a100c611d85a10a9a2f1c0734021896221ca009c03109ba2c6407b8013173e015c13f85eb0042001c2468061080e086413f80ff046e00d4018834d081e089407480e1035610c431585dd0aba1cda074c0310fda0d3413b85df0bba155c2ae813b01b605a403f8bf680432e7c02b8895006200840904057973e004c02b8007091a018410c8101006201c4074822b08b6103c1f6805b01d603840d588c306820c9a075c5430ec903a62078031069208941a68c9e80af10345cf801300620d241a6805708b6150c0d587648027004c01884dc806b01c401881e70c6218d40c8864e802703dc5758012804303e41ba40138a8e00c4010848d006a192400980e90b11004e1f1803101ee123400983af069e0f041688a74806b2e9c07b4021821a03dc018821901e2001c010806101e60fb41ea80eb0456116c01a807100b623d2079c03101e615642ed81110a86103c1a685368223150c08840eb87aa0934075411180620442075c49f01d5) (ReplayFast.packedGroup 6 0x62c4744035806a001a0f1ca35037e287a0eeca251462063451d40e387fa0d745d280e307f5007e0878037003d0766469839911d5052e0958920828f110c16d414380020b32054c0a90f010076297852d003a138207fc12b034a262200ec4e7003900ee01d81430296051c1b780fe83a716545d1410f83a6043a07fc1d116a2001c35e85170a360f2407f81cb03a50756016817483a7074c0cb81bd1439074e514818d144107465d183f10b2a2e2464341c7814e04ac4b541c58106029c1a380c70aa6155455b855904aa31120e0c42107620fc421d415b87fa0e12050c3f30141043e5368a77031629f207fc10f139500ee01d824f007d00ee11b803b0286018c03a826d01fe0a9c2ce8ab70b06025207fc0ff0b060402043c08700c6100c0ad807d04b2087a01dc0910075003e17c800e837f0bec00741bd85ee003a02fc05f001d06ce1a8800e835b0bd400741ab85e6003a0d2c3c5001d06861de800e833f0bc4007419d85de003a0cbc2ed001d0656175800e83230ba4007418f85ca003a0c6c2e3001d062e170800e830b0c0c00741698602003a018c2690061053e0a7816882e711fc0b940c196f203020c0c0770331035e1d480d682b311ac58a411b847e08ec3e540fb81f6056436040fd880217840148ac281f3003c15d837b01f901de03b811b07b214345cb815515961652075c33f07d20cea03bcca500ee0604065c0590042033203bc4270a1a0f745f38185019602dc07b853900ee149c4b8896500c2070462f8227117902e607580f9037a02e20c2c251055506062ff803e82ef0f2c00741718a1213da0a7c14f13d20e64551416993ca2a641ca8a9e82ab10840b4405d80ba003a0a6c34b001d0506317800e8177053405d413588e22c52095c2d1001d030e061800e8227044c16641219466003a078c075007d03be0a0800e81cf0d1400740e5857e003a071c07b0451037e0f1852c81930f642dc40c585ae113c2268af5001600341af40bb82560052057c01b073a0482051c2df001d02861fb843a813b027411f823d01c90276051823b015d004e00980bb01d6038c07740138026037c04e4021814a08ec13480a1051a05ac152854501ce09742ce8007156e2fac01040a58122021a050c16b016e328a00ccac70031003e0508869014a1d3c44a84630f2a21ec0078ab110ea2bac22c8822801f02943a787ff014221a4231887b112a1e54575800f10450296050886901e2032441181350ffe2fbc04081dd0abe031455b84ad10ea061c3ca82b1014a187c43d41358192208c07880a110d204d429a872f0f2a0ac4243856d10ea15641ff83570972308c26f811700fe120c1d38645094a134209ac0a110d209f40aa80f110f617fc6088811175a1f5c03886f900b605c46008685062a075409a41718df203c430a85ff046a2d7c46940c9814221a40788671052621ec4258b9f0df22e742af8565156e16c40b887ff188221d40c380c882e303c4338887b014221a439780c98c0a1e52050c18510ea03c40c0853504de19c441180c90f2a028460a818d097a2f940b8874e819306040bb86f901e219c44118411084610741a383050b66183c14a81ad0ffe141c25e87d7093e03220c2c181179e03c20bbc0f102ee178c0c0c54510f505de3a7826d030105d61658573059105ce5a281bf08f905c620a81a482c30f6c0a6404b8b06012c5b1409f813e0394136809c813f09a4138809e81ef029c05480f681ab0354133406991ca01a44c9415f81ba02044c986251281057615b82da8187030c0af815d02c224820b7c9c5024e26620b6c24710fd02c60d080b1006e2aea0b4cb43087503a624f807081bf037c074416781061842088c3670221056e031808702b601f20b2c16514ba06e45274165838a070451f416182be0ba4498415f8186057417e82e71245057618082ff07d5030e10480c306060bbc54b415981f62cac376414f87220e4c4f5414584b608020a0c1410a42190c19141339396049c4cf412f8fb208fc435412b825e04ac0938133139104ae477812b11a5041657b8b75001a00040a8814d049604120a0c52102820bd416f89228283246c1758a8e827f0fcc5ac413b849214b207ec8fb01fa29d41818a7681fb0bbc1788a7c818303042e2406980d203f2090c01b11a604c44c7411786ae138a089c46b08e2138a088c2f707a20b02087ca39072628aa052c0a505221fa2009c0130ec500560098014821b004c27841098026163a083c01311390406009870681ff004c62c40f980261b6207bc0130f1103d600983ce81e7004c44040f1802621e2077c0130e2903b6009878e81d7004c37940e980262192072c01310b1033600987008177004c35440b980261b1a057c0130fa102b600987c68157004c3b740a380261f8a04fc0130eb50276009874881331cec41f8750811f12dc41a40899682285203ec0131109018e009875480a300d400383dd00c600ec01f404d806a001c5f9805117e100ee01a800707ba018c01a800700ea324c01d821104b60a240658077046e094403e804d068501d6009820280cb0c6c5bc402180260082027c013101a0e7c42c402180421f02026c01303f500ee5cf8019806a001c1ee8063006a001c01d84bf15620a141ee804d01762b6c044801906b2326200cc013006a001c087814f02a20064032858f1401))) (q (q (ReplayFast.packedGroup 6 0xe610d81c304822c3a013c025144611b45104025933e26740de8996803f007c4d189a7037a269200fc9ef13ea04444f94017805627c40148999012a040400b80270052007c0d88a1d08ce02944fd8a29128e06dc1b380230e5a15f404185a70049007e01d8095003d005e04e8095011a0d7400b803900d9040604e80950202005c5b44101874a04044f8810d020200ec50a410d82b204045158095005a00ec6338461020204f45b48047138a05cc4fd4101805a15e2020c10d06ba04f4080401980820062030c061003105060b08018827f075400c413783a2006208dc1c1003104365f180188213074c00c4107990e0062080c15b0031038e071801881fb03f400c40c98192006207dc67300310286050801881ef055400c40f382ea0062058c0b1003103c60c0801881db04fc00c40eb893a0062070c199003103760c3801881b710dc00c40d98ce2006206acc810031033e1d08018819b0f8400c40cb96fe006205ccb97003102ce5c68018815b2e3c00c40ab96a60062052c5e10031027e5908018813b108400c40998866006204bc3d3003102561ed801881230f6400c408d87fa0062045c4250031021e1ab8018810b10fc00c407d887a006203dc43b003101e621a801880df100400c406987fe0062031c3e50031016e02d8a6b037e242202dc18503d10166242849316460832028c3df003100fe00c8357002900c608d80fa803b079c0fe4019803200743978019007e2e7c018401d80322e7c048801d019a037401f80510156016c0344051803a03340528063003201445ce855f156e09f4156828918890146018803f96320062018c01d019a037404880a500c6057c034805b0159007600c889501ee2bac00cc03f01e20144048801d0062042413782a70b3e156402c80190166018c32084fd066e307c1f180db070e0b140794059803a09bc028809102120a9c2ce8ab701290146080828d0516021460d8058803b0074028864101e1014600e80cb007d007624f803107c60944045852d0b2613cc280805100c6027c03784ab0a6617f42b38c1f01b6054c0338b89021e0b2c18c801c80df00c41f182510b2600c41f1849f04a217b403780f701660f8c24f82510bda14b464284db06b20364614407589f215aa02bc32d02910076250801c80830f6c0e8403d814e01e402b8357173e005402e8021068200f415a807a807b010403c805706ae01fc03a803c808301e402b8357173e005402e8021068201ec02085710a92026402085710a9215b42ac805d038a209426081f3184203ac0a0850510fa0b3c2a0887e80f71d5c0e2888280f3015c1ab8b9f002a0174010816b068209fc2e48b9315d601cc156807f01b602dc11b8289014e22f415a813700e227f4085824302062e34445407584fa05ac2f58adb09aa025a030c1df1765015e5cf80cd00ba0084083802f883a0d0462e402180c219c401783590042015c5ca825f00e9015e030867100420d04048805100c6055c0538aad00ad0086030867102d601e429a803f0042080a03cc67115d62fac03980cd00c604340038237014a06940674075895e0c1a030c16b00c202dc03b8199038e001a030c16b01ed013e4e28043939606344e14031807e01d4017c07700620f9c01a8063009e00bc0034031809e01dc0038061006200d4031802f814a00bc03e40318086024403b8007019a00843cc80ed09ea0efc07080310b85018601f804f00ee001c0d782d7025629d2027c077000e068403e404d940a280c0c788e4808719042c18b63011a0244028842b0542306c0598c15189201e462880d700f60354026808f007e1024084808700c1006602180910031013621583fa8033013400c889504a5006600c84071562058c44a8043009a28044f6809d0172013a026c89500a1010e0c38019912a010c109801908020132021c043012207b2021c043002907b600a81fb0087017402188e48237046c0f641fb912a005404e81fa84270d64108c14d140d083e5308901033e298a021c043008a0e245ed85e0808710945a9817d0086096c61840dd81ba018a0c5c19d032e062c4728a0b16ba280a105ca6f14f2062c53f4201950229ec0c58a7083cf079c007819d1439009601282b283fb080453a41a7893e030a0b3c1fd034e110c0b3800b0ad5082647481ab11e1081e4668191118d08164cd899f02d223020d6c207040a06b40d58912840f2a1448881bf151108164868169150d07e64f381ad13c103960728a1e83c7149411841b993a2237c0dc89d283bf2e6c29383c906ee07f20e4c9471292065445c4167888a0b1418540c183c623b2009c44b024a004c060822e822f23bc0cb88ea818303040b340c38186045c51180a31455045e0d581911439037e1f783f101bd03be50a8a13031a286a06ec0dd0149020604086d08187289c50f818d146902fe066801506ae10fc039818716321494038811709c212d459880ef01860c8427680be812f0a5c0ef827d1636025c10784ed15b607e411081c884071c0c0668bcf0029035614380d4840324240c78a6a8103020434f41ff963201c20fdc253140103de05b80f712cd07de0fb81fb072a0e644c441fb982625720fbc98b131a0e4c4b0416782ce300a061c0c301de0f7c16641f5942a285c0ca88e683db1f54595884883d724d40de891c83d306f447441e791d6) (ReplayFast.packedGroup 6 0x21c00a805d126e14ec45e4019816e005c00c806d12d1006600580e8802f002c043801500ba02dc45e4013889e014c0b8401189b2003a006c7a30eee16cc3c1400b80120034108800b1722021c502818b1411002e0068011001614b42978397003e039a005c011001a08440038035010e093c12582510026039c02a8af5072e038416b8b090002149c22784430346140c066800b11f2005c1ca805f03d5005e47c80a7030a06e2009c011001a08440038035010e07bc009801700c20b2200bc5270bea09441258001006600dc2b0812b002e006c00c8185153629344db8a5b08ba0ae45b6401991ee034445d80191249006e4dc8a4f12b22a7400cc21d0f9a020c395401782ca006a009c1ef0a2e11d40bc819305960334276812303ee053c009819f032e0f32009c14f0026248405e89568027036c0c2839511b1004601d8211010e14bc008802d176d00460068b51021d003605c809d015a00440068115012a004c00b856b05ba113c22180df0496032200bc011013a025405680fb01f1004e04a809d015a03ac07d810501f1004600680fb012a005c0f882cf010a04fc07b801109b2144c100853104150046167810e801b006404a800d02a1002e3ea828f00150036125809d01d60254056811b021205042878074801715143e987710e6207943f5400981220044004800b0a4a00340098049020d003600585250022003200dc1bb11ed004603180110406024405f80888023014400585250012004409a84e280230024005852509c601445de80010122001c57a8110801b030c004c09100a2026403c8009010e0312004c00b0a4a002400680d302410036005806300a201c412480108013002c28e8a110a461494048806300a2003400d8071036a073400380870396077403384e500120e64021400993e2002450e401b801a002c28e8a110a4a0244031800703b200fc0b7819f0265003600585250122018c028800d024201e404c8c3300c9003604886188017002c043800c8023040c0a4400d801600340488b910a32147c034801100e6018c03e83f5039e127c19c82150062028c50b400d80220034009c14d01810036008809116a2030a005c0110122018c00a800b00360034011807900262d440d6812d041223b2011c023013203cc0054023821a006c006809100c60054008805102da001c08587990366039200dc2d90015004e048800b05a62d34031801500e601440378079065a006c0098666801b02440068b91001500360058011012201440068041013201e4062400d801602445a8400b8096013403180150022008c09080ef0016019c094804e8017018c03880510292015c014800b001a011c081808101f9008e0488023000d013600880910096001c02681210047147c26c802281032dcc04d404d80c617440388003009a020458084a30351020603c80990122014406b83fa809b018c074404b80c6004402581a700e1012e008804c8027127c0d9812e8023024403180510026034c0258011010e00540e580ae802301e404c801100cb0b34164844706260af2025c0130132024403180510096024c528404b80c6004c04c80dd01a6014403280a5030604041d280730122020404f804b0006000461980b48097004c03c809100c601441668551059214a418983770b8e160c0258ac4813f05fc055809f04c2051461981390062083a06ec02d08dd020602883a503b5004e03180910026022c0408093986605ec0be829d03ad020602880dd002701440098113006600dc0524013820201441d2807300c6004c0ac85d703c6127c01881f48027045c076806300e60404028811d006600b401b81c90026024c0348203065212e42a28080823b014408941178122018c008805114a2045a004c36900110446095805d11d503d601588f081a3232c4668197118d029e46e88d7037a237a050c0a701a1016e1dc8085014200f40d2817701a2016c0034093812603d43338127026206544ec40f581260444333812911be064446c409381ea024c4dc81951375004e00a8a5f0026081206bc2c301ae14a2049c0f5012605a44da41178122045c02880631866047406ec0dd0591045e16c80c2808301040fc81bf02d2277a088c911121e0644489410d811601f2051ca1301462852083c5f909c1034e03c809916ee00dc1bc831b06260c5c1fd8447020e034c04a8364820f00dc0698ac3152903ce04880ad018902c60f7809d020e03cc00180010ad60cd422182c706e602c2080c0910201041e0b38b048203014457a82d70886050a07ac2071191036e06d8927032e24d206dc19d030a2a7a049c19f03222322044c5450ded019e033899e80db25ac0c6897080cf26640c6899680b702740468af8804704ac011404191b6235c0d588de801f016c5368a7d001e242a01cc011017500ae08b8185033e28a2013c09d011a024a00fc37f02a5005e04e809501b6007c00b8067012a0b2c16481470081007e00b801f04a2025409b852d075a043a012c96912de06f44b84023945a14c4518401f893e005e00b8095013a0114024810707e201ea00bc10100760254092806d0052005c00f89ad135626c45a081bd1365007e1c5801f1426044450c401f8112286a00bc095007601b4014802b02020e2c092801715c62d0400f8025004e00e419880230af6172c51c836701e9)) (q (ReplayFast.packedGroup 4 0x36004800301ea0016000808b015a002c0438013000a0034058811f09b60b7412b813b00e20042006c0010116021c00580ab189a2c0c604819b03ae038c1d98a9501750016000808b16fa2c345a3400380120004045808700f602341bd8005093e000a002c00116ea2c440554003801601c400e4001801200040068003000a135c02c801c800b002400740018016021c0068015002e000416480510166001c0f781a5005628e2000c00d001200dc00080050016021c08c80ba802f021c005837b0c9a2d6c02880b3007100360058071093e0024001845302ba03640438015021e00b400c82cb00d6001c02281a506ee275a001c00b010e0054001800d00b6006a006c0030016021c00a805d016e07fc45f4003802e002c043801500ba000c05b83410046180c3d1878300421eac006883f050a16f42ad801e8047008c00b80a88047021c00b800b002a02dc2a2879f0043002403b80f101fe001a00fc0c700fe032a00bc021007a07840058087002a017401740038016021c00a8003002e006e0048a08802f06940bb849501660282001c0b70016021c00a801700ba22f4058818916a201245a08003004a0cd406740198396025c0134017803601fc00c800b010e00541a0805d002e01c401682cb011e088c01e802103c222d200dc0b70016) (q (ReplayFast.packedGroup 1 0x2d440f7800e800f002c0438005000e000c004800101160034046807a801b00540d280110295001600180090002022c04380ad000a0034008c1cb021d) (ReplayFast.packedGroup 0 0x108800b010e005402e80030012035400040038012021c0018005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17101 : (runProg 6 (evenMask 217) (s17101,get4 s17101 0) p17101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h16 h24 h27 h39 h46 h62 h72 h80 h88 h91 h100 h103 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u64 := (R (R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88) u128 128)
  have good : Claims4 f s17101 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5445 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1146,Z1146⟩,(R u109 Z2359 109),Z3881⟩,⟨⟨(R u8 Z261 8),(R (R Z5675 u27 27) u91 91),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1531 93),(R (R Z7670 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2591 49),(R Z4562 u100 100)⟩,⟨⟨Z508,(R (R Z6818 u24 24) u88 88),Z508,Z508⟩,Z1837,(R u124 Z2988 124),(R (R Z4997 u27 27) u91 91)⟩,⟨⟨(R Z776 u77 77),(R (R Z7108 u24 24) u88 88),(R Z776 u77 77),(R Z776 u77 77)⟩,Z2183,Z3505,(R (R Z5223 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5521 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1335,(R (R Z7446 u16 16) u80 80),Z1335,Z1335⟩,(R u109 Z2409 109),Z4156⟩,⟨⟨(R Z299 u72 72),Z5732,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1595 93),Z7797,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2708 113),(R Z4911 u100 100)⟩,⟨⟨(R Z563 u91 91),Z6849,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1969,(R u124 Z3093 124),Z5062⟩,⟨⟨Z932,(R (R Z7199 u16 16) u80 80),Z932,Z932⟩,Z2217,Z3619,(R Z5258 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5571,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1437 u27 27) u60 60),Z7494,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,(R (R Z2487 u80 80) u128 128),Z4334⟩,⟨⟨(R u8 Z360 8),(R (R Z6749 u16 16) u80 80),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1736,(R u39 Z2807 39),Z4941⟩,⟨⟨Z595,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z595,Z595⟩,Z2030,(R Z3263 u125 125),Z5116⟩,⟨⟨Z999,(R (R Z7296 u16 16) u80 80),Z999,Z999⟩,Z2247,Z3710,Z5306⟩⟩,⟨⟨⟨Z161,Z5619,Z161,Z161⟩,⟨(R u93 Z1489 93),(R (R Z7634 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2526 49),(R (R Z4480 u27 27) u91 91)⟩,⟨⟨Z475,(R (R Z6779 u16 16) u80 80),Z475,Z475⟩,Z1820,(R (R u120 (R Z2891 u88 88) 120) u128 128),Z4970⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z7066,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u109 Z2121 109),Z3452,Z5158⟩,⟨⟨(R u93 Z1076 93),Z7356,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2281,Z3763,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5457,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2381 u126 126),(R (R Z4074 u27 27) u91 91)⟩,⟨⟨Z281,(R (R Z5693 u27 27) u91 91),Z281,Z281⟩,⟨Z1553,Z7706,Z1553,Z1553⟩,(R u113 Z2612 113),Z4600⟩,⟨⟨Z512,(R (R Z6822 u24 24) u88 88),Z512,Z512⟩,(R u109 Z1906 109),(R u124 Z3028 124),Z5011⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7138,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2188,Z3533,Z5230⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5527 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1349,(R (R Z7454 u16 16) u80 80),Z1349,Z1349⟩,(R u109 Z2421 109),Z4194⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z5773 u100 100),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,(R (R Z1653 u80 80) u88 88),(R Z2731 u125 125),Z4916⟩,⟨⟨Z568,Z6856,Z568,Z568⟩,Z1974,(R (R u124 Z3100 124) u128 128),Z5072⟩,⟨⟨Z968,(R (R Z7227 u24 24) u88 88),Z968,Z968⟩,Z2231,Z3642,Z5263⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5587 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u124 Z1454 124),(R (R Z7509 u24 24) u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u113 Z2509 113),Z4368⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z6756,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,(R Z1760 u100 100),(R u120 Z2820 120),Z4951⟩,⟨⟨Z606,(R (R Z6938 u16 16) u80 80),Z606,Z606⟩,(R u39 Z2035 39),Z3335,Z5122⟩,⟨⟨Z1017,(R (R Z7300 u16 16) u80 80),Z1017,Z1017⟩,Z2255,Z3726,Z5329⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z5653 u27 27) u91 91) u100 100),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u29 Z1501 29),(R (R Z7644 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2549 113),(R (R Z4510 u27 27) u91 91)⟩,⟨⟨Z491,(R (R Z6783 u16 16) u80 80),Z491,Z491⟩,Z1824,(R u113 Z2927 113),Z4978⟩,⟨⟨(R Z722 u77 77),(R (R Z7072 u16 16) u80 80),(R Z722 u77 77),(R Z722 u77 77)⟩,Z2156,Z3458,Z5186⟩,⟨⟨Z1091,Z7377,Z1091,Z1091⟩,(R u45 Z2303 45),Z3800,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5468 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2385 45),Z4088⟩,⟨⟨Z291,(R Z5710 u100 100),Z291,Z291⟩,⟨(R u29 Z1567 29),Z7742,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),Z4706⟩,⟨⟨Z543,Z6831,Z543,Z543⟩,(R Z1948 u46 46),(R Z3051 u91 91),Z5023⟩,⟨⟨Z894,Z7180,Z894,Z894⟩,Z2197,Z3542,Z5246⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5535,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,(R (R Z7458 u16 16) u80 80),Z1357,Z1357⟩,(R (R Z2457 u16 16) u46 46),Z4210⟩,⟨⟨(R Z347 u72 72),Z5806,(R Z347 u72 72),(R Z347 u72 72)⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u120 Z2764 120),Z4924⟩,⟨⟨Z579,Z6863,Z579,Z579⟩,(R u39 Z1984 39),(R u64 (R u62 Z3169 62) 64),Z5087⟩,⟨⟨(R Z986 u91 91),Z7241,(R Z986 u91 91),(R Z986 u91 91)⟩,Z2237,Z3675,(R Z5276 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5593 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u124 Z1459 124),Z7546,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u113 Z2513 113),Z4404⟩,⟨⟨(R u65 Z434 65),Z6761,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u39 Z1770 39),(R Z2839 u103 103),Z4955⟩,⟨⟨(R Z616 u80 80),(R (R Z6975 u24 24) u88 88),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u8 Z2043 8),Z3357,(R (R Z5129 u27 27) u91 91)⟩,⟨⟨(R Z1036 u88 88),Z7314,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z2266 u60 60),Z3737,Z5347⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z5658 u27 27) u91 91),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u29 Z1506 29),(R (R Z7649 u24 24) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2554 113),Z4520⟩,⟨⟨Z497,(R (R Z6787 u16 16) u80 80),Z497,Z497⟩,Z1828,(R Z2942 u125 125),Z4982⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7076 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z2166,Z3464,Z5207⟩,⟨⟨(R Z1118 u24 24),(R (R Z7402 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 Z2314 109),Z3861,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R (R Z7437 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2395 45),Z4136⟩,⟨⟨(R Z295 u72 72),Z5718,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1582 93),Z7776,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 (R u120 Z2659 120) 124),Z4907⟩,⟨⟨(R Z559 u91 91),Z6841,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1962,(R u124 Z3086 124),Z5046⟩,⟨⟨Z924,(R (R Z7193 u16 16) u80 80),Z924,Z924⟩,Z2209,Z3582,(R (R Z5251 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5545 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1424,(R (R Z7468 u16 16) u80 80),Z1424,Z1424⟩,(R Z2483 u80 80),(R (R Z4266 u27 27) u91 91)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z6716 u16 16) u80 80),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u113 (R u65 Z1701 65) 113),(R u120 Z2776 120),Z4931⟩,⟨⟨(R Z588 u16 16),(R (R Z6902 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u39 Z1999 39),(R (R Z3258 u125 125) u128 128),Z5101⟩,⟨⟨Z992,Z7259,Z992,Z992⟩,Z2242,Z3682,Z5293⟩⟩,⟨⟨⟨Z141,Z5603,Z141,Z141⟩,⟨(R u29 Z1473 29),(R (R Z7575 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2519 113),Z4442⟩,⟨⟨(R Z455 u77 77),Z6770,(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R Z1813 u100 100) u103 103),(R u120 Z2878 120),Z4961⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z7003,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3397,Z5142⟩,⟨⟨(R Z1040 u88 88),Z7344,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u124 Z2274 124),Z3758,(R (R Z5354 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5667 u27 27) u91 91) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7655 u24 24) u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2558 113),Z4534⟩,⟨⟨Z503,Z6799,Z503,Z503⟩,Z1833,(R u124 Z2975 124),(R (R (R Z4992 u27 27) u91 91) u100 100)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z7086,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z2177,Z3489,Z5213⟩,⟨⟨(R Z1142 u88 88),(R (R Z7412 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2322 109),Z3875,Z5437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5448 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2360 109),Z3884⟩,⟨⟨(R u8 Z262 8),(R (R Z5679 u27 27) u91 91),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1532 93),(R (R Z7671 u24 24) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2602 113),(R Z4588 u100 100)⟩,⟨⟨Z509,(R (R Z6819 u24 24) u88 88),Z509,Z509⟩,Z1838,(R Z2997 u126 126),(R (R Z5001 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7111 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2184,Z3506,Z5224⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5522 u27 27) u91 91) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1344,(R (R Z7447 u16 16) u80 80),Z1344,Z1344⟩,(R u109 Z2411 109),Z4170⟩,⟨⟨Z300,Z5737,Z300,Z300⟩,⟨(R Z1604 u91 91),Z7821,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u113 Z2713 113),Z4912⟩,⟨⟨(R Z564 u91 91),Z6850,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1971,(R u124 Z3094 124),Z5064⟩,⟨⟨Z933,Z7205,Z933,Z933⟩,Z2219,Z3620,Z5259⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1450,(R (R Z7501 u24 24) u88 88),Z1450,Z1450⟩,(R u113 Z2506 113),Z4346⟩,⟨⟨(R u8 Z366 8),Z6750,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1737,(R u120 Z2815 120),Z4945⟩,⟨⟨Z599,(R (R Z6935 u16 16) u80 80),Z599,Z599⟩,(R u39 Z2031 39),(R u64 (R u62 Z3267 62) 64),(R Z5117 u100 100)⟩,⟨⟨Z1004,(R (R Z7297 u16 16) u80 80),Z1004,Z1004⟩,Z2249,Z3715,Z5316⟩⟩,⟨⟨⟨Z165,Z5632,Z165,Z165⟩,⟨(R u93 Z1490 93),(R (R Z7637 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2529 49),(R (R Z4490 u27 27) u91 91)⟩,⟨⟨Z478,(R (R Z6780 u16 16) u80 80),Z478,Z478⟩,Z1821,(R (R u120 (R Z2892 u88 88) 120) u128 128),Z4972⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z7068 u16 16) u80 80),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u109 Z2122 109),Z3454,Z5173⟩,⟨⟨(R u93 Z1077 93),Z7362,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u124 Z2284 124),Z3764,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1196 u88 88),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2382,Z4078⟩,⟨⟨Z282,(R (R Z5697 u27 27) u91 91),Z282,Z282⟩,⟨(R u29 Z1555 29),Z7733,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113),Z4620⟩,⟨⟨Z519,(R (R Z6823 u24 24) u88 88),Z519,Z519⟩,(R Z1920 u103 103),(R u124 Z3030 124),(R Z5014 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7143,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2189,Z3536,Z5234⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5531 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,(R (R Z7455 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2424 109),Z4198⟩,⟨⟨(R u39 Z320 39),(R Z5778 u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1655 u80 80) u128 128),Z2734,Z4920⟩,⟨⟨Z569,Z6857,Z569,Z569⟩,Z1975,(R (R u124 Z3101 124) u128 128),Z5075⟩,⟨⟨Z969,Z7238,Z969,Z969⟩,Z2232,Z3649,Z5267⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5588 u27 27) u91 91) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u124 Z1455 124),Z7513,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2510 113),Z4378⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z6757,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,(R Z1761 u100 100),(R u120 Z2822 120),Z4952⟩,⟨⟨Z611,(R (R Z6939 u16 16) u80 80),Z611,Z611⟩,(R u39 (R u8 Z2037 8) 39),Z3337,Z5126⟩,⟨⟨Z1025,(R (R Z7301 u16 16) u80 80),Z1025,Z1025⟩,Z2257,Z3729,(R (R Z5340 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z5654 u27 27) u91 91),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u29 Z1502 29),(R (R Z7645 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2551 113),(R Z4514 u100 100)⟩,⟨⟨Z492,(R (R Z6784 u16 16) u80 80),Z492,Z492⟩,Z1825,(R u113 Z2933 113),(R (R Z4979 u27 27) u91 91)⟩,⟨⟨Z724,(R (R Z7073 u16 16) u80 80),Z724,Z724⟩,(R Z2159 u46 46),Z3460,(R (R Z5196 u27 27) u91 91)⟩,⟨⟨Z1095,Z7386,Z1095,Z1095⟩,(R u45 Z2306 45),Z3823,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5472 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2386 45),Z4102⟩,⟨⟨Z292,(R Z5711 u100 100),Z292,Z292⟩,⟨(R u29 Z1568 29),Z7748,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2617 113),Z4708⟩,⟨⟨Z545,Z6833,Z545,Z545⟩,Z1951,(R u124 Z3080 124),Z5028⟩,⟨⟨Z907,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z907,Z907⟩,Z2198,Z3543,(R (R Z5247 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R (R Z7459 u16 16) u80 80),Z1358,Z1358⟩,Z2466,Z4212⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5810,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u49 (R u1 Z1669 1) 49),Z2770,(R (R Z4925 u27 27) u91 91)⟩,⟨⟨Z580,Z6867,Z580,Z580⟩,(R u39 Z1987 39),(R u62 (R (R Z3183 u46 46) u61 61) 62),Z5088⟩,⟨⟨(R Z988 u91 91),Z7242,(R Z988 u91 91),(R Z988 u91 91)⟩,Z2238,Z3677,Z5279⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5597 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1460 u91 91),(R (R Z7567 u24 24) u88 88),(R Z1460 u91 91),(R Z1460 u91 91)⟩,(R u113 Z2514 113),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨(R u65 Z441 65),(R (R Z6764 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1789,(R u120 Z2867 120),Z4957⟩,⟨⟨(R Z617 u80 80),(R (R Z6977 u24 24) u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u8 Z2045 8),Z3392,(R (R Z5132 u27 27) u91 91)⟩,⟨⟨(R Z1037 u88 88),Z7326,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2269,Z3738,Z5351⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z5662 u27 27) u91 91),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7652 u24 24) u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2555 113),Z4528⟩,⟨⟨Z498,(R (R Z6790 u16 16) u80 80),Z498,Z498⟩,Z1830,Z2946,Z4986⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7077 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z2170,Z3465,Z5209⟩,⟨⟨(R Z1119 u24 24),(R (R Z7404 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2315 109),Z3866,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5502,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1321,(R (R Z7438 u16 16) u80 80),Z1321,Z1321⟩,(R u45 (R u39 Z2396 39) 45),(R (R Z4142 u27 27) u91 91)⟩,⟨⟨(R Z296 u72 72),Z5719,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1583 93),Z7779,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 (R u120 Z2665 120) 124),Z4908⟩,⟨⟨Z560,Z6842,Z560,Z560⟩,Z1963,(R u124 Z3087 124),Z5058⟩,⟨⟨Z927,(R (R Z7194 u16 16) u80 80),Z927,Z927⟩,Z2210,Z3613,(R (R Z5252 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5546 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1425,(R (R Z7476 u16 16) u80 80),Z1425,Z1425⟩,(R (R Z2484 u80 80) u128 128),(R Z4274 u100 100)⟩,⟨⟨(R Z352 u103 103),Z6722,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2785 u126 126),Z4936⟩,⟨⟨(R Z591 u16 16),(R (R Z6917 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u39 Z2000 39),(R (R Z3259 u125 125) u128 128),(R (R Z5103 u27 27) u91 91)⟩,⟨⟨Z993,Z7266,Z993,Z993⟩,Z2243,Z3684,Z5297⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5607,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1484 93),Z7598,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2521 113),Z4450⟩,⟨⟨Z459,Z6771,Z459,Z459⟩,(R (R Z1814 u100 100) u103 103),(R (R u120 (R Z2888 u88 88) 120) u128 128),Z4965⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z7053 u16 16) u80 80),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,(R u45 Z2084 45),Z3399,Z5143⟩,⟨⟨(R Z1041 u88 88),Z7345,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2275,Z3759,(R (R Z5357 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5671 u27 27) u91 91) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1527 93),(R (R Z7657 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2574,Z4550⟩,⟨⟨Z504,(R (R Z6806 u24 24) u88 88),Z504,Z504⟩,Z1834,(R u124 Z2976 124),(R (R Z4993 u27 27) u91 91)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7095 u24 24) u88 88),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2179,Z3493,Z5216⟩,⟨⟨(R Z1143 u88 88),(R (R Z7414 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3877,Z5442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5449 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1148,Z1148⟩,(R u109 Z2362 109),Z3885⟩,⟨⟨(R u8 Z263 8),(R (R Z5688 u27 27) u91 91),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1534 93),Z7689,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2604 113),Z4596⟩,⟨⟨Z510,(R (R Z6820 u24 24) u88 88),Z510,Z510⟩,(R u45 (R u39 Z1873 39) 45),Z2999,Z5003⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7120,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2185,Z3528,Z5228⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5523 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,(R (R Z7450 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2412 109),Z4172⟩,⟨⟨(R u8 Z308 8),Z5742,(R u8 Z308 8),(R u8 Z308 8)⟩,Z1606,(R u113 Z2719 113),Z4914⟩,⟨⟨Z565,Z6853,Z565,Z565⟩,Z1972,(R u124 Z3098 124),Z5067⟩,⟨⟨Z934,Z7208,Z934,Z934⟩,Z2220,Z3633,Z5261⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5576,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1451,(R (R Z7505 u24 24) u88 88),Z1451,Z1451⟩,(R u113 Z2507 113),Z4350⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z6752 u24 24) u88 88),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,Z1755,(R u120 Z2817 120),Z4946⟩,⟨⟨Z600,(R (R Z6936 u16 16) u80 80),Z600,Z600⟩,(R u39 Z2032 39),(R u64 (R u62 Z3268 62) 64),Z5118⟩,⟨⟨Z1005,(R (R Z7298 u16 16) u80 80),Z1005,Z1005⟩,Z2251,Z3716,Z5320⟩⟩,⟨⟨⟨Z175,Z5633,Z175,Z175⟩,⟨(R u93 Z1493 93),(R (R Z7640 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2531 49),(R (R Z4494 u27 27) u91 91)⟩,⟨⟨Z486,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z486,Z486⟩,Z1822,(R u49 Z2895 49),Z4973⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z7069 u16 16) u80 80),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z2133,Z3455,Z5177⟩,⟨⟨(R u93 Z1082 93),Z7364,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u124 Z2287 124),Z3794,(R Z5377 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5459,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2383 45),Z4080⟩,⟨⟨Z283,(R (R Z5701 u27 27) u91 91),Z283,Z283⟩,⟨(R u29 Z1556 29),Z7734,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113),Z4672⟩,⟨⟨Z539,Z6829,Z539,Z539⟩,Z1930,(R u124 Z3031 124),(R Z5020 u100 100)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7156,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2191,Z3538,(R (R Z5235 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5532 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,(R (R Z7456 u16 16) u80 80),Z1355,Z1355⟩,Z2435,(R (R Z4206 u27 27) u91 91)⟩,⟨⟨Z340,(R Z5782 u100 100),Z340,Z340⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u62 Z2754 62),Z4922⟩,⟨⟨Z573,Z6858,Z573,Z573⟩,Z1976,(R (R u124 Z3103 124) u128 128),Z5081⟩,⟨⟨(R Z983 u91 91),Z7239,(R Z983 u91 91),(R Z983 u91 91)⟩,Z2235,Z3671,(R Z5271 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5589 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 Z1457 124),Z7532,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2511 113),Z4398⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z6758,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,(R Z1762 u100 100),Z2828,Z4953⟩,⟨⟨(R Z613 u80 80),(R (R Z6940 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u39 (R u8 Z2039 8) 39),Z3339,(R (R Z5127 u27 27) u91 91)⟩,⟨⟨Z1029,(R (R Z7305 u16 16) u80 80),Z1029,Z1029⟩,Z2260,Z3733,Z5343⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5656 u27 27) u91 91),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u29 Z1503 29),(R (R Z7646 u24 24) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2552 113),(R Z4516 u100 100)⟩,⟨⟨Z495,(R (R Z6785 u16 16) u80 80),Z495,Z495⟩,Z1826,(R u113 Z2934 113),Z4980⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z7074 u16 16) u80 80),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R Z2161 u46 46),Z3462,Z5197⟩,⟨⟨Z1114,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1114,Z1114⟩,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3830,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5475,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 (R u39 Z2393 39) 45),Z4120⟩,⟨⟨Z293,(R Z5712 u100 100),Z293,Z293⟩,⟨(R u29 Z1569 29),Z7769,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2650 u56 56) u60 60),Z4904⟩,⟨⟨Z547,Z6839,Z547,Z547⟩,Z1954,(R u124 Z3081 124),Z5037⟩,⟨⟨Z920,(R (R Z7191 u16 16) u80 80),Z920,Z920⟩,Z2199,Z3566,(R (R (R Z5248 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5537,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,(R (R Z7462 u16 16) u80 80),Z1359,Z1359⟩,Z2472,Z4234⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5846,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u49 (R u1 Z1675 1) 49),(R u120 Z2772 120),Z4926⟩,⟨⟨Z581,Z6872,Z581,Z581⟩,(R u39 Z1996 39),Z3211,(R (R Z5090 u27 27) u91 91)⟩,⟨⟨Z989,Z7257,Z989,Z989⟩,Z2239,Z3679,Z5280⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5599,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1468 29),(R (R Z7571 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2516 113),Z4426⟩,⟨⟨(R u65 Z446 65),(R (R Z6767 u24 24) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1811,(R u120 Z2869 120),Z4959⟩,⟨⟨Z671,Z6984,Z671,Z671⟩,(R u8 Z2048 8),Z3393,(R (R Z5133 u27 27) u91 91)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7332 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u124 Z2271 124),Z3741,(R (R Z5352 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5663 u27 27) u91 91) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1508 29),(R (R Z7653 u24 24) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2556 113),Z4530⟩,⟨⟨Z501,(R (R Z6794 u24 24) u88 88),Z501,Z501⟩,Z1831,(R u62 Z2965 62),Z4990⟩,⟨⟨(R Z750 u13 13),(R (R Z7078 u16 16) u80 80),(R Z750 u13 13),(R Z750 u13 13)⟩,Z2171,Z3467,(R (R Z5210 u27 27) u91 91)⟩,⟨⟨Z1120,(R (R Z7405 u16 16) u80 80),Z1120,Z1120⟩,(R u109 Z2318 109),Z3868,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5509 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1327,(R (R Z7444 u16 16) u80 80),Z1327,Z1327⟩,(R u45 (R u39 Z2397 39) 45),Z4146⟩,⟨⟨(R Z297 u72 72),Z5720,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1593 93),Z7784,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 Z2667 120),(R (R Z4909 u27 27) u91 91)⟩,⟨⟨(R Z561 u91 91),Z6846,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1965,(R u124 Z3088 124),Z5060⟩,⟨⟨Z930,(R (R Z7195 u16 16) u80 80),Z930,Z930⟩,Z2211,Z3614,(R (R Z5253 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5550 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1427,(R (R Z7489 u24 24) u88 88),Z1427,Z1427⟩,(R (R Z2485 u80 80) u128 128),Z4312⟩,⟨⟨(R u8 Z354 8),(R (R Z6733 u16 16) u80 80),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u113 (R u65 Z1705 65) 113),Z2787,Z4939⟩,⟨⟨Z593,(R (R Z6932 u16 16) u80 80),Z593,Z593⟩,(R u39 Z2001 39),(R (R Z3260 u125 125) u128 128),Z5109⟩,⟨⟨Z997,(R (R Z7293 u16 16) u80 80),Z997,Z997⟩,Z2244,Z3688,Z5298⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5610 u100 100),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1485 93),Z7599,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2524 49),(R (R Z4470 u27 27) u91 91)⟩,⟨⟨Z471,Z6772,Z471,Z471⟩,(R Z1817 u103 103),(R u120 (R Z2889 u88 88) 120),(R (R Z4967 u27 27) u91 91)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z7059,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,(R u109 Z2110 109),Z3434,Z5147⟩,⟨⟨(R u29 Z1044 29),Z7353,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u124 Z2278 124),Z3760,(R (R Z5358 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z5673 u27 27) u91 91),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1528 93),(R (R Z7667 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2578 49),Z4552⟩,⟨⟨Z506,Z6809,Z506,Z506⟩,Z1835,(R u124 Z2986 124),(R (R Z4995 u27 27) u91 91)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z7099,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2180,Z3495,Z5217⟩,⟨⟨(R Z1144 u88 88),(R (R Z7417 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2356 109),Z3878,(R (R Z5443 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5453 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1169 u24 24),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2364 109),Z4070⟩,⟨⟨Z267,(R (R Z5692 u27 27) u91 91),Z267,Z267⟩,⟨(R Z1552 u126 126),Z7691,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2605 113),Z4598⟩,⟨⟨Z511,(R (R Z6821 u24 24) u88 88),Z511,Z511⟩,(R u109 Z1905 109),(R u124 Z3026 124),Z5007⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7130,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2186,Z3531,Z5229⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5526 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1348,(R (R Z7453 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2420 109),Z4188⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z5755 u100 100),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2720 113),Z4915⟩,⟨⟨Z567,Z6854,Z567,Z567⟩,Z1973,(R (R u124 Z3099 124) u128 128),Z5068⟩,⟨⟨(R Z960 u27 27),Z7209,(R Z960 u27 27),(R Z960 u27 27)⟩,Z2224,Z3639,Z5262⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5580,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u124 Z1452 124),(R (R Z7506 u24 24) u88 88),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2508 113),Z4352⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z6755,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,(R Z1759 u100 100),(R u120 Z2818 120),Z4947⟩,⟨⟨Z605,(R (R Z6937 u16 16) u80 80),Z605,Z605⟩,(R u39 (R u8 Z2034 8) 39),(R u64 (R u62 Z3280 62) 64),Z5121⟩,⟨⟨Z1009,(R (R Z7299 u16 16) u80 80),Z1009,Z1009⟩,Z2253,Z3721,Z5322⟩⟩,⟨⟨⟨Z181,Z5642,Z181,Z181⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7643 u24 24) u88 88),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2532 49),(R (R Z4496 u27 27) u91 91)⟩,⟨⟨Z489,(R (R Z6782 u16 16) u80 80),Z489,Z489⟩,Z1823,(R u113 Z2921 113),Z4974⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z2151,Z3456,Z5182⟩,⟨⟨(R u93 Z1083 93),Z7371,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2290 u100 100),Z3799,(R Z5381 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1198 u88 88),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 (R u39 Z2384 39) 45),(R Z4082 u100 100)⟩,⟨⟨Z290,(R Z5708 u100 100),Z290,Z290⟩,⟨(R u29 Z1557 29),Z7735,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2615 113),Z4692⟩,⟨⟨Z542,Z6830,Z542,Z542⟩,(R Z1946 u46 46),(R u124 Z3033 124),Z5022⟩,⟨⟨Z883,(R (R Z7173 u16 16) u80 80),Z883,Z883⟩,Z2193,Z3540,Z5242⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5533,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,(R (R Z7457 u16 16) u80 80),Z1356,Z1356⟩,(R u64 Z2452 64),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨Z343,Z5797,Z343,Z343⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u120 Z2763 120),Z4923⟩,⟨⟨Z574,Z6860,Z574,Z574⟩,(R u39 Z1983 39),(R (R u124 Z3104 124) u128 128),Z5083⟩,⟨⟨(R Z984 u91 91),Z7240,(R Z984 u91 91),(R Z984 u91 91)⟩,Z2236,Z3672,(R Z5272 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5592 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u124 Z1458 124),Z7533,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2512 113),Z4402⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z6759,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,Z1765,Z2831,(R (R Z4954 u27 27) u91 91)⟩,⟨⟨(R Z614 u80 80),(R (R Z6941 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z2041,Z3351,(R (R (R Z5128 u27 27) u91 91) u100 100)⟩,⟨⟨Z1030,(R (R Z7308 u24 24) u88 88),Z1030,Z1030⟩,(R Z2265 u60 60),Z3735,Z5345⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5657 u27 27) u91 91),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7647 u24 24) u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2553 113),Z4518⟩,⟨⟨Z496,(R (R Z6786 u16 16) u80 80),Z496,Z496⟩,Z1827,(R u113 Z2939 113),(R Z4981 u100 100)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z7075 u16 16) u80 80),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z2164,Z3463,Z5203⟩,⟨⟨(R Z1116 u24 24),(R (R Z7401 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u109 Z2313 109),Z3847,(R (R Z5419 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1304 u91 91),(R (R Z7436 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 Z2394 45),Z4124⟩,⟨⟨(R Z294 u72 72),(R Z5716 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1581 93),Z7770,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2652 u60 60),Z4906⟩,⟨⟨Z551,Z6840,Z551,Z551⟩,Z1961,(R u124 Z3082 124),Z5041⟩,⟨⟨Z922,(R (R Z7192 u16 16) u80 80),Z922,Z922⟩,Z2205,Z3570,(R (R Z5249 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5541,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1413,(R (R Z7464 u16 16) u80 80),Z1413,Z1413⟩,(R Z2482 u128 128),Z4252⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5856,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u113 (R u65 Z1695 65) 113),(R u120 Z2773 120),Z4928⟩,⟨⟨(R Z586 u16 16),(R (R Z6886 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u39 Z1998 39),(R Z3237 u61 61),Z5097⟩,⟨⟨Z991,Z7258,Z991,Z991⟩,Z2240,Z3680,Z5284⟩⟩,⟨⟨⟨Z139,Z5602,Z139,Z139⟩,⟨(R u29 Z1470 29),(R (R Z7572 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2517 113),(R Z4430 u100 100)⟩,⟨⟨(R u65 Z447 65),Z6769,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1812 u100 100) u103 103),(R u120 Z2872 120),Z4960⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z7002,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u120 Z2070 120),Z3395,(R (R Z5137 u27 27) u91 91)⟩,⟨⟨Z1039,(R (R Z7336 u24 24) u88 88),Z1039,Z1039⟩,Z2272,Z3756,(R (R (R Z5353 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5666 u27 27) u91 91) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7654 u24 24) u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2557 113),Z4532⟩,⟨⟨Z502,Z6797,Z502,Z502⟩,Z1832,(R Z2970 u60 60),(R (R Z4991 u27 27) u91 91)⟩,⟨⟨Z767,(R (R Z7083 u24 24) u88 88),Z767,Z767⟩,Z2175,Z3488,Z5211⟩,⟨⟨(R Z1121 u24 24),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u109 Z2319 109),Z3874,(R Z5433 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5515,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1330,(R (R Z7445 u16 16) u80 80),Z1330,Z1330⟩,(R u45 Z2398 45),Z4148⟩,⟨⟨Z298,Z5724,Z298,Z298⟩,⟨(R u93 Z1594 93),Z7785,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 (R u120 Z2672 120) 124),Z4910⟩,⟨⟨(R Z562 u91 91),Z6848,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1966,(R u124 Z3092 124),(R (R Z5061 u27 27) u91 91)⟩,⟨⟨Z931,(R (R Z7196 u16 16) u80 80),Z931,Z931⟩,Z2215,Z3615,(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5554,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1430,Z7492,Z1430,Z1430⟩,(R (R Z2486 u80 80) u128 128),Z4326⟩,⟨⟨(R u8 Z357 8),(R (R Z6736 u24 24) u88 88),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1723,Z2805,(R (R Z4940 u27 27) u91 91)⟩,⟨⟨Z594,(R (R Z6933 u16 16) u80 80),Z594,Z594⟩,(R u39 Z2002 39),(R (R Z3261 u125 125) u128 128),Z5110⟩,⟨⟨Z998,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z998,Z998⟩,Z2246,Z3708,Z5302⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5618,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1486 93),Z7612,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2525 49),(R (R (R Z4476 u27 27) u91 91) u100 100)⟩,⟨⟨Z472,Z6773,Z472,Z472⟩,Z1819,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z4969 u100 100)⟩,⟨⟨Z716,Z7061,Z716,Z716⟩,(R u109 Z2116 109),Z3451,(R Z5150 u100 100)⟩,⟨⟨(R u93 Z1070 93),Z7354,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u124 Z2280 124),Z3761,(R Z5363 u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5674 u27 27) u91 91),Z247,Z247⟩,⟨(R u93 Z1529 93),(R (R Z7668 u24 24) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2579 49),(R Z4556 u100 100)⟩,⟨⟨Z507,Z6811,Z507,Z507⟩,Z1836,(R u124 Z2987 124),(R (R Z4996 u27 27) u91 91)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7107 u24 24) u88 88),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2182,Z3498,Z5221⟩,⟨⟨(R Z1145 u88 88),(R (R Z7420 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2357 109),Z3879,(R (R (R Z5444 u27 27) u91 91) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17101 ok17101)
