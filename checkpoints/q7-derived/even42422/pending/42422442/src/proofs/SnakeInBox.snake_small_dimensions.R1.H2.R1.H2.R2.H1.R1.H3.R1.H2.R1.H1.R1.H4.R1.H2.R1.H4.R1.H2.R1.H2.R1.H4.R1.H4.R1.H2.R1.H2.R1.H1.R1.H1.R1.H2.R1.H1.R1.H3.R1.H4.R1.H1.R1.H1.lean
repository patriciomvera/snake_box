import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s30522 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 105564055650368) (lf 548869) (lf 548869)) (node (lf 11611234443) (lf 95662746484776) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473472877428808) (lf 9372081006510169096264) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 7584194665) (lf 6789068428839538032652) (lf 7584194665) (lf 7584194665))) (node (node (lf 112711552835723) (lf 7527082309176361648144) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 7822284272944942678060) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374647496) (lf 1269883) (lf 119311374647496) (lf 119311374647496)) (node (lf 141304224653533) (lf 118757188632596) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 98966516703378) (lf 1008892084880736284) (lf 98966516703378) (lf 98966516703378)) (node (lf 1466523) (lf 9298077843139431333934) (lf 1466523) (lf 1466523)) (node (lf 140752589668568) (lf 891803996086911014) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473693) (lf 9445705825730765193238) (lf 3473693) (lf 3473693))) (node (node (lf 122056462254230) (lf 918821190502776862) (lf 122056462254230) (lf 122056462254230)) (node (lf 126458200129735) (lf 963870381587415094) (lf 126458200129735) (lf 126458200129735)) (node (lf 1080992019110461640) (lf 9076464691784659927048) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309929) (lf 134153707094086) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617319431) (lf 1135039058432458864) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 1008916274136809512) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544200349672429731860) (lf 9298167931624653324364) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577880275) (lf 9076473702282449567758) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370723245044590043142) (lf 7822284257551779889168) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 65424633159703) (lf 9371864818334892130348) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 747682759690207244) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 8560262109091584475156) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145159) (lf 7379508363183486566428) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 1089999768121016482) (lf 16846258284) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3359023) (lf 118758262374436) (lf 3359023) (lf 3359023))) (node (node (lf 4362313745) (lf 95668115193886) (lf 4362313745) (lf 4362313745)) (node (lf 14564270279) (lf 8855355995265201438784) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930637) (lf 6789140484234552836104) (lf 68727060930637) (lf 68727060930637)) (node (lf 3416479) (lf 134156391448686) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 7526983229984559317008) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 1008922871206674472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 1144031961552699470) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041811574325428) (lf 130851414065166) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1140973581) (lf 9664315408) (lf 1140973581) (lf 1140973581)) (node (lf 1107986675685277862) (lf 139649520484396) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832804045) (lf 1071941932995690510) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002353) (lf 8707601875600417259542) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 172041) (lf 900805692616146972) (lf 172041) (lf 172041)) (node (lf 8523341879) (lf 1008905279020580916) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 1044943975603830854) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 7896071241543333707806) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315496973) (lf 8855401031261475225664) (lf 7315496973) (lf 7315496973)) (node (lf 132507057627309) (lf 127552476479496) (lf 132507057627309) (lf 132507057627309)) (node (lf 10939924496) (lf 8707908139066776682552) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 13624254603) (lf 9664004112) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 6715398563727063498796) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 8855446079352376918102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 7969669061156398088212) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12013707411) (lf 7084261378811794538524) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 864786791201767470) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 1130522263792844822) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 8560117995003019984918) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 116558702215196) (lf 1269907) (lf 1269907)) (node (lf 15369674953) (lf 9372080995515052818484) (lf 15369674953) (lf 15369674953)) (node (lf 16040911047) (lf 9445363544462503018504) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 9445705834526858215462) (lf 3375445) (lf 3375445))) (node (node (lf 1035923583015338118) (lf 8855401012569777553438) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510207053) (lf 9371864833728054919240) (lf 6510207053) (lf 6510207053)) (node (lf 132507192090799) (lf 8707754990291166740488) (lf 132507192090799) (lf 132507192090799)) (node (lf 94568939094056) (lf 8781695132953935151192) (lf 94568939094056) (lf 94568939094056))))) (node (node (node (node (lf 1335431) (lf 1144019869408149568) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 12080021544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473472743178256) (lf 13690847308) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507192107241) (lf 108861046964236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552966797) (lf 8855247882485865283600) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 7527172396562072010796) (lf 134702591025317) (lf 134702591025317)) (node (lf 679963) (lf 738675560167014408) (lf 679963) (lf 679963)) (node (lf 9445872513900345000124) (lf 134150351650836) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 7527046286976412385308) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 11677581358) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 1044926383417786406) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 9003074039953478221846) (lf 3408159) (lf 3408159))) (node (node (lf 2080612369) (lf 1080950779504033822) (lf 2080612369) (lf 2080612369)) (node (lf 126458200121478) (lf 8855401025763917086774) (lf 126458200121478) (lf 126458200121478)) (node (lf 131957033582792) (lf 82472499068936) (lf 131957033582792) (lf 131957033582792)) (node (lf 3457393) (lf 130856380121176) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617434119) (lf 702640709391581200) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884109) (lf 954875276826345512) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510599237781) (lf 9372026965513663807564) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007157) (lf 7305649321597894688782) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 9371810759746200797200) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104703966975552176150) (lf 11543363628) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 1130504670935449612) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 9445705824631253565460) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 963870385950048390) (lf 8264961085922410414108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 100067638165556) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 16846323828) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 134151425392676) (lf 3506479) (lf 3506479))) (node (node (lf 794641) (lf 8264952079822667284510) (lf 794641) (lf 794641)) (node (lf 119310502125705) (lf 954868679756595264) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 8707601867903835865096) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539325) (lf 7969885253729721565240) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4899086345) (lf 86871082516496) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971407) (lf 14362001448) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 1144037459110920270) (lf 119311441748119) (lf 119311441748119)) (node (lf 13798732086116386258998) (lf 7969885230639977381902) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1140957193) (lf 117657408552976) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 7896017207143898185774) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 10403086356) (lf 14832738461) (lf 14832738461)) (node (lf 141304358904001) (lf 7969741119849947774998) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 5972860937) (lf 918820091125661724) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 1144013269854961716) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1044953871208480856) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 118758396592166) (lf 3522881) (lf 3522881))) (node (node (lf 125356406513826) (lf 109961766567966) (lf 125356406513826) (lf 125356406513826)) (node (lf 130305886871693) (lf 8855446067257749012544) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 135249057988616) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 864780749122306076) (lf 9003083065844430651448) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 7453250302387237781643) (lf 7527046280379342618640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 7379508371979579588652) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 138552827412566) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 9076473705580984451092) (lf 2072827) (lf 2072827))) (node (node (lf 14161436819) (lf 7895918118056491204636) (lf 14161436819) (lf 14161436819)) (node (lf 12886417588) (lf 8855301942174068244526) (lf 12886417588) (lf 12886417588)) (node (lf 14967038111) (lf 1130538756467507222) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 9076626829067826954262) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663780156267462668) (lf 123155772080156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15302492360) (lf 105565330604086) (lf 15302492360) (lf 15302492360)) (node (lf 15503777959) (lf 8559928836122088685576) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 108863999754296) (lf 3424599) (lf 3424599))) (node (node (lf 22542605918217) (lf 9298167906335885885470) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583948873) (lf 13422411848) (lf 7583948873) (lf 7583948873)) (node (lf 140203773485231) (lf 8781623031379431981064) (lf 140203773485231) (lf 140203773485231)) (node (lf 138549404860456) (lf 9445840970003470270552) (lf 138549404860456) (lf 138549404860456))))) (node (node (node (node (lf 89070240874630) (lf 123156241842254) (lf 89070240874630) (lf 89070240874630)) (node (lf 59926403915789) (lf 12214255656) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 8855392030659290234956) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731837160) (lf 134149814779916) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828892453707914) (lf 819734302253563920) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759972) (lf 109962706092076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 16845438984) (lf 2056413) (lf 2056413)) (node (lf 70927023792239) (lf 8560117993903508357140) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 5838921751) (lf 94568469331996) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 8855401021365870575662) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 16845832248) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 532511) (lf 7527046288075924013086) (lf 532511) (lf 532511)) (node (lf 4899528713) (lf 9371954895824997842998) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 8559964864919107715080) (lf 16040960235) (lf 16040960235)) (node (lf 3252619) (lf 130857453863016) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 702640711941718032) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 1135019264605519912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443416725) (lf 1008922871206674510) (lf 16443416725) (lf 16443416725)) (node (lf 134706483601589) (lf 9002749776382260445198) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6420178585566483398790) (lf 7822338300747308433424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669491) (lf 117659287601196) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 1130531059214909452) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841345) (lf 9445795896623801139220) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 3825393685) (lf 7527136358968959959068) (lf 3825393685) (lf 3825393685)) (node (lf 16980091053) (lf 900818886755680308) (lf 16980091053) (lf 16980091053)) (node (lf 1908965) (lf 17181925504) (lf 1908965) (lf 1908965)) (node (lf 3359031) (lf 8560118002699601379364) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 819741998834958366) (lf 1351843) (lf 1351843)) (node (lf 15638012041) (lf 12885540928) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639757) (lf 6789149491433807593480) (lf 139104127639757) (lf 139104127639757)) (node (lf 3441023) (lf 9002902921859335503928) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9664798854) (lf 864770297587630096) (lf 9664798854) (lf 9664798854)) (node (lf 130853629149326) (lf 1144037459110920232) (lf 130853629149326) (lf 130853629149326)) (node (lf 119311441649815) (lf 17046683726) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421687) (lf 8781623034677966864398) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 79724190736521) (lf 131951059927056) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 7084369475098456277038) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338127) (lf 1130533258775068692) (lf 6510338127) (lf 6510338127)) (node (lf 141304224555201) (lf 118757322850326) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 729145) (lf 9298077833243826683932) (lf 729145) (lf 729145)) (node (lf 12953551032) (lf 117659824472116) (lf 12953551032) (lf 12953551032)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663)) (node (lf 3227975) (lf 134151559610406) (lf 3227975) (lf 3227975))) (node (node (lf 88859811084653856798556166) (lf 112160789856286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 131954281152576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 8560117987306438590472) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 10940022812) (lf 8707836089169320017990) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 42333143965709) (lf 9297933711458680799248) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864341) (lf 8264952087519248678956) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 9372026976508780085344) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 8560027921910960783380) (lf 2072701) (lf 2072701))) (node (node (lf 3557007381) (lf 9297870667660967264284) (lf 3557007381) (lf 3557007381)) (node (lf 516139) (lf 8855337970971087274030) (lf 516139) (lf 516139)) (node (lf 794713) (lf 16845668388) (lf 794713) (lf 794713)) (node (lf 3211529) (lf 8707754997987748134934) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873428) (lf 9372026939125384740892) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 47834058006599) (lf 109963377180726) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 81372987424776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391835) (lf 130854232637496) (lf 3391835) (lf 3391835))) (node (node (lf 57727112241161) (lf 138549069316126) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583948817) (lf 117661166649416) (lf 7583948817) (lf 7583948817)) (node (lf 1144046262788374702) (lf 8707908112678497615880) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 11544059948) (lf 9445804952201567518828) (lf 11544059948) (lf 11544059948))))) (node (node (node (node (lf 2483134469) (lf 14362632278) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 1135012667535654952) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309182611) (lf 117661435084876) (lf 16309182611) (lf 16309182611)) (node (lf 140753663525096) (lf 6051207674188580175886) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 43432789811215) (lf 9371765723749927010320) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424645268) (lf 7896125292435443646508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 9445561709443177447444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118209782145171) (lf 8855220867485170778140) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 123156980039726) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 16846094424) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 8707610890496253411364) (lf 3309863) (lf 3309863))) (node (node (lf 6510092319) (lf 9297933719155262193694) (lf 6510092319) (lf 6510092319)) (node (lf 7047159881) (lf 8265042170506912530496) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 9076473698983914684424) (lf 16040943787) (lf 16040943787)) (node (lf 3187075) (lf 130857722298476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 639016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106488855) (lf 1008923970718318670) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 101164599672846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 783713206245908614) (lf 9298077826646756917264) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 100617327796375) (lf 9371954890327439704108) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 10403037198) (lf 15101305045) (lf 15101305045)) (node (lf 70926889525345) (lf 90170020102166) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 729111) (lf 8855301932278463594524) (lf 729111) (lf 729111)) (node (lf 4362592303) (lf 8855355988668131672116) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 1130534360702631992) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 9002983975657512042532) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 7379562407478526738462) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 8855392024062220468288) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 9445480638052814864392) (lf 132507057823949) (lf 132507057823949)) (node (lf 109962102112323) (lf 8707836081472738623544) (lf 109962102112323) (lf 109962102112323)))) (node (node (node (lf 13422952585) (lf 954842291477217296) (lf 13422952585) (lf 13422952585)) (node (lf 3691421747) (lf 16912449576) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 9371954912317672259668) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 8781695092272004923406) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9731948684) (lf 711654505716105244) (lf 9731948684) (lf 9731948684)) (node (lf 4362543157) (lf 8855256906177794457646) (lf 4362543157) (lf 4362543157)) (node (lf 6376054815) (lf 16845553686) (lf 6376054815) (lf 6376054815)) (node (lf 1157564759124213952) (lf 134150485868566) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 237595) (lf 10469621788) (lf 237595) (lf 237595)) (node (lf 17181450424) (lf 131953475846196) (lf 17181450424) (lf 17181450424)) (node (lf 16577798375) (lf 76974940848136) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 8560118003799113007142) (lf 3457357) (lf 3457357))) (node (node (lf 127005875364007) (lf 10603839518) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731087) (lf 139650862661696) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574767) (lf 9076626821371245559816) (lf 69826572574767) (lf 69826572574767)) (node (lf 900809546275553310) (lf 8781695123058330501190) (lf 900809546275553310) (lf 900809546275553310)))) (node (node (node (lf 95117487743115) (lf 8855220860888101011472) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593222676) (lf 9371756731943835041836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441764553) (lf 138554572243056) (lf 119311441764553) (lf 119311441764553)) (node (lf 114852675792889672658288700) (lf 6789149498030877360148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339626131) (lf 918820090991149084) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 7822338317239982850094) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 1130534359360454692) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244303) (lf 8707836062781040951318) (lf 3244303) (lf 3244303))) (node (node (lf 2080563215) (lf 783713199668396062) (lf 2080563215) (lf 2080563215)) (node (lf 127008023060679) (lf 7896125297933001785398) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960348811304) (lf 8559955857719852957704) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195235) (lf 118760544075846) (lf 3195235) (lf 3195235))) (node (node (lf 57728185999369) (lf 1080958476085461032) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510190609) (lf 131954818023496) (lf 6510190609) (lf 6510190609)) (node (lf 62129856946281) (lf 8781713103371979554824) (lf 62129856946281) (lf 62129856946281)) (lf 1080962877555081268))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008911880586788928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1008901980485435432) (lf 15772000427) (lf 15772000427)) (node (lf 12396644405983100600336) (lf 963882476215320652) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 8657969261) (lf 90169349013516) (lf 8657969261) (lf 8657969261))) (node (node (lf 95118293082253) (lf 810727102998806544) (lf 95118293082253) (lf 95118293082253)) (node (lf 103916265447573) (lf 8265006130714777223212) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866687688) (lf 698139315229851656) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304224653501) (lf 127553281785876) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 116558702747794) (lf 1080949679992406044) (lf 116558702747794) (lf 116558702747794)) (node (lf 2056371) (lf 963865983540903982) (lf 2056371) (lf 2056371)) (node (lf 140752589652184) (lf 1130512369261789222) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490077) (lf 8707908120375079010326) (lf 3490077) (lf 3490077))) (node (node (lf 122056462254222) (lf 86866653413406) (lf 122056462254222) (lf 122056462254222)) (node (lf 117661167575174) (lf 1008906378532208694) (lf 117661167575174) (lf 117661167575174)) (node (lf 131957033582820) (lf 9445399573259522048008) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342697) (lf 135253218738246) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 1080973869248479272) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 9371954907919625748556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365067) (lf 8265006115321614434320) (lf 87420906365067) (lf 87420906365067)) (node (lf 93694038668630720082395158) (lf 963864884029276204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395)) (node (lf 1153061709118619886) (lf 8707836061681529323540) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 819742003734659206) (lf 7527082315773431414812) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 139649654702126) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 15973179502) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 127554355527716) (lf 3408175) (lf 3408175))) (node (node (lf 6509797393) (lf 9371729702649489375262) (lf 6509797393) (lf 6509797393)) (node (lf 15638012103) (lf 112163071557696) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 7305649318299359805448) (lf 68727060930605) (lf 68727060930605)) (node (lf 3441021) (lf 135255903092846) (lf 3441021) (lf 3441021)))) (node (node (node (lf 7305658333200028598407) (lf 711647911196475408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943849737030778894) (lf 1080980466318344232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215151126) (lf 1080987063388209230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 7305739393590442262542) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 1143993478645661712) (lf 1140973581) (lf 1140973581)) (node (lf 1107986675685277846) (lf 9372080991117006307372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353237) (lf 1130534357884059662) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002337) (lf 8781388851895389683734) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 466965) (lf 8265042150715703230492) (lf 466965) (lf 466965)) (node (lf 4228243487) (lf 1080962874132250676) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 1071965573368102982) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 9076870031144286797860) (lf 3375425) (lf 3375425))) (node (node (lf 98967590576290) (lf 8855301933377975222302) (lf 98967590576290) (lf 98967590576290)) (node (lf 12249124504285601153036) (lf 117660629778496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590605) (lf 129751499767816) (lf 139104127590605) (lf 139104127590605)) (node (lf 89620666974236) (lf 8781695115361749106744) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 11476787339) (lf 1134986279256391696) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 7895990184446622285868) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 123159664394326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372058511608756486326) (lf 8707538824106122330132) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161191059) (lf 7379409283991684235292) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 7822284274044454305838) (lf 105565532897460) (lf 105565532897460)) (node (lf 17114603743) (lf 1044920335768289302) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 8707691947592964833302) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 8265105201110486532124) (lf 1269899) (lf 1269899)) (node (lf 15369674957) (lf 864791189248278582) (lf 15369674957) (lf 15369674957)) (node (lf 16040911015) (lf 6051171642093026263048) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 8707908129171172032550) (lf 3424597) (lf 3424597))) (node (node (lf 1035927981061849222) (lf 117658348077086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583948877) (lf 963880277192065096) (lf 7583948877) (lf 7583948877)) (node (lf 140203907735783) (lf 9002902895471056437256) (lf 140203907735783) (lf 140203907735783)) (node (lf 123156241842216) (lf 9076843038133824847960) (lf 123156241842216) (lf 123156241842216))))) (node (node (node (node (lf 1204363) (lf 1080976071694614604) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 864791188308672552) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1135019264605536332) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 118756651761676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 774704907479523466) (lf 98965710602256) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702591025301) (lf 900814488709169196) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 747682759421771784) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513899808129212) (lf 135249863294996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080563219) (lf 7895981168451274506268) (lf 2080563219) (lf 2080563219)) (node (lf 1126003272882405530) (lf 1135002771931119662) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 106994141370981130044981282) (lf 1130533259983028262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 9445795897723312766998) (lf 3473695) (lf 3473695))) (node (node (lf 4362330141) (lf 10603528222) (lf 4362330141) (lf 4362330141)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 131957033566408) (lf 6789077433839769534472) (lf 131957033566408) (lf 131957033566408)) (node (lf 3482023) (lf 134154915053656) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 6641530507245635469328) (lf 4764917767) (lf 4764917767)) (node (lf 846771849111306380) (lf 1008918473160097832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443449557) (lf 138552156323916) (lf 16443449557) (lf 16443449557)) (node (lf 68727329169461) (lf 7969732108252646506510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 8265042144118633463824) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 8265096202707324796972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321741) (lf 891797947766325260) (lf 6510321741) (lf 6510321741)) (node (lf 2105473) (lf 8707908119275567382548) (lf 2105473) (lf 2105473))) (node (node (lf 963870386419851398) (lf 100066027552796) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058205) (lf 7822284277342989189172) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 16510050422) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 135250937036836) (lf 3375413) (lf 3375413))) (node (node (lf 794689) (lf 98966650126366) (lf 794689) (lf 794689)) (node (lf 128106595147913) (lf 963875879145553984) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 9002749773083725561864) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359103) (lf 8560181064089500958776) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4899282953) (lf 774698303698042896) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 1080987063388209192) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 16107044942) (lf 122610110881991) (lf 122610110881991)) (node (lf 13798700558169410289718) (lf 8560181040999756775438) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1140957193) (lf 8855446040869469945872) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558581) (lf 8264952088618760306734) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 16845537300) (lf 16980353181) (lf 16980353181)) (node (lf 141304358772929) (lf 8781397859094644441110) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 5973155861) (lf 8265060165114212745244) (lf 5973155861) (lf 5973155861)) (node (lf 8657575993) (lf 8265096207105371308084) (lf 8657575993) (lf 8657575993)) (node (lf 7986864231) (lf 1130534363923857512) (lf 7986864231) (lf 7986864231)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 7822338308443889827870) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 123158187999296) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 140746616209416) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 900809546141335580) (lf 9076897063737167347768) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 1155085) (lf 8264916043329066860560) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 139652339056726) (lf 5973401685) (lf 5973401685)) (node (lf 2089211) (lf 90169885884436) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 8264852999531353325596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 105564793733166) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 747687708499165220) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 9445561710542689075222) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 9371954881531346681884) (lf 103914386137229) (lf 103914386137229)) (node (lf 15302557896) (lf 9371810780636921724982) (lf 15302557896) (lf 15302557896)) (node (lf 9076870068535266164902) (lf 8707502788712033533960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490135) (lf 118759604551736) (lf 3490135) (lf 3490135))) (node (node (lf 57727112241189) (lf 131951999451166) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198289) (lf 1144024264971239496) (lf 5302198289) (lf 5302198289)) (node (lf 140203773452463) (lf 9002983960264349253640) (lf 140203773452463) (lf 140203773452463)) (node (lf 864785697394393132) (lf 9003074085033454960744) (lf 864785697394393132) (lf 864785697394393132))))) (node (node (node (node (lf 872488965) (lf 131948912164899) (lf 872488965) (lf 872488965)) (node (lf 11068316684945203691532) (lf 1008911876090232872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916691) (lf 116561923440716) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990184) (lf 135249326424076) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828892453732493) (lf 8264961079325340647440) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9002857885867424759956) (lf 9298059827641410191404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 1130512367248523272) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634747998) (lf 8707691946493453205524) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 47832447049751) (lf 783712102304301084) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 13288824902) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861))) (node (node (lf 794655) (lf 8264916051025648255006) (lf 794655) (lf 794655)) (node (lf 57730333745223) (lf 131953610063926) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 8707538817509052563464) (lf 15906726091) (lf 15906726091)) (node (lf 3277175) (lf 134155988795496) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11208302727) (lf 7822122127965194256400) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 1144026463994478632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834406036) (lf 1080980466318344270) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 9076536752677232869390) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 711647915559436422) (lf 8265060158517142978576) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107859607) (lf 8855446056262632734764) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1098963530625744908) (lf 8389369933) (lf 8389369933)) (node (lf 70927023743073) (lf 9003083046053221351444) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 5972877333) (lf 864776895597117468) (lf 5972877333) (lf 5972877333)) (node (lf 16980091037) (lf 109963242962996) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 8781478931584518651940) (lf 3408183) (lf 3408183))) (node (node (lf 1368227) (lf 8855256897381701435422) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 1135012667535769664) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 7305658325498614562824) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473791) (lf 9076689898154307928120) (lf 3473791) (lf 3473791)))) (node (node (node (lf 109960827576454) (lf 900799095143464976) (lf 109960827576454) (lf 109960827576454)) (node (lf 130853629116558) (lf 16107044904) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804250415255) (lf 117661971955796) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323415) (lf 9002983963562884136974) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 79724123619464) (lf 9298239956233342550032) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 819750794927980590) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 1098963531162615828) (lf 8523620447) (lf 8523620447)) (node (lf 141303419248833) (lf 127553416003606) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 5973155849) (lf 963856087936253980) (lf 5973155849) (lf 5973155849)) (node (lf 140750441906360) (lf 123157382692916) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 1099009161364930670) (lf 7986798631) (lf 7986798631)) (node (lf 3260743) (lf 135251071254566) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120682653817520134) (lf 9298077834343338311710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 9298239982621621616704) (lf 5302214727) (lf 5302214727)) (node (lf 9298240007367613317292) (lf 8707691939896383438856) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 1134996726765027356) (lf 8781623065464292442182) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 42334217707533) (lf 7379481334988652527632) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 8855247897879028072492) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 138553498501216) (lf 6510288969) (lf 6510288969)) (node (lf 70926889558125) (lf 8707601874500905631764) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5704491029) (lf 774704900767809564) (lf 5704491029) (lf 5704491029)) (node (lf 417835) (lf 109962840309806) (lf 417835) (lf 417835)) (node (lf 1056865) (lf 1130504672546062372) (lf 1056865) (lf 1056865)) (node (lf 3227913) (lf 9076689879462610255894) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651873420) (lf 138548935098396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821735768226848834) (lf 9371846809433940754486) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040680) (lf 6789068426640514777096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490139) (lf 134152767569976) (lf 3490139) (lf 3490139))) (node (node (lf 31338833158153) (lf 139648580960286) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583932489) (lf 123158724870216) (lf 7583932489) (lf 7583932489)) (node (lf 1144046262788341934) (lf 9003056017858387312648) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 864786796906020910)))) (node (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238057828838834188) (lf 1144019866924613672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1089988771796639890) (lf 9298122895628379537484) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986913395) (lf 82472901722126) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863553039) (lf 7379562399781945344016) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 698139315498287116) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 8560181044298291658772) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100615985488007) (lf 95667980976156) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 9298167915131978907694) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 15570526312) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 9445480653445977653284) (lf 3326247) (lf 3326247))) (node (node (lf 237585) (lf 7379481342685233922078) (lf 237585) (lf 237585)) (node (lf 5973286921) (lf 109964048269376) (lf 5973286921) (lf 5973286921)) (node (lf 15772246187) (lf 9445408580458776805384) (lf 15772246187) (lf 15772246187)) (node (lf 3219847) (lf 134156257230956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 711647908646338576) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 138546787237928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254295) (lf 1080981565829988430) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513849524) (lf 108861181181966) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 783713206178758790) (lf 963849490866487312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 131952938975276) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 16845488142) (lf 15101305037) (lf 15101305037)) (node (lf 70926889525313) (lf 6789140491931134230550) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 3825393673) (lf 105563585773596) (lf 3825393673) (lf 3825393673)) (node (lf 4362592287) (lf 112162266251316) (lf 4362592287) (lf 4362592287)) (node (lf 2007269) (lf 1130537659237564472) (lf 2007269) (lf 2007269)) (node (lf 3391803) (lf 9445705833427346587684) (lf 3391803) (lf 3391803))) (node (node (lf 29140078370853) (lf 7527136360068471586846) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 116561118134336) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 101164197019656) (lf 132507057823917) (lf 132507057823917)) (node (lf 79167521841168) (lf 9002983986652628320312) (lf 79167521841168) (lf 79167521841168)))) (node (node (node (lf 1006739467) (lf 963849490866176016) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 17046683688) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 131955623329876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280365750) (lf 9003056021156922195982) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9731948680) (lf 6346391615862070296604) (lf 9731948680) (lf 9731948680)) (node (lf 3825639465) (lf 100067235512366) (lf 3825639465) (lf 3825639465)) (node (lf 8523604047) (lf 1130504671606538262) (lf 8523604047) (lf 8523604047)) (node (lf 9482770506746634698944) (lf 135249997512726) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 253979) (lf 1144000075715428380) (lf 253979) (lf 253979)) (node (lf 581699) (lf 9298239976024551850036) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 6789032397843495747592) (lf 15638257863) (lf 15638257863)) (node (lf 3457359) (lf 9002839861568947552294) (lf 3457359) (lf 3457359))) (node (node (lf 127005338427527) (lf 1144001175227056158) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028197523471) (lf 9372081002112122585152) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 9445561702846107680776) (lf 62129856700463) (lf 62129856700463)) (node (lf 1008895937332641822) (lf 9003056051943247773766) (lf 1008895937332641822) (lf 1008895937332641822)))) (node (node (node (lf 112709673787531) (lf 95667175669776) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 8264961094718503436332) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 139654083887216) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852675792889672121417788) (lf 7969741118750436147220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108525670547) (lf 85767141785628) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548443) (lf 8265060175009817395246) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 1130537657895387172) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424537) (lf 8781623039076013375510) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572064459407374) (lf 819741997224230942) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 118210990497927) (lf 8265060179407863906358) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960214593576) (lf 8707529810309797806088) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178857) (lf 127556637229126) (lf 3178857) (lf 3178857))) (node (node (lf 1400875) (lf 11543085096) (lf 1400875) (lf 1400875)) (node (lf 7583932433) (lf 9372026963314640552008) (lf 7583932433) (lf 7583932433)) (node (lf 7584211053) (lf 9003074032256896827400) (lf 7584211053) (lf 7584211053)) (lf 12080930868))))) (node (node (node (node (node (lf 1138823) (lf 1080969474624847936) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 954862082686615592) (lf 11745452171) (lf 11745452171)) (node (lf 12396716463577138528272) (lf 1008918473160114252) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8657969257) (lf 91268860657676) (lf 8657969257) (lf 8657969257))) (node (node (lf 112710479126669) (lf 7822230214356251344912) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859493557) (lf 8855301941074556616748) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866671304) (lf 1130484879457419272) (lf 123159866671304) (lf 123159866671304)) (node (lf 9445872513900345131228) (lf 129752305074196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 116560313360530) (lf 10469310492) (lf 116560313360530) (lf 116560313360530)) (node (lf 1400987) (lf 1008901980485697582) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 972868789379727398) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 8781695096670051434518) (lf 3522845) (lf 3522845))) (node (node (lf 999886538786652302) (lf 963857187447570462) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126457260597382) (lf 12214452278) (lf 126457260597382) (lf 126457260597382)) (node (lf 1080992019110461640) (lf 6051207670890045292552) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195245) (lf 127557845188696) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617368583) (lf 17046986878) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 13422362664) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564368595) (lf 131955086458956) (lf 14564368595) (lf 14564368595)) (node (lf 16309182643) (lf 90169483231246) (lf 16309182643) (lf 16309182643))) (node (node (lf 96216999387275) (lf 105562780467216) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 1008900880974069804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 10403020812) (lf 1663131) (lf 1663131)) (node (lf 1153061709118619870) (lf 8781623037976501747732) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 963857191810515078) (lf 8264952078723155656732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559197) (lf 9372080992216517935150) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 16846274670) (lf 7852597349) (lf 7852597349)) (node (lf 3440943) (lf 129753378816036) (lf 3440943) (lf 3440943))) (node (node (lf 6510092317) (lf 7084360459103108497438) (lf 6510092317) (lf 6510092317)) (node (lf 13490512009) (lf 9298077853035035983936) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 7969732104954111623176) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473789) (lf 140753461313646) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122313) (lf 8264852992934283558928) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 14227767336) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 15033172046) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 7969822180245194080270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140973577) (lf 8265096187314162008080) (lf 1140973577) (lf 1140973577)) (node (lf 1107986675685179542) (lf 6715425586424339398702) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832803997) (lf 698140415546802196) (lf 14832803997) (lf 14832803997)) (node (lf 141304359002305) (lf 9002749780780306956310) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 729109) (lf 109961632350236) (lf 729109) (lf 729109)) (node (lf 8523341871) (lf 12080234548) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 1130534361642156102) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 101166210285606) (lf 3408193) (lf 3408193))) (node (node (lf 1026919682631049378) (lf 105563719991326) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15906480331) (lf 9298122889031309770816) (lf 15906480331) (lf 15906480331)) (node (lf 130307497500845) (lf 130851011411976) (lf 130307497500845) (lf 130307497500845)) (node (lf 774708756574732316) (lf 9445777902016500924472) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 13624270987) (lf 1143993478645350416) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 8264925065921484406828) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 131955757547606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 8781325800401094754324) (lf 1024123) (lf 1024123))) (node (node (lf 12013723795) (lf 7526983236581629083676) (lf 12013723795) (lf 12013723795)) (node (lf 12416630964) (lf 7896071250339426730030) (lf 12416630964) (lf 12416630964)) (node (lf 15101321375) (lf 1098963531296833558) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 8781478923887937257494) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 8855401011470265925660) (lf 1286173) (lf 1286173)) (node (lf 125358554317000) (lf 8265006136212335362102) (lf 125358554317000) (lf 125358554317000)) (node (lf 16577781959) (lf 6124958618387998687240) (lf 16577781959) (lf 16577781959)) (node (lf 3490133) (lf 9003056034351061729318) (lf 3490133) (lf 3490133))) (node (node (lf 8486322024707295297670) (lf 8855446048566051340318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231057) (lf 1008916274136858696) (lf 5302231057) (lf 5302231057)) (node (lf 132507192058031) (lf 9445624753240890982408) (lf 132507192058031) (lf 132507192058031)) (node (lf 131952334995496) (lf 9076870059731589120088) (lf 131952334995496) (lf 131952334995496))))) (node (node (node (node (lf 1335435) (lf 13691543628) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 963870381587218472) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 7896161338824648720460) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363561) (lf 127552744914956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 918820095555379338) (lf 7084369458605781860368) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702322458773) (lf 7822320301741961707564) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1130494775062216712) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 7305739396888977145876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3691241495) (lf 8264916049926136627228) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 8265096203806836424750) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 9076870023447705403414) (lf 3490079) (lf 3490079))) (node (node (lf 6509813789) (lf 6715389548831227346974) (lf 6509813789) (lf 6509813789)) (node (lf 5973286983) (lf 123157516910646) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 7305586267904576503816) (lf 1925227) (lf 1925227)) (node (lf 3195253) (lf 135254426697816) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4765048839) (lf 7084252365015470014480) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674276) (lf 1080976068271767592) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564368533) (lf 139651667968076) (lf 14564368533) (lf 14564368533)) (node (lf 13724904574675183108148) (lf 8560027918612425900046) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911371) (lf 109960827043856) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 116559775957036) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 972862741059141644) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841393) (lf 8781695095570539806740) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 188437) (lf 9371765730346996776988) (lf 188437) (lf 188437)) (node (lf 16980091061) (lf 8265006135112823734324) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 16846340214) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 140748495257636) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 9297969747952281223198) (lf 303139) (lf 303139)) (node (lf 15638143177) (lf 1008911876090347584) (lf 15638143177) (lf 15638143177)) (node (lf 132507057873101) (lf 9445471630853560107016) (lf 132507057873101) (lf 132507057873101)) (node (lf 3383707) (lf 8707755016679445807160) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605864921497911300) (lf 810727101253877776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218677297294) (lf 15033172008) (lf 96218677297294) (lf 96218677297294)) (node (lf 122610110881943) (lf 1135039055815114830) (lf 122610110881943) (lf 122610110881943)) (node (lf 13798732086115580952630) (lf 9076689875064563744782) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 139277) (lf 123154966773776) (lf 139277) (lf 139277)) (node (lf 31339772813353) (lf 98967723868206) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 1130504671472320532) (lf 1826911) (lf 1826911)) (node (lf 141304224686305) (lf 101165136543766) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 466953) (lf 8855355975473992138780) (lf 466953) (lf 466953)) (node (lf 11806492703664705601592) (lf 116560312827956) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927751) (lf 1099005862830047336) (lf 7449927751) (lf 7449927751)) (node (lf 3162439) (lf 129753513033766) (lf 3162439) (lf 3162439))) (node (node (lf 30239724216359) (lf 7896125284738862252062) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738445) (lf 9298167925027583557696) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 7305739390291907379208) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 1008895937198424092) (lf 9445831945212029468728) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 24740957888523) (lf 8855211853688846254096) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638464533) (lf 810742496161595436) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 131956428636256) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 6789140490831622602772) (lf 2056435) (lf 2056435))) (node (node (lf 1220629) (lf 8855148809891132719132) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9371810776238875213870) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 11006148635) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 131951865233436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15302557900) (lf 900819986267308086) (lf 15302557900) (lf 15302557900)) (node (lf 1908841) (lf 9076437670186895654920) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 127555697705016) (lf 3277145) (lf 3277145))) (node (node (lf 31338833174537) (lf 9298239963929923944478) (lf 31338833174537) (lf 31338833174537)) (node (lf 7584096335) (lf 116561655005256) (lf 7584096335) (lf 7584096335)) (node (lf 1144046262788374758) (lf 9076770936559321677832) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 900814494413422636) (lf 9003083092232709718120) (lf 900814494413422636) (lf 900814494413422636))))) (node (node (node (node (lf 1409359877) (lf 1335374) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059428) (lf 1080969471201902632) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309215443) (lf 9371900864724097204300) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541484) (lf 140746884644876) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 8855256889685120040976) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 9371846803936382615596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 1130522262853320712) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634616894) (lf 9002839851673342902292) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100615985488019) (lf 7895990175650529263644) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 16845946950) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407))) (node (node (lf 4362330129) (lf 8855211861385427648542) (lf 4362330129) (lf 4362330129)) (node (lf 48933166964745) (lf 9372026953419035902006) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 8781325793804024987656) (lf 15906726059) (lf 15906726059)) (node (lf 3342711) (lf 135255500439656) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13355786375) (lf 8264843985735028801552) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 123151745400872) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 14227767374) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 91268994875406) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783705509597364358) (lf 8855355968876922372112) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 1107970729880502284) (lf 6241755165) (lf 6241755165)) (node (lf 70927023743041) (lf 9076870022348193775636) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 188425) (lf 7822284264148849655836) (lf 188425) (lf 188425)) (node (lf 9298023808193998979228) (lf 9371846808334429126708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 1130522266074546232) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 8560181053094384680996) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 100066161770526) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258696) (lf 1144019866924728384) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307900154029) (lf 8560036922513145774088) (lf 130307900154029) (lf 130307900154029)) (node (lf 3506559) (lf 9445624779629170049080) (lf 3506559) (lf 3506559)))) (node (node (node (lf 109960827576454) (lf 918813493921382416) (lf 109960827576454) (lf 109960827576454)) (node (lf 1071952929991475342) (lf 1135039055815114792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164759) (lf 8855446078252865290324) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 9076770939857856561166) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 79724123619464) (lf 138548129792016) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655849) (lf 7896026214343152943150) (lf 3825655849) (lf 3825655849)) (node (lf 6376054863) (lf 1130537656821645332) (lf 6376054863) (lf 6376054863)) (node (lf 1157564759124345056) (lf 129752439291926) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10330573028832359645192) (lf 1008892084881047580) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 140750441906360) (lf 9298167918430513791028) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 1108016360619688046) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 140748629475366) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120685952352403462) (lf 963857187447881758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 9372026958916594040896) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 8781478916191355863048) (lf 1957999) (lf 1957999)) (node (lf 89620801191966) (lf 9445705852119044259910) (lf 89620801191966) (lf 89620801191966)))) (node (node (node (lf 42334217805837) (lf 783705505234534416) (lf 42334217805837) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 98967589650476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210438565960) (lf 139653010145376) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 70926889558077) (lf 9002749779680795328532) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5704687637) (lf 810733698323644444) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558540946620442) (lf 9371846805035894243374) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 141302345490649) (lf 972867689868099620) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 9445624760937472376854) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 139648446742556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 918834384776822838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 7305577260705321746440) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3318163) (lf 135252279214136) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999397) (lf 918828887084204072) (lf 57728185999397) (lf 57728185999397)) (node (lf 5167980561) (lf 9298167929425630068808) (lf 5167980561) (lf 5167980561)) (node (lf 1144045712696983726) (lf 9076842994153359736840) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1008901984982138926)))) (node (node (node (node (lf 1105927) (lf 1135030262339436640) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856010252) (lf 109956397858856) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1744981) (lf 8855446073854818779212) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 7305586271203111387150) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 7527136352371890192400) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 8855355984270085161004) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 1130484879725854732) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 8707754996888236507156) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118208171532423) (lf 9371729701549977747484) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 9371954891426951331886) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 16846225512) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 101166076067876) (lf 3391789) (lf 3391789))) (node (node (lf 532509) (lf 783713201815928862) (lf 532509) (lf 532509)) (node (lf 7047028745) (lf 918839882334961728) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 6125057697579801018376) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375485) (lf 135255768875116) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208417415) (lf 6715326490739862650896) (lf 11208417415) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 139646433083432) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 47834326425623) (lf 14362001486) (lf 47834326425623) (lf 47834326425623)) (node (lf 1103514964915290292) (lf 118756785979406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1187857) (lf 1008885487811280912) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 9372026947921477763116) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 891797947900542990) (lf 16980386013) (lf 16980386013)) (node (lf 70926889394241) (lf 7969732112650693017622) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 5972877321) (lf 9371810766343270563868) (lf 5972877321) (lf 5972877321)) (node (lf 8523358271) (lf 9298077846437966217268) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 1130538758749208632) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 8707908128071660404772) (lf 3473723) (lf 3473723))) (node (node (lf 88255274378863047984037892) (lf 864777995108745246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128656552321162) (lf 9371900858127027437632) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104396091597) (lf 108860778528776) (lf 139104396091597) (lf 139104396091597)) (node (lf 89619861667856) (lf 9076770962947600744504) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 9597722763) (lf 1008885487810969616) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1144052852273938472) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 138552693194836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 82473304375316) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 9731932296) (lf 6641539521041959993372) (lf 9731932296) (lf 9731932296)) (node (lf 4362543145) (lf 9371765740242601426990) (lf 4362543145) (lf 4362543145)) (node (lf 6375989279) (lf 891797948437413910) (lf 6375989279) (lf 6375989279)) (node (lf 1157564758318907584) (lf 7305739397988488773654) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1286299) (lf 8265096193911231774748) (lf 1286299) (lf 1286299)) (node (lf 14295867593) (lf 138550545711156) (lf 14295867593) (lf 14295867593)) (node (lf 15638257831) (lf 7305541231908302716936) (lf 15638257831) (lf 15638257831)) (node (lf 3178833) (lf 9076626837863919976486) (lf 3178833) (lf 3178833))) (node (node (lf 819750800901554310) (lf 8855392005370522796062) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644899552838074382) (lf 112163608428616) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438094895) (lf 7969885227341442498568) (lf 69826438094895) (lf 69826438094895)) (node (lf 10940039198) (lf 9076843028238220197958) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 95118293049483) (lf 9371729694952907980816) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622493385) (lf 9372081028500401651824) (lf 123709622493385) (lf 123709622493385)) (node (lf 114852565098911132447113276) (lf 101165002326036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117110136283283) (lf 954848888546983964) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 8855355985369596788782) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 11141341222) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 9002983967960930648086) (lf 3375389) (lf 3375389))) (node (node (lf 122606218043535) (lf 864777994169024542) (lf 122606218043535) (lf 122606218043535)) (node (lf 127007083520135) (lf 8855355989767643299894) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404873) (lf 8781316786604770230280) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211625) (lf 129755660517446) (lf 3211625) (lf 3211625))) (node (node (lf 3154485291) (lf 1135001672419213352) (lf 3154485291) (lf 3154485291)) (node (lf 7583899665) (lf 138551887888456) (lf 7583899665) (lf 7583899665)) (node (lf 7584211049) (lf 9445795890026731372552) (lf 7584211049) (lf 7584211049)) (lf 1135006073083625524))))) (node (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 1008905279020367912) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473472877395984) (lf 1080976068271784012) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 13577380161132323242088) (lf 101164465455116) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112711552868493) (lf 8264952072126085890064) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 698140414741495816) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 130851816718356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 116560313417877) (lf 6715389547731715719196) (lf 116560313417877) (lf 116560313417877)) (node (lf 2056363) (lf 1080959575597367342) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1130522264866586662) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 9076843001849941131286) (lf 3359007) (lf 3359007))) (node (node (lf 253981) (lf 1008893184392364062) (lf 253981) (lf 253981)) (node (lf 1035945575462789254) (lf 8265096208204882935862) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108541542600) (lf 6124994647185017716744) (lf 128108541542600) (lf 128108541542600)) (node (lf 3285391) (lf 129756868477016) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 5829873768000938803216) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 1144024264971190312) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530389) (lf 9298239989218691383372) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 6789140487533087719438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87420906365063) (lf 9298023783451228373008) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407855638) (lf 1080958476085739564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 16845471756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153061709118554334) (lf 9002983966861419020308) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 963870386419851410) (lf 98966515908636) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 16375832692) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 130852890460196) (lf 3457327) (lf 3457327))) (node (node (lf 532497) (lf 7527082316872943042590) (lf 532497) (lf 532497)) (node (lf 128107668906183) (lf 9371864829330008408128) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 8560027915313891016712) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506557) (lf 140753863966836) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2751602697) (lf 8855148803294062952464) (lf 2751602697) (lf 2751602697)) (node (lf 131403384971431) (lf 1008923970718318632) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 1135030259721961550) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798732086116386390102) (lf 8781478919489890746382) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 139279) (lf 116557896908816) (lf 139279) (lf 139279)) (node (lf 1107986125593821334) (lf 810743595673223214) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353229) (lf 1130493676355878932) (lf 16980353229) (lf 16980353229)) (node (lf 141304358904033) (lf 91269531746326) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3825377289) (lf 9371846795140289593372) (lf 3825377289) (lf 3825377289)) (node (lf 8523341855) (lf 1135006070466002996) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 1107994370387132486) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 108862791794726) (lf 3473729) (lf 3473729))) (node (node (lf 125355869642914) (lf 9298023791147809767454) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980237) (lf 9371909865326282195008) (lf 13758980237) (lf 13758980237)) (node (lf 139104127393965) (lf 134149546344456) (lf 139104127393965) (lf 139104127393965)) (node (lf 810737553593761820) (lf 8781713129760258621496) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 13624500363) (lf 6641602564839673528336) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 9297942734051098345516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 9372026971011221946454) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 9002686729286012026900) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 711654508266242076) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 8265006131814288850990) (lf 12886417590) (lf 12886417590)) (node (lf 17114587351) (lf 1130537656955863062) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 9002839852772854530070) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 117658213859356) (lf 1946329101) (lf 1946329101)) (node (lf 14228750536) (lf 8855301946572114755638) (lf 14228750536) (lf 14228750536)) (node (lf 16577781927) (lf 78074452492296) (lf 16577781927) (lf 16577781927)) (node (lf 3359063) (lf 9445777892120896274470) (lf 3359063) (lf 3359063))) (node (node (lf 31338833174565) (lf 123155906297886) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510207049) (lf 1080973869248528456) (lf 6510207049) (lf 6510207049)) (node (lf 140203907735727) (lf 8707836055084459556872) (lf 140203907735727) (lf 140203907735727)) (node (lf 1335336) (lf 9445804941206451241048) (lf 1335336) (lf 1335336))))) (node (node (node (node (lf 1335443) (lf 1135019267223158860) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 1008906378532012072) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 8265096220299510841420) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 130851279847436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918828891648401546) (lf 7527091316375616405520) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 6936804533563976614036) (lf 7896107278036934131756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 10402988040) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 7969822183543728963604) (lf 2089087) (lf 2089087))) (node (node (lf 5838725143) (lf 8855211860285916020764) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 12349300792) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 9445840933719586553878) (lf 3178789) (lf 3178789))) (node (node (lf 253969) (lf 7084324430306089467934) (lf 253969) (lf 253969)) (node (lf 7047028807) (lf 9298167919530025418806) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 7969669054559328321544) (lf 7449976939) (lf 7449976939)) (node (lf 3211639) (lf 129757942218856) (lf 3211639) (lf 3211639)))) (node (node (node (lf 9597689991) (lf 7379400270195359711248) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 13690830888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771093) (lf 9372081008709192351820) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 8781388847497343172622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96217938911367) (lf 9298059812248247402512) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957911) (lf 8265105209906579554348) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 1044920335097200652) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841377) (lf 9003074038853966594068) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1543675913) (lf 7379562406379015110684) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 17181139072) (lf 16443580645) (lf 16443580645)) (node (lf 3506485) (lf 7969822192339821985828) (lf 3506485) (lf 3506485))) (node (node (lf 319523) (lf 7527091324072197799966) (lf 319523) (lf 319523)) (node (lf 14564270217) (lf 1080969471202017344) (lf 14564270217) (lf 14564270217)) (node (lf 132507057873069) (lf 91268592222216) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408255) (lf 8781541992974418231352) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110510650499207) (lf 819734300642836496) (lf 110510650499207) (lf 110510650499207)) (node (lf 130853629149350) (lf 1135030259721961512) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804250415303) (lf 16912449614) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 8560262105793049591822) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 139273) (lf 9371954874934276915216) (lf 139273) (lf 139273)) (node (lf 3825655861) (lf 9371756733043346669614) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 1044920335634071572) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686273) (lf 108861718052886) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 729097) (lf 112160655638556) (lf 729097) (lf 729097)) (node (lf 141300197728441) (lf 8265105214304626065460) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 1108013062084804712) (lf 7449927719) (lf 7449927719)) (node (lf 3211591) (lf 130853024677926) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952419553314) (lf 8855355976573503766558) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906480269) (lf 9371954901322555981888) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 7969822176946659196936) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 1080953531236483100) (lf 8560262136579375169606) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 24740957921293) (lf 94567664025616) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 7896017206044386557996) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401673) (lf 9298240000213807661152) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 7969732111551181389844) (lf 2056427) (lf 2056427))) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (node (lf 516147) (lf 900815588220796974) (lf 516147) (lf 516147)) (node (lf 8657838169) (lf 11007123492) (lf 8657838169) (lf 8657838169)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 9298239962830412316700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 5534689829625983565832) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359067) (lf 129754720993336) (lf 3359067) (lf 3359067))) (node (node (lf 57728185999399) (lf 9372026940224896368670) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510206993) (lf 8265105225299742343240) (lf 6510206993) (lf 6510206993)) (node (lf 1080995317913796782) (lf 9445705818034183798792) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 918828892922937388) (lf 9076870068527682142312) (lf 918828892922937388) (lf 918828892922937388))))) (node (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 12885426216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 8855401037858544992332) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541480) (lf 9002839847275296391180) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 25840603766799) (lf 100065222246416) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 918828887218683948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1044920334828765192) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186097745982) (lf 9076626827968315326484) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 118208171532435) (lf 8264925057125391384604) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 8855446057362144362542) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 14496784472) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943))) (node (node (lf 6509813777) (lf 94568603549726) (lf 6509813777) (lf 6509813777)) (node (lf 57729259986953) (lf 900825483825446976) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 9002686722688942260232) (lf 16040943819) (lf 16040943819)) (node (lf 3449251) (lf 140753058660456) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 8855139796094808195088) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 131948912164904) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 1144030862041055310) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980628) (lf 8560036925811680657422) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 783713206245908618) (lf 112159850332176) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669463) (lf 9298167914032467279916) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 1130538755796418572) (lf 8389369885) (lf 8389369885)) (node (lf 70927023611969) (lf 9076897043945958047764) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 466967) (lf 8265006121918684200988) (lf 466967) (lf 466967)) (node (lf 4362592311) (lf 8265060178308352278580) (lf 4362592311) (lf 4362592311)) (node (lf 1941733) (lf 1130533261190987832) (lf 1941733) (lf 1941733)) (node (lf 3522871) (lf 8781541981979301953572) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 9297978755151535980574) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 8265096213702441074752) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091621) (lf 8707610875103090622472) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539327) (lf 8560262128882793775160) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13422895238) (lf 79170072018960) (lf 13422895238) (lf 13422895238)) (node (lf 1466419) (lf 1144046255204073512) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 123159530176596) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 9445705821332718682126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724123619464) (lf 139647641436176) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542185) (lf 8264961095818015064110) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523604055) (lf 10403102742) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124345024) (lf 130851950936086) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1269787) (lf 1080949679992717340) (lf 1269787) (lf 1269787)) (node (lf 17181450428) (lf 9371954894725486215220) (lf 17181450428) (lf 17181450428)) (node (lf 16040927463) (lf 5460866824533992112136) (lf 16040927463) (lf 16040927463)) (node (lf 3342663) (lf 7969822193439333613606) (lf 3342663) (lf 3342663))) (node (node (lf 100617059360903) (lf 1080950779504345118) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302181903) (lf 138551351017536) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574799) (lf 9002839845076273135624) (lf 69826572574799) (lf 69826572574799)) (node (lf 864780749256523806) (lf 8707908146763358076998) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 86321394720907) (lf 8264925050528321617936) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509781) (lf 9372081019704308629600) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672658419772) (lf 91269397528596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46732801187861) (lf 864776894657396764) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 918829986730311726) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 1044925283906158628) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 8560262110191096102934) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 9372080982320913285148) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 7822338321638029361206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 7969660047360073564168) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3514795) (lf 140749837434936) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 1008900880973791272) (lf 57727112224777) (lf 57727112224777)) (node (lf 7584096333) (lf 9371954905720602493000) (lf 7584096333) (lf 7584096333)) (node (lf 1974385) (lf 9445777875628221857800) (lf 1974385) (lf 1974385)) (lf 1008905283517022260)))) (node (node (node (node (lf 1006706695) (lf 16107462768) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 963880277192015912) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327403610133) (lf 123158993305676) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 7969669057857863204878) (lf 16443662515) (lf 16443662515))) (node (node (lf 81605370723237347941498886) (lf 864770298527350800) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 698140415009931276) (lf 2056403) (lf 2056403)) (node (lf 140204310388959) (lf 9445624759837960749076) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118209782210711) (lf 7084360458003596869660) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 131953073193006) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 15838961772) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 108862657576996) (lf 3457325) (lf 3457325))) (node (node (lf 794653) (lf 8855220868584682405918) (lf 794653) (lf 794653)) (node (lf 57730333745161) (lf 8265060184905422045248) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 90169080578056) (lf 1941613) (lf 1941613)) (node (lf 3391869) (lf 140753327095916) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355901063) (lf 7084261372214724771856) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 963886874261880872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426780905495) (lf 1135024762163740750) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 127552879132686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9346855575561) (lf 1080943082922950672) (lf 9346855575561) (lf 9346855575561)) (node (lf 828762948696850582) (lf 138550008840236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 1130512367651176462) (lf 15101304989) (lf 15101304989)) (node (lf 70926084087873) (lf 8560027923010472411158) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 5973155863) (lf 7527172387765978988572) (lf 5973155863) (lf 5973155863)) (node (lf 4228309039) (lf 963869282075787316) (lf 4228309039) (lf 4228309039)) (node (lf 1876133) (lf 1130522267014070342) (lf 1876133) (lf 1876133)) (node (lf 3522875) (lf 9445777891021384646692) (lf 3522875) (lf 3522875))) (node (node (lf 88255274414891845003001860) (lf 7822284265248361283614) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 118756383326216) (lf 139104396091565) (lf 139104396091565)) (node (lf 864780748316999696) (lf 9445705844422462865464) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11476770955) (lf 1080943082922639376) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 6641611587432091074604) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 139652204838996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 6789077440436839301140) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659219) (lf 6715326497336932417564) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 7527136368864564609070) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523603999) (lf 1130512368188047382) (lf 8523603999) (lf 8523603999)) (node (lf 1157563658807279808) (lf 7969822184643240591382) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1302683) (lf 8855392004271011168284) (lf 1302683) (lf 1302683)) (node (lf 15369609417) (lf 139650057355316) (lf 15369609417) (lf 15369609417)) (node (lf 16577847527) (lf 8559919828922833928200) (lf 16577847527) (lf 16577847527)) (node (lf 3244369) (lf 8560181054193896308774) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981531652258) (lf 116558836432926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302231113) (lf 9298077857433082495048) (lf 5302231113) (lf 5302231113)) (node (lf 140203907735787) (lf 8560181037701221892104) (lf 140203907735787) (lf 140203907735787)) (node (lf 1134996726899245086) (lf 9445777909713082318918) (lf 1134996726899245086) (lf 1134996726899245086)))) (node (node (node (lf 112710479093899) (lf 7084360451406527102992) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025331) (lf 7527136367765052981292) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866687700) (lf 139654889193596) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224719085) (lf 108861583835156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117110136348821) (lf 963856087935942684) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 112161863598126) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 16845684774) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 9076770944255903072278) (lf 3440925) (lf 3440925))) (node (node (lf 87421510402190) (lf 900806791724859422) (lf 87421510402190) (lf 87421510402190)) (node (lf 127008023044231) (lf 112162400469046) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388489) (lf 9002677715489687502856) (lf 132506789388489) (lf 132506789388489)) (node (lf 3228009) (lf 130855172161606) (lf 3228009) (lf 3228009))) (node (node (lf 11745468587) (lf 900815587817930792) (lf 11745468587) (lf 11745468587)) (node (lf 7584096273) (lf 139651399532616) (lf 7584096273) (lf 7584096273)) (node (lf 8657969263) (lf 78074720927756) (lf 8657969263) (lf 8657969263)) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p30522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea8b1c35b0aa210dc1bb516189d606028afc53b08560daa8aec42d0205456e32e865f0abe426a8acc7750e31455e2af86630a3617d2226c44d0892129a8aacccf0ef5454e28d8636a2a3230446885d711ad118e1d2836a88c3118424a8462a0cf0104833514f881e117a8a6c53b085642ea89fc2a1227d452e2a8843f06ed1bd63ba86f4a29300c402b514781a2442a8a2c52f0b0d44fe0d7913ea28706bc14f81ef03a6431c2bc47178e2e1be63c886f8a28311441c3513f8a9200a40e9513d8766016214cc03b07090a5614c82f7052944ee25c913989c213ea3b3c0410ecd1e3e22783808c8f142c32387790f361e3a187c313061e0c4453b4a5da2721af435b8a5ca273293c3588a508257124424686a4824f04ac0038126a26f0b5c89a41c38362070a89ac2dd165d383e06f81009c1b38342fe8e0ea26718ac4b051318972190623e84fa8c771904288863a8ba7002c03f90128b9f174c28785cea25f12f436684fea25b1e9438fc78b0e3d44ae0b780df202544a627d84e30dae1402893c5470aed44960fe823e8f3f08fc3cf87a10e45448e30e853b0c7144862fa861283070bec2728182a23f147c008511d81be049288dc18f13d5446629b83cf0ba5445e1f883ff07f63012808c23f0cce404288ac7410f05444e29b9040a223037c082510f8b221742886c05d0169442e02e808e8cc319ac33486d88cbb197428b8660a213057c80fd01f094d43ee07d90fa93cb063c0d489e483cb159c0f250fd835243f2883c18f033623ba882c4b909760db2281c1a9034e2f2a280c503091a140239fc7b705ea1d2c39f5103854e44063d887358f2e1cd287fc55f0d36196a87ec18f13cd43ee2628170a1f3196c32c82bd08b943de15b845ca1eb063c0d389c4a1e7066c0d3893a82e705740b950f189ca13ea877c1a7031e066c47050ed835243ae0cd8968a12b06a484a50e982c6057404650e78822189a3c6c74f0f361e32872c05d0165438e13e8100a1c31a6c2f650df836a080400850c58046431286ec29f03a5436e2aa837586b60dd286cc35b005a0dda86bc25b061543560638d68a1a70bec182822aa1a306cc2b18520a19f17c437750cd81ce112420d50cb8ac600cc0f050c9884a42ea863c5f10ef51d76667875ca18b0d6c1ba90c3809a1d343cc86eea183001c00580b299270e741c78c92a17f07fc1264d3b87da0ffc42b426d9a7609b466a50bd8f461d8e3cb8762a1770ebc1b550b98a4219b431084a6a16f20a442890b5831620ea859c5570b0523ee47d83ed120142c619c834ca15f0c4c33b437386b60dca667c7990e9906f60d681bc91c724bc0c888e28cef199433b4cc5828204d40a68e5e990f333c0a0812d192e00c46714c83998a321c0968c82998b050409a8cc4a15b199418c8676a157155c2c050a983fe0c2a853c6350d11429606f8102a14713ac35350a18cd6139c32b86a4a13f0c742d3867a8303057c0c0509d8b22424a84dc4e30cd61b2c35350998d5a31d284bd097179e2f243568bcca12f425c63886b118dd425e35a86bb18ed42560cd81a7126d1a2e263868aa12719a4344868b0c3a14d429046e3836214f414481c88dc3000c37186e0a123165c1de4459807e116237dc7970df5116622c9058a11f06cc15981e2a11b149c0de508b889e0e1a058c063048a02c2283c64b0a0e15da844c52f0b05421e131830aa10b13041e8508384b60b02840c00b024941fe7fb894f00e6244283ec0df02511aa633586a8a0f706c4008507983fe08aa660ccc31982129a83bc53f06d11c463cd8710a0eb0384185406982c601a23b6c7870ed941ce2a185451f4541c62b08569049d41be122830aa0db002c091506b8b2217b2834c66b03ca158c2b386a8a0cf15a41c250658ace078a831c1b303c941860728122a0bf037c0914703897e1c0a82ec0fb0021416e0ff8250a0b315941c450578ad20e22825c15d209541560d9856903c9414e1928356a0a30c9c1ab504982ba4122827c61d0c6d413625e832d0ed719a434547678ad2078a3adc7ad0ecd1ba6374875a8e3b1e8438e47698eee1daa373c6e70ed1410e0ae9042a0971324824c32502e5411e191902a9ff313247fc50438996410a351c66b0d4541160af81630165410e1998172a08316442e5503f8e5a1e5c3d1503d8abe17b281dc1ff049d162e286865a8b131624286858aa073145c28d85eca06f143428785eca06b157c32d47898dd21e2280dc31b203540ce3d5879c8d27199c26d85d70d2540c61918350a05f0b1c17f8254a05b06d40db830aa05707fc11850298776129a813c6690662171c3465025806e02ca811d015069940860578182a03f039c0c0501d8816110a80dc4b70b4619ea80cc25b202f07fc194830aa02b40143a2482f833a069c417501382e605bc19581048e1f14ec1b545f38e1e17c63cc8714817317c428a85f2816f02dc00280b88e931edc1a686ed8dda1d22808d00d0d2d403e11f900d8f661c9e3c587268e431eb4390500b81be0042804c15f0305401e2078432a00b1e843cf47078f5a1c1a801c7b50e1b1ddc38647ab8f5a1eaa800c32106a13ffe0ff8ffd865208b27fdc7ab0f5a1d0a7fcc15d01121c0e19781728dd71bac3814ff79fee2a7c038886e9fef01bc03a88b682e305740b84ff39fe630947fac3e118953fce1f683f71811) (ReplayFast.packedGroup 6 0x45a41599228972f43e4019920307163d0c2788437080604e461c8475077e3b0c5cb8f408143031c2a383d7004e0dd43a8875f014217f490546f98a2a1722050c3d7004e0dd43a886f900663ccc0f08235014205dc914803308ce44749034f338ac605447995235850a0d3c17452338b3248c602f8208a45b48b487c5057a1f200cc82b522d8066415c78f51dd875e38aa87cd0f91c49450e2af9142a1f33c4490183b1240643e48e7c3af1e4143e67919203071648b48ee87530eda1d443af80c707ae119c27881512446101c78e83bf0c0217f43028f251e4e3cb429b836d083a11d409c90f9239e3ae2917d037216548b6901922b874a3c7a914c1391d71489e0a28e6aa44b155c29686090b05488e86d875d080548862968582a43f0fdc468521d897613e290dc9d5021a2e0290cc4bd0d09473e15b91ce9e8310741b685370a7639cc20f8f40a42f0be40b952158a4618042b852138a6e0db2908c0312239483e1578128a41b15841c4520b89e2101a904c4eb2011481e9038e6f02a239b2903c143028a3cba902c0fd01d5480e8a48eb9025a04e473591bb1e41287e50f810f12fd480601a8056a3ff14c41b451fd8066015a8fdc5590b0d47e61928170a3ef018404651f584ba03aa8f9cb0302262b4a8f8c5592355438e8718f1ca3df13240b7457b892e13ea2bcc57b0a0a15e28f6c4e5030947ae218870ea3d300d41c15069806a41a28f3c4eb030947961dd8068800747040018718a3c7474c86d51e18a8e0dd28e9c75d080d461e29b8368a1f343e47904f378e2e38a41ec8f36a29701dc0085143a07219625f2c6d306b12e5e88e8b3189ca40224a0cb97033a06ac16c894117ca2cc489bc4bf065605ca895c4bf02dd1c5e1eb83d51c5d027e04f871703a143e621b8f2aa1c73c8c0f78f10a14f158c0f0509f8ad20e1a846c0c71c4941a62ad8386a037159c87c5013807a474a3d6c54922851e860ae912a8f2f05748094793836641a23c8c02d230d1e2e1ad914a8f0f0d2489b477781c2438a3bac1ad21191dce332909e8ee319a4853467d8cca19f20dfc1ad037d05a60ac816882f7056c0bd41d5835e07521bbc35b06ed07460d781d0839f06bc0e746998cce1a6234ac6670d291d2e332901a8cf3199433c467b8cca19ea34bc6670d2d1cde3a587368e0b1d2c382473d8eee1cf23b2c7770ec9000e3ba80028eab1dd43aa47598f161d62396c7970e591cee3d0873a8dcb1e84372448b8f5a122a398c7ad0e611dbe3c387928ebf1e443af448b8ede122a39ec77309151cee3b8848a85eb1cf417a46e58e760bd2001c6e50005477e28d85caa3bb155401683d706e946860ae91a0a3b715841c051d9897e43c289dc477227545b6016916ca2ff0e548bf50e78cda439a86dc02d21b51a2e334868a816300e4058470382ba1c0a075c16101d5189e3368626841306d410446a18cd61a82352c66b0d491a9e33586a683c306cc0f041df8366077a0b6c15d02d905be0ae816e82eb05740ba41c9836207220e2c1b10389071e0d881c683bb06cc0ee459d8cde1672344c6690d111a1e33486868d0b19a43424267836e099a0c2c15f030905fe0af817e8d1b19a434642bd807a0af28b5c03d22d5428e33590a2a0ab010482a5027898e409a8ebc2ff05814756172832105cd474e0d98127015607728e8c40f08b515de05180108467131408241d38a9206bc2bb81d2845f08bc17c8232a35b08a41855183806a449e2b08384a19716442e447998a6e460a3a6c1cd12551c560d7854706b6449c3bd87990e2a1d348d681d283c700cc0d990cb0ac6091c0f14741806645ca38dc7410e35473e34d865ca39b0eec1e841e383c6472e156830aa393157c3ca50c7a18e15d2832c3af229115de8638576857b06cc15e9064a2ab45542ba51c7856a0b9a8e2c1b3056a159c0ef45d38992174a8b9c1b322e51e3e2b2878ea37b0d6c8de51c3807e415a2a2c04120ad141e2a28506a38306bc0e947958d3619623c1c0bf0099079601e81b3057a0792283c7830f2a141a3b3c1b30ecd46fe159907ca37b10e41bb51bb885a12023b3c2b30ecd46e601d8388a36f149489351738ace45ca870c59121c144561ae847e8def1bdc88a8574a28300fc8a04427884e129a3cdc4c108651e163cd8784a2cf14c48b351b58d8e46ce27184fea2cf10b48b347398f5a1ce417a45818ab616028d8c6c906ad46be1948296a35b04441bb51ab8c3a19628d4c52d0b2218242e651a78a3617ba8d2c55b07560e128d1c1b30ecd1de632587790e3545660169158a34313140b7519f8b06467628785eea33715642c1519985fe09328cbc2f9049946562ae9177876245da8c9c453056e049a8c8c28b085e18f28c7c28304fa0c2a8acd16322b243760d790dca31b10d432e51418ab60e9c8a0518b8a3200428c4c2af0615461e1ad82a1229645b48acd1590ea9461629683a323070f3c1b45181879a0f1c25345818a621602845c559074e422a8bfc02322c545f633f86d68ef31d043ca450b8f361de4285517b8bb631ea8bcc55b074645de2988586a2eb002c04850dd8aa643722c0c3a30b0145ce15a81e2a2e316442f751538c12155c2f7464da2a61722324c2070615142632685090c9145be0d785530542074a8b6c1af0aaa074a8b5c55d211d45a60d981e2a2cf0eb41b55165846a)) (q (ReplayFast.packedGroup 6 0x4d1e1028250a68b16dc2d58520a68718bc3198520a68307f404d821ca67f13a408f8180a67b145c286863c843b0d142ee9010842f046c0bf41a3843a0bb410b4197832e20b40c6883e832f068c0cb88e0a677145c28c863d21f6004285ec50d0a2a174430948af939206444574423896218ac33e90bd08454cb62c983bca63b0ccc3444423881611ac21148af915e2e6a987c34726393cf6265930e9e33132c9964da99b523cf40f88f18a07f40fc13c463f8a3618fa99cc40b09154cde36393358bce1a9a7d3c63b1f4d4cce8eb824ea6630214821532f897a138c36184fea65b0ccc0b8416f810a05ba5efc4bd17bd403e2ee900f0d314cae2b381dea6530c9c3688356a63f00e40ee421983fa169403a8218847707f40e6823a8ec71d8c3d15317868e137c34b53078d8a0d5294cc539038d238e18d92990c561c143d49310915f27244719317263e0c940c7819317e622b454884bf24de12249498171115e2f745ff930717fa0c7425986ad0cf61e743d592f917d12f7e368876a915f12fc19285a30b4a22bc3688bdea64f12cc33d532583ae0b92991c2b3007a417a933c62324cd4c861908356a62f4c5c98fc9c9030e251298ed00302f54c5e4e4931d262d4c1e36893070d114c7698d8bf8a3671b2c8d9531b864a4c663698356a62f064c5f948af8b3e168c2d2876b115e02145ef53158a720712989c1cd04714a4625d91b48ecb12e4948460783d6181a397c6eb02d11cae0e2853d0a721a32244c085209509de13b872b0e5e1ce43b2848908454c462d384b30cf94c3e199876aa61b1eac966477389661dca985c62b25bd4c2627084fea60f13fc28084e1085e1202982c4e30d511d8e3b18422a607194432a93018b7616bc29052ff8a6a1722966c4db25994bf618c862b0cf1238e47189c888874a2c2214ce78662339a97dc4bb09f54be626e834725994bde2ec8696a5eb01e400852f3810e171c2bd52f1892e0f42977c53706d54bb68118678a5d70d3480a867aa5d312741e852e7810e0372972c6c70a014b8e27186c309f94b8612c92df86324a9433c4ce7897a339a96ec53b06d14b6e2b181dea5b312fc0b852d780720942965c32f25954b5620980eaa5a707a47a552d183ae02a41264ce78d9a339a967c6cd0a014b362eb8696a59712fc93f52c989ba02740bd52c784564b1629c81c8a5870c8c95152c186461b141ab52bf86460d5a95ec40f08b94aee041904296db17745b642a5839a0a9295cc08302d915ee2bd83d0a56f00e400852778a2249da959c02f0175339e2df876a91c7061c0c988e32566339a95ac5c1010e08c2959cbf3256649fc4a252b3897e2512958c03f20bd339e0c788ac9373326409a8ce691c70c8c19788e3033a061c4dc52afa25a085239fc6670c8a096439f52ad8aca0e02955c6d118f14aa62ee8696a54f191463252a5a07e09da951c6cb06ad4a8607f8170a53f169c4b7473f8e7e1a6294ec4bf23f14a6e3228694a52313849485299862a12bc03a80f702d14a5e0558b30a52b12e427e52938d96414a948c47709f94a3e0558250a51b15740ef528b8ed21ed2944c6430d294a1e72781791ded4a161de84a6a50725b4940c18713d549fe0418172a4fb08ac93dc2030b9149e629a863924ef146c2e4527585be4002939c34702f61a540848643058549c629981c4a4df12fc824526d897e05ca935c03f070541a61d59068a01700dc80552698aaa0742933c0e104cd389e01c8e26a4cb149c00b86f10dde1c442f88775037e38bc18a81fd24c715240108e2f2382096419f82f5847e1c9c17a526189c61a92893c03b224d10a601c8428a4bf0c941a851a78a2e469a92ec53f06d5496e2749008a4b314cc85951bd8a7e46f2847c03d211d0a3629e828d0391115e22b8388a4af14fc1b6509180c2424292ac38b2417013437a920a8897151c1cb80170a4e112a929c20906151e0e2cc82088def146c287863c803f004c00f878288971bdc0264445889611142535251846e38ba8aac42d06cd150e2a185fd07aa4552927c53324870a1c0e440bf8a9e004c05f9242a49b153400980cb07aa4312925c3b90b3949262989247875a161a922c54f00420314921c2372483013486781d0a2ab45541ba523f8a7a072291ec3b300ad48ee12d82c2a47315843095237865240aa916c02f00ad485629981c6a4171e042bc5207892a13ea8eec439071a0dda8ded16903c2072480c81c6a1f314fc0e4508d8a7e071a831c03100a1415e01a91a49c6703440284e2f8a9207c40e847338e660a9a715c8c9119a11a44634e298b82184a713c24b0ac6418a2bbc0df0aee4472214c24b214d109e2148426814342340504373805646f2050c0a106e6386471381391c55389e1d7920286e7028482b8e2921f2480c8ee838b06e638b48b58e2686e70af4719843709e2154401983730ac645a41598e2782a2389a1b9ce2f0e2e17f48e98372a39f0c2c111c2230b2a48c28dfc5fd1e4d3d0e12d828e9e83159c0f04f3388da232275fc2070a4139c6075801093ab05e421f89d4814302848e79202972f10c41b640a1a406028487c8033172e0ec409c81451d7e46fc7384b97a40602841d881511e610286916802707ae43e4901838b0a8e0dd43a88753199e1d7c3b6877b0142031c901838b0a8e485490590f90e8200cc2fe8b970ac6) (ReplayFast.packedGroup 6 0x34c43a458d835a34140018019060a057c2c6855b0aba155c021824f22b9191e67e81ed1a1d163618084a1035a485429681c90362160c2d785c10a42189c3189256835b00646478019117606b4677454b8a5a32020d6c55d0a5a07cc68792250a9632040d6454b860a471496b9172835b126c91286a71a5e348c8b58cd7035a15740d9852d06021284695936f0fda152c3488d131a4e189c1ad843f0c3614ac323858d0a411fb6695916b19ae1574296849b0942160c8a286091a461a4464483a71a2e117c21d87ec9913348c6958cd709361284689846523c610fc62048bb99fa33bc0f48c8e8fdb1a446354795807e116a0abc79502ae325a3ecc135193d1e563ca8d0903d233da3cac1f103ee33aa0abcc8b03d6322200cc157005e0c14019824d006a1f6417d835126d61e5402c80d91a0a00643f688ba9a0b14e411381c68f2b055c0af815d009e441a0abcd050fb20bec1a883050936124c180935526ca055c02b805126f244f427f84fb076611ec00c916903c20b0c3ca82509a0b05840b1803126aa34149a980189a0b00c43ec82fb06a201448d29379244a22ec9b54cf59a0a33d29bcc0d1000547ce11b83db23e626723ecc7d926f200c466b53798fb2015c9b29355076200648478cd69aa7061c42143ab87560ecc22d4d4982c2058c6a94d059a9207ac68247d9a6f24df402b87d903664dea9bec537005e00cc01a937b003248948fd9153893604242508465060a093465c8d1319fa348c6959153046e10fc581537b8762006668d801919f94de629c81c9050e04b466453778abe17ba433c86700ea22022f9c5f303794dd60b0816303660104008537382ba058c045537183d201329b7d16b0aba126c250804122e60e141c483a708bd027e11b854f07b2027a9b6d36507094dae0ae815f26d34d649b3c9330322239a9acc19d030e26f2932c39126b1498e29181f10ae945fe01c80baa16f21140c38834832f065c85b917ea3e312dc18f867aa3c70f54689517f860a000c01c824f005e45960af915d81ba02da4bfca1d13fe02744bf48bb9176454e1ec83d71a8544f60b08163002205740af913d0f9206ac3e6513d833a3fde0c387d699833fdc41c48bb894a126c24984a119820f5465e4197a16e0c1400180c104a2065c019803d0082471406b849b0942119465c8d2319ae344c69583d9087e22ea0cbc305216e0944060819701ae32e46918cfd07b208dc43a419781b2126c89e80c1092613ec0cb513d800600d406085f701b244f40cb84ed22b942de85b80d922a5457668d8cb919fa344c1eb838f23c5454e30580c10936124c27f819782be05740cb9153104e066441a5153834a062c422419782be05740cb50b78c12000c01c802f191e430c060815d02be037485b48518316214288fc16102ba4572861ccfd03e2346a855c0c110c141160ae882902be20ec0c6885c9aab0e4492640c9815217ba060c003194a03240608c8f005e32e20cbc1971145354e28980109903183c2c1442381ea108a42ac3a5224d1fbe3de80108fdb16448a947d982c2058c00847cb9052215403a884a8f7b05740af87c3030e1f523dcc3b30b0d1c5629686092155161624d860f0c121a9c6a991f11aa9141e2ae858288970bec1a8420f8046430c8bf41d38a361742085c0230895007e2c890d08007007c00181511a1d00660f58cee8007007c2c28d1b02c2057c001812502460a6c15982b719fa34ac2a4843502c2058c0af8399002206c4677852703d6074c28380250e3632e48b281ce800705840b18003002206cc67e400399ae00a42c28d1b0a92007c1cc8ca5060a058417d816320f600441158cef0032149c0f58003027a323c1d287151a25000e01481af02ba057c3dc87cb0fda1f64036810b021a000a00fc01f1a2d08360fc81f71a1e490c677415782c2058c88f401f8b0a346c6408ca50fde05840ab8163002206c40d9851319de33f400c85270a9207ac3de90450aea1df43bd87810e2217c437a81bd037e083c106926525de42ec1d08c8f1a26493400f9262a4cb10b42158cc904e6349a822c1b119de144c17d830107160dac216842b19920a5c8228d268f7b1fbc2c28d1b02c6058400885130a3a0bec18281b1045633bc18085f70c0a172c697867f1a4e1ef41c5836b085a332414b904584e61fea3decd1b0bfa06c467781b319fa07ac65280191902055c8228c8f019600843de804d01ae0254932504582be0ebc457458582c2058c00885851a2e1fbc2968ca5036233bc17d815d0602459c1d68cc906d610ac693829704e6059c3e3458588ce1614647936522ed161665281b119de00640d98cfd05f60c1411593650fde057402281e900421f843e1858500de0e2c3de80d707464114689536582c2058c8c55363846e33f29b0c5150ba14d7e2968586a6bb2d743588b5e944305840af81248b0b345c296849b092616143078d2f09f213bc1cd8a20a6b7057c45750458aaa41129acc38b073a449c6a053578aba07823f7c2fb060a08c425284931a3e32949aa83d119de08441e087eea6ab05840b1907aa08b058c0af80bb208a08d405e9240a19f433c02647ef82c2058c3f78010a6a706cc0085107a20e21240c388388ee3130c1968770a6a315a402091bca69f16b42dc8520a69b19bc2cb84a6a697045c08e8010a6931184232840f0909))) (q (q (ReplayFast.packedGroup 6 0x346e19c8d1a9a5700e48b94d27807245a2691d10b02e5346e19b8ad69a2f097c1854d138a22143432f4cbd865232f2684c1c1045d34060c0900919fb00dc05a4cf7801604a2677c6210a4133ae9bb864699c700cc0ee4cdd80c6082266bc64726ee428a65ec22d196b09ec1854cb38d7631b2657c4eb0d5132b607f81748bd717ac2904cab8ca2148238ac4c50e293296101924a99430cbc0448230993f02548044c9b86561fb2645c5a1264d32261958170990307fc11645e18bc21794290409f871e027a5efc54924c52e5e25e92f28a870e3c2a1452b868a4bda077c18f01dd02fe29580be88470c642114a1f89b64d02015c02b23b9042e0fb810a92ff0084928486381ca483a389c4df0e251bce1a086f290b700b4934485389624bf241dc327260d115e2b08456906b0c7498847ef865e49fa3f6c4c525411f6625e92e28f97057c81042ef8a720bba3ddc53b172d1e461938bde8f17132c98e4775876247fa3b0c041213d1c6683b879904551c560b8817300ba4172389c3470d291bce26b929a8de300bc12946e18dbe428a348c6cf20a1193627286d309fd191e27586a48b1b40244574585849e094402e92b68a0b10dc70f44ef899205ca1e5c5c70d150bbe11381c485570f141e584a685530aac17782a888430084717440d806241f2107cd671c7e07c471a420d9c4a38d40f48d6683a3043c08889b4837f14d432640ef830e064c41a40bf84e606fa04fc02d0a85023686381d080db00dc05d401d80da323c046801d00b700bc9bc401d817e345c68f808d01de083c0198035017a0e2c68f8799003a0e2c1068d1f071a0e6465e8cab1a02350402d8715013e350a107c38b041d03be04680bf041a03bc0b081630fdd03be24d84a102be00d4027803108ba287c66b408d9a3e03bc046800281df02fc1068d1f0936128401a803108ba03bc04680c081df057c41d885b021e335a05fc0ef017e00d41d4936c837b021c2e440bf80da323c0de8d1f041e02fc0de820d00660c14017824d02be344c65c838f12fd02fe05f8d1a841f1e6400141bd875e03be0368c8e817f0eb42c4806d1a3e1824077855d0ab202fc0018c8f005e00c48a98cd681df4d7c68f40bf8f32347a036c40d00da0eb468f80bf1a260e44011806d0a5a083417d849b0926345c0778003018232940048013249a01341078d230de634ac2c886090aae1d7c29090e11a5e424c27c84ef0b920efc1ae840307ae17bc2f68cb90c9e02a471540ef9a3e02fc6898391004601b4296820d02ba058c07783cf012243a41058227017a33bc026820f0de21bbc6958711199e15640de85050a5643141bb91e3086a16142c1440d817e344c1c8935a817f02fc1c58421007632e49ba8cfd004201b41068d1f0e2a348c8c280c1194a016c04f40bf884200ec65c937519fa0084036820d1a3e103468b83a70e2a348c05f8ca501de4912206c421007e1032210c06d1a3e4614001440d827a335a1edc0f501e620aa036cd1f00da0f6c1c5879887b7346c0368d1f079e0f6c036820d02c205740b1809121d2082c05e840d0eea1c4c37a804d003a1fba206cd1f02c60574048822719dd0f6e0368d1f01df05740b180ee811b05740b183cf011903be00b80ef19dd0dce113809081df089c1e7809080db0f6c0368003060a00e4127869080db01b468f859100060f6c01b80390b1a083493280ef06e635046848ce30f224ddc6a743738b1a0f6c9328003006e0074060820d081a1c6437a8755009a004c00a8cab193e326c88f854706e632b2206c20d0b1a0f6c036926501de347c2c88003006e00e49bb840d1a02337489f8d46881b000c1ed803700720074060820d1902004c02686ef199e335c3c58d2a81df000c01b8039003a08d42068d411a0203bc717440d80060074060840d195e3424009855524811036001801d01de38bc67e40ef8006007406087190dea013400987d880db347c2c885d500060f6c01b80390b1a0074060820d0bee322464586470fda08d405485e7072208340608003003a16341ed8039006e17dc323851100da32bc6508c810a8e38bc30e85f119661dec292857480db000c1ed80950b1a00740608045041a004c02686f10dde333c03680c1115a163402283b50182083468f81c70b82495c23e904480db0d6c001801d0182083468f815d02be434c425883b0f96215c42987bb1052219403684dd0b7a0d741da83470dc2218c42c846701de12dc20684210ec21c1c3d5817b0f161a62645c0030012347c29b8520991317dc106855f191235046558d0119ba351c009839d219e44fa644c20d1902004c64483911a12338c3c88d4e99130e5c9054c81995e327c6508cb5072e1e423f6c3db0d2301148b246479a8232ac009839d24150f6e02283da8b1b0114001803b07b7083406b90aa841b347c0cbc19707b6430c2c68d05000600f4106458d9a3607dc67743db8032323a106c19719ae346c0fb8cef0a7208340978cc8835b346c0fc8d0e832f48946918019035a341464781970006191c0208d13007232e41ed81ad1a0a000c00c8c8f032e191c01c80c101ae23020cbc58d0ab21a4429681ad1a0a000c0e4849b094248948cd91fb0a96065c35382df0cba0dec923845c8b1b1634348c019035a3414001803f006e48946918cb91a26000c01b803d060a093406083db26c6) (ReplayFast.packedGroup 6 0x7c47894da79b4e3c5c0f381f31b393c5e7ac81e91ba1369e7988f1703da369a416c4ed035642540cf882ca86b14ec31b543385fe0be414b4f4ba8663d147a581f91b5d50cea198dc103de36eaa19c1f103da3db2a12d425178550c601b8039270550be195815d1c5f40b4717830aa85b00d406d542b846e3e22a14c5170a1a18da277c08509dd382e70582111e41509e195815d0a36337468b542588d22eeaa10d0f5032606ac41f5393a84236fc0a38e80a2bb4e4c8ae542388da11c462954219ed636ec0a48e7c99ef001467b541f898a1fbaa0ec18712d1506e9628230a83306ec7965417830e264aa0ac52b2066322aa09d0330cf5504618582ad049914f629e8638a81f13140b9540d806e0492a05c2bb0615424e0ae866b066640b48494699856e0b8a15dc2bb0d31440606680cf1ab539e69e692fc99df33bc2534e6d9cf23a440f58e6c8d3303943118266854b0d04322869922020a92875d0eb0a0550263a486f2a02b40548585103a01a08f2089c113220543ae82990eaa27b13a489e4e1f865e387aa03c8531861501616b8bcaa80707c47aa540186821a624aec0f112b9453e274914ea54b0c4c33d467da54a19f21c9cdbf1b820e4c6de50b98aca42e29f7c50d27dd1b960fe83150dc94ffe2e08ca08cfb0c6433e53fd801604129fdc1051e314ede19983568cef401433b8e3f8e3a1b94135821498df121c33d4c219c7e308455b85a518dd38fe9db85a11c7d4ede9db8ab287970cc41e553f986620c2a9fbc53b0c79172629c85c8a7eb002c00380b4a7e70b3c15350ad8f4642b230fc61f0c710b2e5e582cb1719106620c8626a78f4f1c5c652df8c5612c407a92de9873135c26d8c388d33135c34c495d81ea25729f8c31919154fbe28785f4a7cb02e47d25327a64e4f9458e5327a64e2c5c9f6c5d716094c9e2ec9326a7d7044488153e98b7a1a12165c2cb16a54f9e2ad8520a7cb4c74638478384921e0a9f1c2f906a14f8607a8e94a2070d0432291030de54f7e0eb824ca7bb07fc9edc22d27b314cc0e4424183ee3db211ec24105e208f29ebc533045d349e2ae8d26a7ab12dc07b930aa7a7143431c53d186824b329e7c52f0c714f360038050a47f48fc11653cb865a1e2c1aa53c9971a31d49e3c64518c517ae19e92cc8bd317a42f553c58236479a9e1c6051b813afe1968ebf0d194f068529394a77f0944127803921c94ef6196863509861a329ddc051015e00c40bf53b98a2e160a9dbc5a718394ed61bc83b4a7670f6434b51e5840a01fc8f253b18d622ae29d7c51b0a2a197a9d6c03d04a54eae0da81b3049d381e7b78f1d0422381a34cc6450d3119263378648a753091415f53a78a2a172a9d2c11b022a00429d1d3a1007a093268bc66d1a2d4e86128824d270f158c8b44cb399662f2a3c5d3870f151e0e03187829bff4e8463940c3818603146ff509389963cf4849859121454e8663a86b117954e7e30e858b0c6d4e7620b84a6a737326c0ae84c90ba64e666a78c88a72f135c32286f308d6102c0888442a72b4e4c0e3828ea7270a3c29e82929d7f0a4429c8ebea01f136c8074d439a860c2a9c8c4c70b7a1a329c7c037024508fe1a285d9047d4e36274811f030936d62b3865a9b6307d47a54d9d9b6236740fa8db48b5b177c2d6421383fa1c7c10953638aae4d8a9c3c28b1e314e162658f1905161a32969d3851e464b4c6e05385a70e07c40fb8f10a28b45149c28a12a71700bc019824ca127191c851855f212549969328bcaa713372c7aa81e91e594e06194827b27014e1e6cf81eb1b5d4e1616a8b8c991f423c693817e835b06b4647530d86824c329c1c25b057d4e06110830aa6ff060401b9008a6fb1e743d586f2a6f744340bf4dff9ace032c6ff5379992234440fc8d1c8187359c0618d58a6df00c4091536d9a2233fc0f68c90a6d742cc2c193638ab21aa26dcc637052d36b66d68db8a6bf156432d535b805e44329a9c41b094d4d062ac865f0a22160a993c5dd18854c762ed8c48a62300bc02853079f7e3c0409d8deea5fb00c409452f78e6a0aa2979d2db26561a8a978c1d9049d4b8e0198f40a5af09441268563256f00cc8b445f99f123e142fc8f86a553400c98b52a189ae14aa80ec46b203932b62628caca53712cc1e0867a9b5b36b40f58df68547044432282a8823b04740c2423984720bcc1514cb3996631ca870c4eb21c149fe12e80df051d49a632b86a8a4cb0b745264571871615c2931c6b518d916b62d6924aa4a3157c331524d8b8208ba345c5bd0d15491e26d92a8a48b06dc71752418bce428a907c48d25e1482e33782030615478e0178054a3bb168c0fe82149c3f022470f51c582c2097480b50ab815e42aa8d2d00900ba34028cec2c3230b00f40f0517398c611ac62b516580c634028aec6370525454e31b8294a28b0b4c5c6513da6960602874c591045943863c980392411434e286919ca18f07341688f44a18b0bfc17c83051a5d430e17f82f9052142ae0568010a13f06048848128a08b081c6a3502184be189a75fc1c7052138fe2d18a9a9c6b12cc25b894a9c5f09740084e2b8652405c816825f0a411bc601986f09c3f13240ba4cab8caa32aa3f6c4c906561fb40b887cb0ba6353e07c80109a8f093c69382509a870ee41dd82089a83124c252937307a134be8168ebf0615)) (q (ReplayFast.packedGroup 6 0x495c215842d05263474409ccff216e2f7c0f8877b0be200023a7c30705fa08c22c7c6010bf6352a285d08d10be28dc0439257145a11f41f08a4a86b721cc1d6859f0c260c1c1d08045294a150487c90b7061234546928d1d06b6008c1ea858f0bf6148c2a1837510264de4a28874f0dc6159ca0e850a9337340445748738946167c83b908d09220f4404390b7019e22b21bfc59f294a423485b84a30932124424f81b110e60f440438081197e49741bf899b1a0616324cdc873211a128c248859f07a2020465f925d085610b48038087216e12644cd84532935266ea5290b7060e12644cd824f19fa16321bfd4a521f20dfc228920520f533f667e837f016933f624c8cfd2691266ea528499036215a44cd803928be4d2265fd08d10e6128c248859f07a2020404394a50932127c0d883a1197e340c8f1856700721194a2fd34b0165478e1838499049e02d49bf80b69a07157c232934b006e439265fc87308f60e841d6908d094612442cf83d10112020404394a50932127c0d8899b197e157c232934b114532fe24c856b08a60614451499ba94a14fc33783070cda126424f90d10ace0944232803d20f604640ee4873a0ee11e492b40558baa42dc18384992942478c02a8d03197e0954018823715de21cc0c2809913354f9e2d085a3153d4d7e33783070cd617b405c8563049947ce2b185f49c6700bc71945c98cde19a42e451b7804e0f5c8f04a5d88fa293250dd1492935286667f81ef1a211bee52e8a1b14261abc50c41558df605525fdd1b70bb617745fd51b797d617645f350b7a3e646dc68a83911921228e87680ef216d2116a1090f51146064442251f3a6be46dc1c5908d294a41dc02c8307005e00cc01882fd256a34541c78cd909320c1c126866b01720614181849f1a3a32ec67f8d250ab20b1c23291f2a6bf0e2c02b51b7871646dc9008c90a36f0e7464ecd1d192b06c42998c9c8cc719b433585650cc525fe337866d28bd1e16336866b0ace196229ec66d0cd614f22d4c42d222115561cc8c948a7b15942278658835f52940d785251a5106be1ce94a90ae90006000866d0cd234548db853d1a510006a5285490042470414d877b199e000469285610abe345469691e1227e33640d782ef87ae32ea0d7cccf0aaa10d401b907d0282332a000c421046a25fc65d85fd0f021bd43be87850a7e00842a481af0cde128c1848499092206c49af81c304164f9c0268001002600546538ccb05de3484291858f0a8616a42858d15077e42e43dd941d9a5a186c69453e7817a032c65382ef00ba348429185431a2a00ec05a535f850e332c00a80cf009946363778ccf231a155229ec2890a794c3e26f930e993b19bc33693e695eb004c00a8c9c95e32bd42eb8af099b710ac31b4663889e198a14fc29f0542336a8b6c2fd0cd219ac1a886d6a2af19b4335935ea1bb10bc31b4b7391c22db6a0e89e690b711449354855833a251a330c4fb0cc1073e2f8830319fe34442a4885b058234b414f90dd22da073c0128d15197619ac1d2885516e62db4692485b8be2333c42d8d150aca529242dc66b10b645b486d8555046a0a6c21a915707aa3492a55c5fd1a4952a62fe8d150ac23492a53c50d0cb15296337866d036214fc29054a38bee02e2a3fc32728fd52860198054a93f14ec80348d3a93e234c2d388b4a93f16942d188b88c970c940b64551886e1544325408d8a920232a4ec5c10c29526e0c088aea93313940c0549785d20b0a6c1d4971bde052c6c1549782a6051c754549587720f42a49c1e71ea94dc614d85f122d9436600b93708aab155486c5491846a216aa47cdcf0272362aa46d2970bdd522e0dd82db1e395226192940ea90f138495e548580660782a41c00702055206043822e93fb16944fe547f8da21a22803c4b908ee401aa3ec25927d551ee19386cf0d1551e62ad8380a49716c4925476390a618ac3b1547780724d5a931c34702f5491e35b92628ba705742e94c3989a630e271ac32506a910662568e34817f0d14923401b803602fa132c2650831115e01f8456a7570c1400e859f05f608c299dc50d267549ce26f92728b0b4eac2c2473f86821cfa2bbc0370aed51d69028010a8e70d0456854718326067c46c546388a2518a944c7ab251151aea358090a8df0cf419c833715b951b60cf88eea85738f4a158f488cf30c7433c546b8016040aa34c0050121519e29d836c9adb033c0638d6ca8cb00f488e5463807e0e1aa30c0050115517e2b48520a8bb0f3c909545b857a116aa2cc32d0d19515e01087aca8ab038c081544583625112a29c4cb0d1951469698cb5289f3474648944d83e233faa25c063061532b61958cac81df13b4077520588264812318c25f0c6151260af90d6a88f196c2325445836a08b2a21c59f003951062978533052150fe298836aa70b0cb49c248278c8a2f0a077c0ef09da43b40cf8826a87b0cb49a1868c9ab3033c0668d58a8773c847a481e91b7d50e612e943883a714440e954398606097c9a954378656491414982910362353a0f2c1e503014d8683b8294a40b097490250e78a1a4d82318c63121cd11ce236847317e13d6629b86129e630a541498329038d23860c981ab033e238278bc03500a932d61408cb49b4f19ac86b4d9d9b4e3cc478b81eb03ee3672798cda703f207bc6ce4f179b42) (q (ReplayFast.packedGroup 6 0xd4e1908352993b02ac8044c95a8264c5a5f3c2f9056609325efc0010459078e85f81e320612bd6000830705fa08b2525c6c520a1051e0a38e60946f02ac9044a2d83760282511d0a123aa0d5a502c5bd1e79266e27581810c8e0adc1ac487389de4aec439497f8106036247ec3310b7e1a1a47ac1bb1e3921ce2e68f3c82eb0ccc0ba435385be0d4a3fac3210fe905be264816e8dbb1b74875481386264bb2408c3192046214a3fac25b05be0a4a3edc25b05be0afa3d6c4e108b5163e2c78f788f37138422e478d897e13f23bfc4bd0ddf138427c466181a208ba316c323236117fe26386888b931b24990458f9f1a10fc76845798a1a14542e6454181ea03c447e450b940a03cc47a4463863a168c256867a880b0c9438a43098612262a1bfd2dd08650d6e83b808721190c262b789ea83df07bc18483991dde05e472543099dda05e472441ef871a0e3c94341cf86b20d4419386d4835f20443ed809d0fe9013625e947e808b00049ba9350800342340008045075e41dc02b8059005e021c06c4045808a52940f781af0ace2864a5281af0ace07bc0268045000242dc5128a3906ba28bc1f18579039e1dea0d7d4a5216e126424f81af06122924512837908b50c260d7804d008a07bca5290b70932124424f8a190ad2116c5f88c3d06ba30641f084fb18c507be026853f0922127c371837e835f10d402a8001074a47a2026c4990a7e000423190bb093e5294026856708b6011492b866f0cda4344a55908d0ada38a463280559a2a34b421b8d18809b495c29f80012176118c022856d211a0134a558e2914a6345467f8d251a3207bc1ea8d1118661b8c9218d29083e332a026c53f000242ec68c853f0002118ca52855f008a42dc02681af1996490c02a404d8a7e000423194a50abe011487c8269216e19b43348637009906be29f866d0cd2107c31b8d2880ab34546888cff06b634b2026cd290a4a345467f8d2d005a186c8b1878d0c590116000804507623472022d0770002423418382fd00b24ad42c48d1c802b0e949004001800210140008d15036214fc4bf8cff294a1584a5590f9192206c429f897f0ada204c3308499092219bc2518309217201541448001008a150485b8021002a013437a8781035d01566488001294a01542b48d1480ab000402a8405993a345202ac0011a2a529429f90b70cde128c1848499092206c485c85612956344467f80210f5a34b2000c53f19221984337866d000243440228d211a4a34141ea80dd118100066488661004600042fb8045294a43e485b866b1a4233fc68285c9194e0efc00980551a3a52ac409804d0dde17c4a4880b880ab33fc2fb86690cd6155c69285ff07aa34c491184ed0da9000602294a5216e000464886611a42347467f8d050aae329c6928d5507aa4db486d924f0ea2332c3af8149080a34641df805486df191452d4055875a41da000c001192215b41b794a50ad6011487c90b70cd6008c40980550a16198402680130b1d198602280cb0b1f34846828ca68a171bbc9b8918c80ab01146858d0d1a0a35546514001992233fc87c856d1026008ca52855f06de011485b80151a4234b468287ad194e344406590cf000100562b6853f216e005402a8d051f3a33443d692431a6d015629f90b700262bd4921877e808b011402a8c9085df0f546254055a11a167c18382fd04621e6c68a908d0b3e0c1c17e82311c660bbca5280550abe158c846859f060e0bf4118879b0a1643e485b84990cd219ac181849f036238cc9af86190b1e021c03c907724ae40241d7804f28ea44c422d81270db20b7c160458f8932127c2c683af08b6418c18182c71a3233fc6968cd9086e0a845c04055a11a167c18382fd0462142c2c7861300aa38cc3308873117e031c65d4873a16e2f9c8468499010e020c92b89572262067c6214055a11a167c18382fd04621e6c02a8d448f3742341d28f17010e41da02ac59f211a0c1c17e823100aa0e9468a4055a11a41dc0438f1700a9142e846859f060e0bf41188045294a42dc24c85570aba093c64883b10a161dd2330c3d707aa330a1fcc3f918490fbe24c84910cc10d6e0f79158808b167c1ad804507dd1dfe6588ca3196e515c6544045a94a011464a9238808b529485b80450aae15f45f48d2507aa34523a7c5dd1a490116846830705fa08c402294a5216e12641da861320ee1794285c0870102266a1f7c35b008a52941f78c9d0e9e1dfc1da850a8eff126424f85570ab2116c6928d191a2a34b41ea843718751d3e2fd8d1d0aae34921f7c35b008a1264248856d0c02142c27d83ee8a1714fc85b849f20ee497451193790dc6490c3cd43ef8c0215b41ad804521f214fc84681b1076a25fc2858813149628dc1f083ef145a021c42f450b8b3e1d3c846437fa48610ca1adc37f294a0d6c2b1887307420eb42a090f9216e1dfc5ef86010a46204c2ba8a4b0ef6333c28583ef1a2a436c67f450b97be1804a5290f910e60eb41ad856310260dfc846859f060e0bf4285823097bf21cc1d68d1c90270114183830928a24de23bfc87306fe52941ad856307420eb424c849109fe45b468e860110250dfea52835b0ac621cc1d690b70bee0dfc276847d24ae0efc68e877f17be33fa3bfc77f0ebe033c204437f90e60dfc88a85f7294a0d6c2b1887307420eb487c82fd0606) (ReplayFast.packedGroup 6 0x32c49e781b10366346465885190a2600342c387c101ba02441ae88179046205c3fd4d199e523d440f48dc69a2302ac1264cfb833e1f0a3fbc81b033e1f423e3c7f70f8d33ce00e902d06420c9467d87f1001e04043f381bb19e606c47354d0783623cb23fbc19f0fed33ee19087fa99e703c43e84ce99e3a36ec0f48f44902f18ac40b4ce19d263abc1378e7299bf0024006815d0116000a66dc1b5036e0c8ca22944306153366193902c8f9b1f340d5819f0f911f363e6819d100533360a18d6e99974e4c0a2814f02a235ca663ccc7199604d40a08e609997331c6bb812d1b1d331e0a2814f027235ba65dc14d026a3b7a653c0bf1ff642c22bdc4bb0af51f163e985a30f89328e51b85ef214532863228c668ffb0574334833320591fe63fe85a30ff1324e4038c8d8d7a208a633c25927e5282e2d586a7091a125c3b582f90b391a8e65586a28ca7194c50548d38bce1aa2438d0ab241121a6469886910da16844384bdf80020c1c5ef822b0c1616125fdc5c719412e56272866296b7081c9254ad9867a0ce45ca8a3715b12c46055817e94ef028c8054a73864a12fc9368a1b02e1289e804937f0e29289620b811708bd28760058007286d193e329864f0a41286ea4c889b1661286627186cb0d49282e27386a0936f1394598900b030125ee1968688905f138c25e86a5105e1a9a2f9c2b319c5005e00b81e9004217cc8e0422584420894185492f8ab2188c290490d89c602e2200c38f08021d748f048db897a1394199817124da2cc40c0889b80ba402a417c55f213a1daa1c1c03b07051df61a386ad25991d9e33591088e9f13848e84663897613fa2c9c65f1b4e19622aad45d06da14ec346452f8b260a7e03083bc84db0e3c8e991b680ab015472883d71fa501561ea83d91c91006e00d826d00aa1554297874f10b61d3c14f839d2402323214fc74f14320c0c15f86630ece0a7c50847679a7a04dc6744763885a04123a7cc9320ca0e3c699813719bd1c46417889b033624ba297c01b04da1554297458d8cde19ac8f9455584da419c8fe8c9323fa09b42b6801b26f2289214ed0651ce10a4620584b10ec5015600d80010cda0bf4334830300aa15543358bff0b1a0a74136801b000219b417e84990606127c1488b3320ce406c22d8bf10e9e0b0c388474f8ada45249bc471196e219141668d3c8deb3d0416181dc8b1b28942aac26d053a0e64833838f1a7d0a76136829d0aaa09b400d852f943228921f7d0330e250a7600d826d07de452417e83511432126418182bf030214bc14e83991a690a763a7829d07323382297c4990922282c4bd819909f6283a1f7c499143509c613883ef14d6168453943ef8b4e168c59c4271967a29dc2d28b5a84db347400d8d3100020bf4181835104da0a4429783ee84db3474698801b04da0bf41a88d11226a2822136c66d0cd209a49e7826d22ce09c22b9c03101be04a489d810484e30bf41a883ee84db00041368cf319f609c4663426d84da09bc1398ccc811b14b4046409f800233c465382111a41023630785ca80ab47ac29d828f0c71014e4d985a3136d009646d94171219006e00085730036149c678401b804a163402a8767003615cca268cff00a61e0437a8021000233c406790d880a71524a558574804b32442b9801b00aa16343b38053000233fc6788d25197652ac29381eb046e009404640538932526c017800100a633fc6788d250a4e07ac04f8d15115e00bc05191e9070a045c8c5457380aa347200dc0551a3a163402a801a8a7b19b4334853b19b5006e3b3800119fe33c450e854903d652ac1ce83990a4e15cc6488d190efa1dec29e914d0e2217c46968d29003644fc6658cd908a246ea3b3c4990606347467f8767143a0e6489385611a3232ec29e9463201234b41638cd902f20a844da47679a3a00046788cff03d628922aac39d0aa9163602a876709323474513858d143a0e7402080571921289e24c91271c4e2874159949a8ecf01545138d250ece34541ea8be88ecf289c24c87672935289e8338a1d9a3a0e3c68a474f8732341a02ac66f0cda01540d990dc80ab45e46988ca31a2a01542c4860d0e9e000417e830322ce45348328297058e0b923a7c74f13ff000467f8cf103d232423a7c307049e19ac6488391144e27fc3a78a1c80ab34c465180551a292bc65788bfb1622175c58a4bfb8bba176c6334af198822c0c2ec8c3a95df2fec5788aee80ab1624306849f0932116c68c80551a4a0e341ea8be29947126424f855922ae328c15b924908b9328e336866b0ab21962297c0010cda0bf433483030a5e328c9e750dd8aba14c429050db83fe40648e28163002250c49ef469f8d3e1962867c6690cd61b5a0d1c1bb034542e603d8010a16f33146b9812d1b1528fe50482d9142d142e2a0850a88e311c4520846d147d11c6238846b148d3d9ea128f668a7314e400f5023985a1adc5d14f67976e11ac5df48db8326067c46d4f178156416a776c4e91939392e27186a09b63124424c84fe9a970c7c0b44cfd89d633f26a2c48d1a0134de16f90829a17134c2954d03810608aa67ec6c50d4d334616f923a999f36b40f481f71ecd330e431830a9963438c65881e71b6132fe36a835697bf0c1c5ef4cb78962102c07a876299633d140f58f6c83c70c8c0f14ca981564e32651d0dd051d))))) (q (q (q (ReplayFast.packedGroup 6 0x46d2007c7e70a3206cc0d8800f0c821fdc8bb9388801f003c0db87e705d20a0c28c8513036606c424987f10a39124e27187c3092613fa007c1b70fce127c0d987e7036232c428c85130c821fc471f800f102a041228ec7f72712328c2c341b78fbe1f9c28e8513036606d4004851f036200340db92d3035e19043f887c509c61e1c02b8d390c3218dca1787ff0fa217445ca88728f0f1f9c0d881b305d232c20dbc7df0f1a06dc3f385190a2606c42c387f307660a5440387871e8906de0db81b10fe6201c174880b06560a5a3c6c7df0c821fc440384e30f1a202a3f9c5190a26147c32087f11c7e18da3efc7e7036606c49c487df0fed1fae1a290108f9b1b7c7cf47c1900e06443ee47bf810a037212ac18d100d08fe41087f9031a1efc3f5851d0a321f343e4929709ca3cfc3f98805103e1f040fe9009291a2024400809504aa403411f4f518972120279fc4e5225d3cee1748f729b5336a479d8f6303d237c279dc1f703d636da651c3b30a011f5e19584ee8f831b0c3e08ca30f91095605f92f90fe61f5c0d981b50156095278dc1fd047d1f4e40387d3103518f631e881a8f830ccc3e04233846605b26d6cf611e7607a46f74ccf999e36b478d81f11e7d1fc63f888069a7312e423e84f8902b144c004851f001a18dca1b88149a1b13943f18d0099f343342534c9399f234e40f38d0c900702744604641992619044014f45836606c46744f41a346516a747c4c70d191a8696d932b0d411d2630b85910c3119fe19e87492599187e23d913884ff09fc30f41bf8cfe06fa730c0371cc139ce29f92429ce314341b44e61a89602d2728c33328a538fe27184b90b0e160c23e86c709f138060b092f52755377e52d8a590d62285a6dccdb911b206744be4db9830e064447b4db39d1e04bc6e74225800208923b3c4eb0ecd35460af90169a7f0b3ca3e4d0b8d66342a505c6c1141524be0db892e8e9f11dc3a74a2589d2289246dc7fd11b517ae35a85ea8a5f137c93143c9879214ba652c5b5194933e60008cf888c71ae42314d3d862a38fa69ad37f213d34ce67b808e8e7f135c39f4d31860250e2696c001270134a618e91dc9a4b0d148074d21a94a46f2683cc9b06cd32d60008cb49a070c1c8624cff89ce193c3524cfb84c6189a146c28d045d29de8b08a77241133ce0ff93fe905f1b0c41747f986621fe467945bf866216fa67ac087249933ce0da81b719e319a49fc4cdf865e340a66dc80b100d1f163e288068227096408947f78366341c7aa81eb1f2d1f263fb8ff70f91336666d818c90e7061c3ee481f903e1aac8288806903f21cc40f4ca38a3a146465148738d7e336440d47c18f821474289887299b31ad499788248f8320843e045bf8b7e5112410c7fd104132e60788e00991b1094866482190421f740c487d0904320840af866919b1208e41286b5103d208640381a10fa120766d981eb1bbd152ea22854b035d2066194828e902f069440d48158a26003c28f81b10206454a407c6c70c8d1fc63f888248fef1fdc3e8480d83fa176c3cf874a84db0f5c136480b833a1f423ffc1b7036246ba3fcd44328891fde0c587dc8fe31ac441147e9897643c23f0c4e30fc11f8e27193368fc31b1c90e47d584b24b7a3e9c6b710491f3e0af87c28f8f134c34b47c590461aec40f47c38cd640b2320cc8d103518f635f881e82eb132c0ba449f836606c479694931eed0eae2129180831b063433483ab0a26147c31c82fd06ae127c694881710361aac00d835d101a0f8440a449f831a0bf41ab87f10756144c28f818d0cd218e428e86ab0da6006c2e5849f0fee0d7440b8d28893f144c28f86690c7212642488d510c82205a1d5c18d05fa0d4431e85190a26161c0c684990cd6127c0d9851f05be196c3f38d2d104a1ffc3228819075627fa3dec519036645dc4ff463d831a1f9c0d7c1b30362347467881eb19fd06360d981b5001206dc00687c5064e1ff4185801d0006337c2cf80910f2251ec0c693bd101e18f41a880d105be093402b80090006034424d84a102be003c1d283af024611743de9423035e32e23dec1b3036233d43de463d836606c445d87e6831b1f143fe800d001206d40db83270616000c048801d0b3e1e440af87fd036606c431e88bb0f861f540c687e28c7b007419384930b3e1a34289851f0c7a0d7400480568f8b144c28f8cf30fc21fa43f8882106420c941a78639103a146428987d30f8a161c1d9850119f61f1c0d881bb1cea051479c47c58b3e186474487f901e21f143e747d38b3e205c3e985a3103e18643efc51922ed1f4e3e9880b0972061c3ef8cc989ca13fa410c7e1036a00240db800d0616057400180911042057440e8519036600240d8805722ee1f9c1d78cf5028a3322410c5130012003c28f81b70362015c1ae81031b71207600781008fd31fc43f48350901f1464289858290171f4c0cf881c8fef1fdc41085a5101d1fde2d385a310151fa667983251046168c40f8be50fed1f9670882111e511f8667987e10fca0c843f48d2099f733ec3f14d218a2606cc28f81b10c7234643f347e9836606c43f493890fcd1fa633988228fcb0d5c3f0ccf3036a06dc690830b036206cc45d815d02be1f543e187e90fc206342d1881b0da61f92690c3251a42003405e808b1ab134861a78325064206cc28f81b10fce) (ReplayFast.packedGroup 6 0x5849ce43db87b620cc0788884a66f0ed4298836ca65719ac854530ba1be08c2981c03720bd4c061978170a5ef1bdc72852df8b2e01941de4815a5be20545b452f5a6ee1a9a96fc81525bd4bb60908119001d4b7e16c8b28a1872cbc5eb862b17751f7e861822a8b5f16bc2dd864f0fbe182c65752dd817e230296dc3e111814ae646388d50c56222a2e2c25b058d16d62e285b500210fe61ff83f8a50f0cf41a29472a4f701f412a4eeb9f7e3bac09e8ddaa4f3002c20b9284a4c701f40074cf184c233c2929c32f091e105c08281708cb70ef428d85150cb549369bf90dea3eb13a48fa51a5a34a488c8d284ed21f9492e4ef862b135548fe4f886b913d548e646b86af11a9211e0c988469083064c42052238326212290bd21f116d469627491a523eb40240c080ad04a947ce115822f0a5a49ea8d2d1eb23e613a40c08117234a47d492f51a5a6fe0cbc8d287fb0c9547d62748181022e4dfc0af90df234a41243258491231d47ce0d481ab11491f5616787d4a207177488180bea3d706a40cf8838a3c7001c08251e18016038492951df893e18528eec1d9058d474e81781d91a5d47462ed9124a383450c12751bda5ee1ec28ddd3af26ed46de28891dea36b49e491f518d817e30f28c5c4b109663032629cc5316a1453e19e914ea31317643f55177a0ba412a8b7d03310a5314e3158c52a2db16842d18a98a2c701646ce515985b22d42843c66d210d2e2e5c5810d13c5454e0ce8966943712fc50d4d3d9a7a069c4644d3d9a7a454a8abc32303fe462481851539192066c4b34d3d919234f40c789e2a15f0cac8934d3d98821f045e14487a00a199495290af090e34f28a7c3391629319e19f8c66a297471480c812898833104631513f815e146268bd04b21f601fc2f088088b27345c2c94c4183522322268c4d1188144f61928cbea2734c7c0ee803d02fd334666894651a6d449e9369115900a01745984e139d16059c70950e39e321f4c82150dd8a26205a86dc4bb0c990ae615c80e5007a04a25fdc1ff17f508e63988721066e073411c50b98aca42e2807c64f201d43663558356a18b15fc30c50b98712116401d91e6a15708142f0509f8ca21aa2505c5df1415427636f90ea9ffb13a47fe925aa0f713a412a8184a0bb01fc007502d83fa1faa80dd04b0fa647e280bc32f2571405627490119e8a4022329c5e30ca5403e273840f04aa32bc0c2914f08ca11e4893500b89d2496c8218f191ffb1f4c0c04ffb8d92414a7fbd0150ee53d8e20b811701f247d27b0c17f1e8b029c051800e901314840bf44979c7e13140bf9009022a125c3dc88091a9d38fe05382169c031aac8294dff881a036a6a7c1af234129ce0538a7299ff0c943e14cef8666132c2aa81750f760db429b8e5099b717842064cd9847e47e2655c1cd0551328e8b090431e321f4c90443cb8da20f2a600c3b900212fd63658500960f138497d4a77885a05ba539c0a3035e05ba513ce710701286e197870300fa1f440b849b7897a1b5a45dc6d3257d226e27284bf09fd21ce2d091f090e30ecc06d482f8642435a412c8250136025c4eb4825960e02644cf48238542005a40dcdff10361af435b8c7e903737fc40d8bd69043087c65a481f8c5219e240dc6af17b1205e0ff82f704c241ec11645b18b62004240ac2cf05a62cba405c4bd0d1920263dc921700d1201e5a98c570c5631ca402c4e5100317840c047ff86220d323fec43b086e3b723f9c7f317ee1ae460047fb801e0404082807d281d1fe619781728fef096498547f38d661ab45fa47f18156094a3f6cedd1dd210dc76f47e7856e0b92004c0091c011f7e0048cfe8fbb002453b47d38012226a351c0090d45193e004864e8fa300244db47cf801220ba3e4c00914351f1600488708f87002451347c1801229ca14ec00905391ef600490da8f7300248a5478d801242e23c3c0092015101600484048ed7002489e471580124e62320c009287918f60048cee8bd300246a745e180124e922dfc0090bd115de004939a8a9700243f64521801242aa28fc0091955147600493028a33002438a451380124c0224fc0090bc10956004934a836b00249a241b380124d3a0d8c009268506be004905c831b002497a4029801215da008c0090a41003e0048010801b00a48b740098012003c3f381b504aa0ba43de818d001a51243e0400d801e095400682e88013003c12a82e9001200361958cda8013003c3f3825505d206bc0c681b528921f243f381af001e095417481b500120034a17418d801e0954173400f8a32144c0d987e7036232c42c3800f0b06183c0c683b11e8906363f381b503620b7416d88070ff63ff40c64255801e1f9c28c818d0646152c66c423f891a060200cc4bf09f5003e11f834904aa003c3f385190a2606cc0da81b10b0632c43fb82e905ce208c31e832d1b4e12f43b58019117508fe00787fd047d095600785bf031a201c3ef8255001e16fc0c6849f0d1e4b3c3e9449f84aa003c24f8333104a1f443ec8816893f095400788250f9e1f643ee81991035095600785bf031a1f9c12a849f036606c465881b505d20cb430c80190cd200240068e2e893f146428987b884ab003c2df87e704aa127c16e8f44893f003c33485bf031a0ba419681b505ce51243c587c88927131c9f4400f801e4afc0c641b7897e)) (q (ReplayFast.packedGroup 6 0x12aa855c2ff05f20a4a289d0ab2891098e13190870b76144c24f92f0902f41d4082426383fe0cbc0ae902b045a2bd403e8263061609340578816a5b706a446b44ab89564b6a221c64508850a8e0e682a2a96b088c97b4b49891a2d227fac0830fde192c246937f20fa0602255c4ab07ee3fd2a25c0ab19d950de95d913c927b067c49e518d833e512a6ffd275159923a60cf819311d116ae33490430b5601dc2f08b10895712ac9ff4185830a10340694827904e2da2676d00902fe1234a5c44aba8a622fc2559437186f02ac64e8b11091a52e45a4cdff23f1133e0c989e28957064c8c694370d2252d425584cf07c23142267c691099e0f8462744cfa96a1cf464d84cf1692044437986450f5e1ec480286e70ee640745564b4987c22e1239ec2e524bd12ae93a8e3f038652342558c7f07c22d246598c368957133c25594bf0cce313c5908abf18ba2d7452c83b7017e102c0dd87b519da1cf2a5fc3e1168a32cc61a54bd93e2277c65989aaa31b278c34894b518d646343d7900507c22a8c3b98c3ea97702ac9d18b1092a70f844a954b99c7e125c08a87b90f2d52de02780d68b57410c03b8f190666132c0ae8e3f0f7206bc38a91e10b564bdaa5ac0830fde192c24690090302028c3c351579622327424c80ab02be42fc82d9157007a17948b4518da31a2c4a268c4cf09a152ce0dd85a31e4952be3598c24917f22fca5781a929663bb445b54b3832652bc4e8421583760852a58c5a517a552be96d943709d2327445f54ad83763c92a55c88527f527b64ca85a713d952a60ec82e4a42f179490b54a583b6094aa50c33d13e5526e07d934f814a02a4007524796ba1dcc53a46bf89da4d3c92386bf18f544d60cf893a947f28fc16d9134a92707fca3f8cdea923262c0dd8996a91b0c94a4490fb0f7151fe04193a4a873326c17252a58122036245fc8bf284a4a94a3f9439117e402aa3fc8bf28fb067c4a75475867e2032a39c19f0326239296dc1a925b5518e0c98ff38352212245fd2a5117e518c99f8ff30d92506a4d0c1931341518e95288bf234b4694a26423b867e08ea8d2c1931ff60fdc4f548bf917e4694a12c1a9116d21060d48840a34b067c8d292a5117e50e44a751a5917e402e0c989d093cb2214007484789da279442348bfa54a4694a2994631c0206a41f0900b07ee22fa805c3e109d233fc99f900b20220fdca1254659e3219a4192815d105e41d49fd546387ee46940c989eaa8bf1acc4b653518daa4afa8d2d1a526a2515e0d4887aa6a3469495293512872064c4d091a5a54a1a448d25451835220e28d2d2a5234a067c8299450a34b4a94a2981a9234a4b6ca1cc32528ad46960c991a513e6064c35589f10326265c3b994390f39516e10080baa34b4694952832328a650dca2bd011272550de0c99436a8a7067ca28c3e112b151360c9946ca53f169494f4c7d8b4e31f2a25c3e107ee255aa0dc35723aa0d6266fc3250106506c66f4cab85aa32aaa23c07300e22442a22c0a30ed5510e888816ca87b463c92f4d098b763422a1cc7ab017e27622cdc59b077950562b19184933316842d28998a6a3067c48d52178afa185a2cdc59b0615268e4ab89190bba25c24cec99d0bae268a891c6ad282908e616882388cff1ad433f45af8d7616ba65bc32f22450fe61fc9216996711ac65b4ca18682328234fc55f0d3d1af635e8cb2a12f4d4484b53a5a06207fc9d58323274932f657a8cbc99430444650454b82ba152a56cc33715b11a1e3608a0b0d0d50de1f089d88d0f0cb4a0981b1091e1a1c2db81b50c9e4082a12cb93189a2d0c3ea8c32a54b06ac952541d8326505e4dd83e11379504e19681b10d1124ce49c83ed12654ffe1f08bb0a54b2ec41f08ba297434a945d083e1175d4a961f683f71739403e276881a8b5f168495241c1865216bc9ff823103820804101900ea81f0cb43198686965703cc5954311862242c29ffc5af045d3fde1898ff6a7f3063406c42778cca18ac167825901ea09da808c4e91ec640429f9c19313894fa627486691e7a132c82183c9221240529efc3c925ed2b0e0c989ba957b06a445248c3957a16845614875917e21d42ec88c2a7af17645d7426383fe098a86ed0dd0be9200e424880310f53cb60fb8f2c8e3341dc38c822c9047154c4114e9983fe076474c91caa79f177c008528598962c7c2ee8c7a974f2e9c5848099134143a69cd85828457437c11550dd840643a2340cb210d722c7a131c1d704c64d5418544e789ce1a6c23245b38d0216cc942426384c6076486e53bd8136260a9d2ccb504554e7629693d6a7370de42ac8460a4d3139c9345399876a14c48595393a67e4e0617283508b1714442c553758a221434a235123a1f6498a7dfd12308653d267908f4903d63e127aacf551f2e07ac7964e998cda16d457a46af8d5e309a6c1cd831bb63a647df537189d2057c0c0876b00ca11329b6c1ff06464b1c82346f98a1a1be283ac16120e949f693e822e9d33052474c5253881e494a5d3c09b012e27625d2cba50d5e2e9a35ed36d0d7e1af463c5351a6a21afc35b86bd18f94db65e886b917ad4d469a886af0d662f4a9a8cbd50d722f6a9a7cbd90d662f429a5c4530c8d16b610185ac8acb15942ac83b4a69307347a45345898e1902925d24b13e1114e2299160a6872fb44298b32910b) (ReplayFast.packedGroup 6 0x177439f46558376283a329c15f2412191c8518cdd0b250b4636086530d0d04ae50586c10d4604ac32a86b284730b4411c8bae982f02e47f84c1183763c9a605c3e31889301e19e9408980743a42c44baf8e8642c25d2c4b325d52e864038fa696fb50145264b75a10648eca0a86a895fb175c64a443d8b4e32521eec43d07b92be625e86d109fd2bde2598c9495874a5c84d8a190d96157c8d3899b0cbd1a163cc842b0d0908760fe821c88a7203c22992e49397137c4e54a9da6fa1dca54bc31f09ae448a514c4d52671272e2ee809d0fd5111e35386a5234e157c9bb865f088e4d3236ec6dd1946427244ec4b90865147e28f9260836b18bc0da4381913a0e024e0c32b191203e44d7c7b902e51da6363889a8e531da439449a7a77e4db20c2d0110309234e28f86a8870b096c14b4299870a0a64a1648b985d2435c173489d8706227245ac1ff19e122762b0906704a5078e0f1905a8e07498c38145af896616ba316c62d0c8d210623183e12849118e1f081ab1746064c35b84630d5e0f8445f8a1d13a213ac41f9161193a4dfc67b92450bd222d241dc83b04111ade45c8a1d0d6e1abc1f08ca310811ade1f088b90d6e06ac0d4889c8d6f22fc45c8a1d1a7a1abc1f089c109d633fc35b48b988c61abc45f89c109d62874a219161193a4dfc67b81290fba03940d586af07c222fc5d188b582be19ac192864b0616082491994be916334d496f94bf07792206088810f135d118e357866b143a118c90488810656512403194b891031abc2318a1d194606a40d584eb07c222fc27688b51882220444e88b9196633fc45848b588c61abc50e88bf07c2328c24b8c190d6f30ac5d78b3a88c70f8423181ab15851a8e3608a0b282614343514463943a118c16f925e88c7287435783e1117e06ac0c98841139a269c4dd8a4b1ff626044e989cf1966272ca0f9489132201ac2d18463225a068a359c6510a3e06d4a0746a38bc61a8a357caf90d6e1abc0d58ba08d5f1abc35b83e1117e1acc60c947d07c252bc1f08a29111f326c67746b393821abc1f081a928fa1acc45b481f898618d475f46b38996410c95d84971c7e512c03b9465044648c438a92f68d5f1adc0d58ba103520f8435b86af09a622fc359881f11a62a7457b888f116a2a5a447c88f0de634fc08886450f6222043738c9b203a22c245acff5116a1bcc1f68b7495ef34f460d8b791fea0d046018a99259a40cc2314a9d982e2df43798d3f022219143d88b390dce326c80e8c1091a7067c4a683ed1291207e1f0881f11a62a5e1f68c0a91a7207c1f086b70d6651f40d488b709da50dca2588b51a160fb457b48b58f5e401423183ed152d207e45f83e10d6e1acca3e81a90d5e13b460b8c27116a12b424b94371c7e512c6038c11153a2bf465980bf16721ebc16f88d3200a207a359c3e10d6e51cc276913c8d5f1acc3574a29967634fc5bf44438de6044422146b795f228a450e83e10d6e30ec5d247318e6232825d2c6ab20a62e9261dcb43204528a65148a1d07c206ac5d18b438d9e4eda514c1ab07c228a46164af987c230b2514ca1d16860f8445f8c191746287445f83e10352134c4e088b724ea326c61b8b7f0de6044432287b10e6a1b9c80e8af9195628a25a1c3e116862cec0d4819307c234fc4e888b716fe0f8424b8c2b175f32cc6094b43917e306250ec3e128f927061f0900a8f274afc3c948fda8be25d2316c65f2146177c920864702be19ac30e862311fa0c2c1048cdd0c59254e0e68ec8842706ec10948d3865628743dc8f4502e61234804487f8222191480e44979c7e125c05185191a9e06bc17b87b90bc24b521f0c4f307c1211e10292a4830b0cbc04190df0309098e197815f03fe098a41fc32f0106530a2f3c4eb0156179c46991e7057a094a41ec32928910f860d583e08c5b33dc8f344ab89d6459490443f98222319a1fbc2df1e850f860d4883d0c5a4ffc25588bf107e514c7fd83f909d61e4c9bf92090cd628dc05183e10bd2192ca5c942f107648c21f0c4eb19fe3fec1f083f718662d0c6598c4c907f12ac45f819f12a63fec1f08c3a907b50748d284aa8917122c1db8bae90771e0ca5f47c38222043c41e479389d64dfc8b0920902be19ac1938cfd10761e0c661462d8c5a1e4c45284ab226a064c194808302da1f744e247938c5a064c25588bf226a0cbc3c98d3d10fe20fc2758ca30f86229c65988a08f270cbc25588bf0106507c95d816d0fba26944e089bf1966271a316c193095619ac45f84ed0c5a487c423918d02ba326c960942308fe47cc42484eb22c24dfc67b914b285e1e4c2f4864b043e39e493ed43b10c147ce191947f1fea020c92f864b050e49f48f9850d03be3d244c548478c5a0c8c0c9866b231a0574a5e884709d648248b0937f025203949958e60a97b4b047fa94bca31b18b48c6521fa4ea12ac3168193298a532c90f484787ee211aa65c4ab258222fc041864b0fba52f64f1941f297953160cf8839095618b4a6294c9a4124584a63c0a30bc153160c9819f07ee23b2a61d161241200a40b654c18c8e46ee8dd90a2a97f4ebc6574c3b87ee30eaa21c083065e4584a0f944299d7482c37086df19d552e62f091608b27157c2c952f1840a435a0c2c7ef02da123407c8f450309437e041832f0ff205b471f849101f2437ca2444ab8356))) (q (q (ReplayFast.packedGroup 6 0x22fc35787930d0221021f0c3e115bd18960e089070c4a1724566490783821adc56686af11f7067c3eb891a8d6f0704a2b4625838206ac57541c18c4a07044838a6b11f622fc35b8a250f271b143c946b796721ae435b4b3987c22ce247dc1c1120e23ec24488fc94e7145c9e94a6b8c4a241c0e08ffb11f924ce9238b3a8c4b070431288fd833e249a312c8fb11fa241a06ac49714e603ec0bf92fd01a9099e3128266921701c40378a6a920f07040d58b2e91f707040d4888a907f0c7453a4837a222478c9bd47f199b616b69ad817e8513070c658423ba172483465741c1847606ac14485ad03821fc42e488368d1713ac9a0868b195d20de41f88368fe316b40c291348383404445f81c1106d16b625585ad064249d490480a309d64dfc8b087f10fba49149ca45ad895644d46519209014613ac9bf85ac906f067c3a6c95907da25b235fc19f126512aea22920885130a2411d84ab264206a4364819f10620fb441b468ba6c6467a255c32109d619ac0af92091d7e45849bf84ab27ea20bc0944289847613ac0af882d241245849bf84ab065615dc9fa8da7117e04a2121c5dd27ad08ee0d5819f0d161afc11d8d37175508ee73c89750d5e1afc73c84ed048651ec144927512b2177405f87b30e4e244411d947b09da23ec4814243864213b41218cbe8547191449542438d5e0c8493a89590bba02fc3d9872705460c8493a8345256a021c0fd80d9012a090c3a68904854702fc3d8873506a20b247a18fa7121623cc15189069f4f177405f87b30e4e241411dc23b12553d0e274925b0302028c12a4e798d7e23f624486ae8d7f1abc3eb893a8d17067c0d58e790d7e0c8435586af1e861a2c82988fc9e8706a491c46bf8356067c73c86bf0356067c8078e789dcb176c5da4e799cf22af275fcd43117d39e6190815f09da210496d945119363fe42bb84c923f205cc6a1942308fe4dfc69e84991cf2197475f85dd03523b947118fe49dcb48cca1e4ebf8352230273cc2df2862085a711c645112d350e26491f91ffa05ca69bc32d21b12eae35584ed2642206a144d0270b8e0a24a4044a38946350a5b1cb63267e2eaa59ec7dd02dd28961f08b3c943b029c9e245ada99217a4275937f22c24914904832b1936509c3f8915c83830ca495a8201010e34242d68cf509d60704327907b24ba34dc7a283a114491afe35586bf065a1a2c50e4dd5a66221026a3d17b18a134de83d825508ca105c7a24a1d943a424c3574653a75e194a41dd0f919e91fc6335815f10c620ec18542af8cd6057c15782b7069e0c2c3c18cae8e67057c33590a30c8e48243f891608dcb096419f86e50e6534d635592411035342e04280d898cf0d0c96446118d92266a0e2c1c527de4c5493886109883070c78e49cb83fa272a608c04b1b4103de429862b01ee40fa600c31703fa1d2c0dd85a3255d2ebe8b8850d2081282e0f88e228cef0c643328676935329cc92d4993a10a0d8c6004487890e1d124c3d3b1156d21fe6e981411d251fc63c1940a8c7f00dc840806c8c5b264c4c389a886ab013c007422f8a6a18fc2e84219843218b411783548f170b4494594008d83157c008462d84320d545d786cf257d0d565e5835514150a2614481ce845f171c043822f204e1b8c81845ab8a1a40dc6a34355a5760862168c4d710fd0866168869104310b461aa8bca82571b0409582d086ab0d543f88c410c5a16ac8a28a0b0ee2315c34793e90cba4f1c631847f0f1611ac7de45ab8b560d52316c7f118820d5410c8c1118ea0b4619690a305a2178c3164c4186aa1fc410c86ab0d82067463a85ab12d22e348088c9b18c64e5c62b45ab833a08642d58968982308643f8812b18e9302e806823a8d0f0c540fe8686911f02949a34885910a1e32394c72920390d561aa8bca8fe308643488bcb14160ba493284cb156a2d4c47a8a4c8e6f1e3463346959c7e302c0bf43558322279a10cc21918d90c6e5038259141d086662083270636223c525821906a23bb458892750cba52ec1aa8a4d18ea4f1c62285d71f2a3e8c81b8247038e3d4c0f58f2a86ab48bc8b587f0843331045258327198608641ab86ab18ea293455a8b19171a311411d900d017d086639b8c41111e292c18d832704b64cfc16f881f06aa1aac34a8ab518ea086458c488f96da310418d8489111d1cde18d8c41064e19a40ae8f1920861cdc9c2827d239d1cde620832706a11cae395814d026e3652395cdd5026a3b9234ac48905be096c9ca93c102061f6c00386f4898f0b7c12d94410b06141c2ac8d3686371cac62084c720a21aac19383510592292c64e8eed16221334084831b18ea4f1c5c683410d2a1edc39b82a704b22d4a18dc4c7162202ac18d8e3f181704543c680d8898f131c55a472b9882302c18d44c798820c6c26383270e56292c05c8b53198630445264c0b89122db2295c3272701086661c852b0f5e1c7460f821907c6255218dcc0b183d086618d821899ff102c2214cc399864c7458e4cfd960a073451a4cf1963a2e440e68a50998717649f64c41979631045054ca1840e40f24c3c1bb130d319e1e883bb001d2df65be8b5298830ccc2778bae98770c2c12382c6975f2ebc60f4c278b864d1260dc2d3180d2ebe6058c6c941706744b4473fa3320b1a265c33309961caa359c1e1058d1a8e05580da8d0f) (ReplayFast.packedGroup 6 0x43ec69a905d042e025443d83451b4e4b743d9872707fe449443643ff9e360ffa69ac4f310812f6e2798ff910812dae4d3922290b30ccc78c90430cd24feca3294b510b125de4d388a4925b06a44bb489981de2dac44c8463125925de0778d351c6a2f6c23189769c6b03bc4d389749c47021c8234e0b8bae25626f7c669295537564248d17118d36b623188d4991f323c4524d17864a345a574c64513692b8657485d715c103564d480d49b4f177443a48a981de13cc05681ab115120de264904b106e47e26a1c0ef12e934d607788d69447038c08249a789e63752077c0ef09e621040d5819f032606a449d89c5167a2292077c4f301de518c2798841033e06a441c92090992406c8b048e983fe269a077c8410912067c077874c88c713cc23140ef9ff61b240778611283503be36484f301de02b44748a2306b1200e5d3880299ff06cc1e84cf583f60942151c2a312cd336e71188d68ccf00c409243158cce199463f4279862a06ec16d8278998313bc5b94c9f85ee0b0a5d4c1cd1e212cae5718b2a927b24f45ec4ae381e203d449a4a8187da067c056896c91fb021c2e3833120550b360558694815b0b3447e8841032606ac0cf80ad09121f5c4d240ad908213b45b988dd015a066247ec841059a070439b80af191e23f2166c84119820b3459e8ffb03564fca166c2cd063232cc4208435032606ac6608489138a21047fc8489010a12b464780d515022ef45718ba9068a02fc2ee87af0f664014393867b0b3e44949078c9e81ab05bc04280d499830b340cf8cb3198225841ae8840998325641f38944938f064c0d589c6859b067c4208cc109120b32660c1ab17ae067c0d58841266224ea647c0ab1a1502b60568087274930de0428d0b005e0372617c86306a1267e053817f117f00c406d4715917e1c544cf44f189e23f9a5efcae107da2ba25dac2431dc92b2e9438aed067e2daa4cec50d0a1e448239bc5c119ea22d40439236854b096415245138c8a144a260c4c10e6d03de18b80f68d0b34d435e44c78642131a221c4d70885130e26186848fef12c43fb493d886a209a35cc6b921311f6e19f87da91f70c9475f48f5a84645ca45ac83b211922861928d42911b058445a46b78d6e2b2a0ccc2690331099e07482668b6719a42d94277863209da43cd37124b521960b0927890b305848f0484f85fa2f7a416c5a529591f2e17c82508e2b22fc4ce46c59c163e1a35fd49101ee277a318c5a7296117962d18c2e8a970b5c47a448386122722239d07f198111b636f8732859b51ec4b942a5859a0a92234c8750bba175c43c42a3854625d21f0c80d15590a46234829083632ed41f68bd4815f02b40d88841105a326c1348199284213b42a5871508da133427580af042e34f40d58f67035222a44468cff114106c64208269033202b427683e10fae28dc7768b1101561afc34a865d0362179431888df090611cc9358fe90d8a06ac4138bb48d7f02b43eb81ab0d7d179632e88fb0356209c49e44d19a061672056c2690332369c0568eed186e09a40cc80ad1b4e3bb493a8b11015628dc67b84d101b6452495285e5033e25d44b3835d1256110c20589608bcb0d74a114513a37a1bca056c2690332369c190851309d648248b087cb015a47ac75f854b0bd205b493a8d328a27369c1348199064213b48f58c9b1d7e4eec69e85130d224004a11847f19b606a442085770992001c05785e523f22024647828709a650ec2ea8865109e1e2c42c4513a3d6369c1908ebf04d206649dd8c9b09da508c23f85130daa38d46f781a91082050409a85771d523c0401e82871b5a2182289cc9b06423afc276847f284609a40cc93bb0cd23c6482180f91012144c0948d33007a2eac0e381a924f9369ea318463289932fe0348cbe99b70b7c66d83528947129425143ff87fe21ba550c59f003a0aaa461c8c3154134de21282aa99b7400436c44d3806e4eb21ddc16325e101ee21584d280d3081405283bb00f601a265fc35501b60374054878c984f4e2c02b4c0ba5ae036a5d5c50d0a1e309a59cd0c128192b7e087884894d73da46de81f91ef51c5626485d30e29134e846842d0529134626984d0944b41c48dc49db879e03624d0c48f25d1254e7cb8f2d1b95241e6e594031f2d23ee276847f28463fa246fd217036643148ef45e58bca52922f3c03300a106c605581b10bce1b62319c54511be094a0d8c32d0b7a4e44319862f093e2d6c12986130aba06c246fc24d207240dc2b08d028d8b395c1eb8fd488db3d8c29091e520f506660cc86b7038211b2267c5e902d911b623681930d5e1b140cf88fa88db1b1419091b10d8a11b40cf8193086a13b448386ab247e0d4c97984cf2796049c0e8947108fe254c46f490790821b140cf819311f723eca3146c58356064c276942107c2505a0a3c1471b1d133e362877088c71224231419983320704267419983260662470c34518161f1a45fc8bf0bba176c4f748bf91c2276a0ccc8bf03320704483848928d9241e0e08ff291f7122447748e18bb2275a3edc1fd26251e4e06e922d01b11bd62fa85570c31069606c92b301b906660e086f50fb606644f187db034a06643c988ee8fb72f0c47087938fae22fa37ac1c128411ade0e089a08d031bd43ed46258b3243421f0c7d716e507060e081ab0c4a1adc56688fb07c2)) (q (ReplayFast.packedGroup 6 0x301629885370c312fde1948e2e97e72b940e68b6497df0c4c9754bdfa4ba52025edc3b106d52f66271910509f50cce7288333239e410a5e9c09512bb136c10e40ad815a25725b6c0ad16d92f3e0569326979b02b4661431b815a0c6a5e5c0ad19f92f260568cf0843302b410c4807815a201a200c0ad080109b6056826c94bb02b452e4bc5815a3082165c0ad05952efe0569144977b02b49324bb7815a346a449c0ad112521de056887694cb02b45324b1b815a2c6a201c0ad0805232e05688ca976702b46024bad815a307a459c0ad116510260568408880f02b42034475815a11d256bc0ad15ad24a60568928964f02b45934b7b815a2dea5b7c0ad16dd2d960568b64971f02b45c74b91815a2e42462c0ad11892e860568c0e970f02b45c34b9f815a2eda586c0ad16192e660568c58955f02b45574b8d815a2fba4b1c0ad12c52e0e0568bbe96fb02b46314b6b815a3182475c0ad11d52d8e0568bcc96af02b45cf4b55815a2e625a9c0ad179129c60568a70966f02b459b4887815a221a5a5c0ad16952d3e0568b4e965b02b45964b41815a2d52597c0ad16ad21ae056886a94f702b453d4ab7815a2ada552c0ad15492a6e0568a9a950702b45414ab3815a2aca555c0ad1555291e0568a46940f02b45034a03815a280a4fbc0ad13ed283e0568a0e942702b45094a4f815a293a49bc0ad126d25ae056896a928702b44a1494b815a252a492c0ad124929460568a50948302b45204901815a2402515c0ad14552176056885c963b02b46234b19815a310a4aac0ad12a92c5e0568c30960f02b45c14a35815a28d245ec0ad11792bee0568afa922f02b448b4b05815a2c5a573c0ad16092b960568ae695c302b460e4ad1815a315255ec0ad18d92ae60568b40956b02b462249e9815a27a2540c0ad179d29fe0568c70949b02b46114a05815a31da467c0ad119d279e0568b1c938f02b455c49bf815a2fda455c0ad11551fe67508e7b03d639ba119c00704661fe24decfb703d63d5a265cb2f09962d724d4cd1d03ee32424c6c98d076925261f983e91291269e0ce818726b226ec1f189c2934b24e40c888ec9277067441c48f392760674479493b92760644477498fa1de261a4c6c47d24ad261e4528977832221224b4c6d7253a1b52496c4e30a023d4427f48fd8336229247dc93b11e7061c4e248f197ae06440ce88f091c311ec58348cd8a5a4daa039d29719ad01c6336866f002101be03788f300e623e2037c06f00e227d2454c0ad12d11cee25f8c888dd3073470281671ced0f76259866509b2056c1db80bf0f5e1ecc3da873b0dd21c341ee475993e2274447189de878712dc03a87730b4e0edc3d287590785229e01d920c91330f8c5a243dd89ae319c2ee809d07b922560568a71156e214c5554889815a261a441c0ad188e501c5a0487b9dfa05e4729405380a626323ffd2cd0f6e1bb43ff486d815a201c31d8f7280c30184047485f815a29c455b8811155518b6056862c90b302b45be4841815a2fca063c0c71c7120de8b787128f8f02b45d0474d815a43aa36ec0ad17191abe4dd83e51379195632a86af0d761ac463d46af97a21ab45ec465598f231fc35a8bd68a5702b45078a51153a28aa279c0ad149913c60568ab489db02b44f344cb8d762d62256c0ad16a5118e0568b8307ca2dea1ffc0ad0db9085e056821687cf02b458c4291815a4f22121c5a30b4229fa10bc65514f507060568c56836302b446641ab8d9a28120d4c0ad1795067e0568c48833302b45d64193815a31ca077cc75015b06ac05640af812a0872056c19f042e02bc0c9819928a2513477684f301de02b44b340ef81562c4433880ef09da1b540e7835705f24a3c1268563211d0666a26945101de1abc0cc8d4307fe1d3441d891b09e6259c4888959267e177449588e11209064e49d80af842e03bc27981b107ce118c35781a91ff202bc44580ef0d5e13248fc80ed0352064c23184f3038223ec69e8291048634fc6ea889687db00f485f43e781de1abc0d481b1191e06c410b84f32842210404287d700d23fe40b780ed032626944c78c371a9e26fc429862b0f461cb413c897c836303bc0cc81b108c61abc0d481c1106e118c1ae88c107ce22b2121c46301de4b6a0e0c46328c506c610b84f327e6070455e88410362090c05680d517761f541f68ad1267e2b921f6c8530faa1e743d580bf16c5090e0d88abd27e6066410b8bdf01de13cc42080b909da19c436d816f010a070418c84ad068a090c3e387af200a19ec2cf84f1241e16a40c041b189e62af442093f3017a070410b80ef036222a45e389a9267e2ef43ea8898854b177415242178352085a166c24315c1085e10b83ed12e6085c27982cd042e24ec1f6c3ed1b5a0fb427988a7108202b44e38bc51352174c3b543ed89e625dc166d47b1081085e496821712e624b410b83ed1072132c41c84f3108223f4057832706a20b94a2684f3059a2102265c4cb033214aa265d44d267e259c1ffc4f3150225621f6c92d1276085e10b8dad042e2f4c1f68bb2842f13cc4d3897716d623ec69e821717b602bc1ff88891a7e22521ffc4f3112e34fc1f68882842f269c47d904301de13cc2768f3317b602bc265821727761abc03f8d170bc2519423f817f048a50ec69d885e842f13cc5ed80af134e0ccc82180ef10b2) (q (ReplayFast.packedGroup 6 0x21923e2d2970f8a219643588868f8b4a5c58484bb0f8a1b2c94b8b2310ca2c4c30f886890cb1f1494b932910ca1aac3568b9516160f8c580486590ca102c23584430f8a4ca494b8b2115b632cc6ff486987d22bca3e2c7c510ee4a5c4348af290ef13948984869a52e0fa458447c58f8a219694b8b0e8f8b21943e2929710ed21963e288691126228499f841d252e17dc965901110ca195445182d305b22b12451d46f11462b7456987ff14c1228e45187d5159e2b1c3ff8a5e91472c9458587ff14cd219680884bf09ca19a499893fb1bde410c9ef886491434a5c58a914f0d6a067448a92cb14c622843ff8b0291430b4c16c8ad5215e2b22449c86909564a5c589486990d2221e94b8b0890d321a43e29161241213949bf8435252e21aca63907d02de21de0ce891a90d70f8c57f48699662028c94b8b230bae1e2c94b880515b52176598880989ca531c0c047f18816110a223c4bd0d86111c3ec47c5a52e2baa3e0cab7043221aa359c4e10da6198a33ec4f1037612b2325c4ed0bcb026c454414b8a1a4e9a0a4d0b7198a33320a3c149028e054c0a58d6e8293362c76f81491cbd16b64f589f10b422742290c8c30a4216942f2452198fa30a2266c9090b462542238c9991322168c4e9446393da273a1fcc90f253e25321f6c01d0b3e3502167c10f022226ca060c161269e0bec1a8801d0b3e0c1417d80c1275608b47199355006e0b3c1438c82859f00742cf830505f643e411640c182c6057c059801d0b3e0bec0ae9461059e1e4498c80c1003a167c6a08868859f05740af88a2851f000c9aa8263860a0bec00e859f045a4dca11fc30300020a3a0d1c5a30345046e16782590c5619f204dc09b09d2060408b925b1e8a046c3e081b0833f3a140a08dc2823702f404d84e926fe014408d416d96362b5c3ea86b68237026c08d8ffd1ab1046e04d80bd0236228492d910b0c95046e04d84e9030249ec6ac409b84c6046c0b68d3d0f82026c0cf889310ee22f432285dd28021e2c3d888c50e6a326c1fc8886833f026c131816d1a7a046c1f68cf71a02133408487c120a61aac11f819f08e22b5a11fc09b04c605b469e811b07da33dc68084cd02121f0458386451a7e1bcc55c87b119361b9c80e8b16833f414c355809b047e046c0b68d3d0f82177450f8a7b1a7e1e2c5388c9b0d6505f60e683e681370fb4131816d023633dc680817d091a47e43e084eb119e279c0cf809b20921fc40678d6687db098c08d816d1a7a1f040bf818122c21234824910d0b5a00e41f685211722044423145218f82098c11f83ed20a61aac08d8521160e2b5c50f8a7a8a4314840b68d3d02220fb40c084cd047e1f043228d3f0de61ec4373901d0d66326c55c8a1f14e11ace5558a1f162d14860b68d3d02220604266916104c61f044f384718c8a34fc37986b70f62326c373901d1619118e5e48a51008e361a1f6d161023605b43e08325112643641f6423f82da098c08d87c1064a08fc23191610b5a0a4432e88b288c70c9408d823f00fa05b469e82630f82118c3e980371846498c65b8c21118a087c235913900a2217423f943a88c70c9408d823f00fa05b47fc82630f824024904848d23f21fc482986ab08c60fb41488c4287db098c08d816d1a7a1f0445e887708e2233c2ee8c9b0d65098e08d832504c607fc11f807d18422024931852107d9101632e8dd884c7046c1928263047f05cc11f848d26fd098e08d816d1a7a1f041318405193603e440487c5025233dc2698c370baa224c46786b38f162312238c893110e34fc4674405a4be046c1724263823605b48fc8cd9099234ca08dc16d0f820c9408d817f19b20604246904900ba10145a186b304c644fc29093bb08fe308407c81c3048a201c31d8d1908e23e2a359c16d0236060424690490f8206c43598089175a0f9455a48b39b9204d476d46b38f8205b408d9161064a0d5c35580ef036213c41f38a1f1569101608d916102da1f0419284051ff21acc1ab86ab116629fc58c8b051566287c46548b3823606048b087c10d662f3c2028ff9099a05fc04a816d0d5622cc467886b205a21da459c7c1080a3fe445983f1154922ce35587c102364584077811b02fe060435991610f822f3c2668095205a0f9a359c4051ff2046c0bf8181091a412402e8cd902da1f04192913f0a424eec61080f9048a070c23f88f51861101608d816d0f820604192817f091a348c8248ae1119622cc1f188bc82370c940ae811b080a402424684992092178402f8c2f0615101608a811b22ee1f0487184050d66192c9319147169121fe43f814d028635ea5a4c47f11ea332c16f88070c7637ac0a08ea68d67046c20283250fa605cc2489111183a17a20b6c16d16921acc0bf4b498d662d248044bcb97962c1a359cff50156029c623416d864a1acc0b68173091a402401481808d6738fca2587b9010601dc2f094b918420984104851b0a2a19643594c47a91a1224192823f0f7201dc6108209188b143c1b6423f82da05cc83e823e88c7118c4494c378ed617842068c3709d61f04148848d20921f4c621c65d1ad930de8048787030130c6a1d84f2984702f403e8d4523f13086192815d184240240c080e50f0e0c2c24891f898430c94246849920ea47e2570c089222e2c641f28ae0983f02fc55a4c1d80c65122607c3e30331) (ReplayFast.packedGroup 6 0x7f440691d1124a1c8c8028c6f0ced09a604d82690c0e22a2329c5f70ce21faa17ac6ab0bee1ae417a94c08c0f082c51b84ad0642181c35582f50ca6191a303cab5146e482404a84f30e961e743d287210e3e1e241f3823d8b46176c11e86071a51269607881689333041c1748e9093230b745e8497b92f63f1c3008fc292f717ec2fe8fc083ef07dc6b48e3703d238b20fbc1f71aca07ac6b141f783ee282a0f8c1f11ebe07a479a41f183ee07c478a45978b2e0f424aac66b0caa006a33fc2dd033a0c4c4aa867f12d5239692581912185231646288e5033a26ea458c9a7134a4d9c1f188e5032224c2166c8b1059a2f52484cdb9121225ec6ca81391bd125ee09a814f1d7a07a40fb8ec91dee257e298850692131c540c888b11211254621992131015253624792068ff31fe40a28143137a3cba3fcc7f902a239b24a3c2e9128d232e4658a16928f28fc85b438586520e124a0c29704b60b9a49fc42d214924f689d861f06d51ff63fe8fb292434534813491b886e10e4783491585ba23ea484c9091271243e4d28909833a061c4e148cf919e111a16ac2dd05aa2da2462c1911189236e440810d1399233e0ce82a291970b741698a10918b061c49844dd981a2ddc3228c1486870d0c26e809d02f61774954453b8a76202a461cb090bae2c8a0c5c9671786062c4f148bd8f1e476c72548b1859a2ed4576486b9e8a47b226cd2ef06ce1c3c74744afa292036a245c18709162af44b68c65097e187c683448b831e23440c88187184a22c455e848b0d961aac435896d253a4b2c26c843502ee31ec55d8347153a1dcc5c9879d25123342245c6ab09b2056c49c8b5319364b2c5dc8a85081612bc43586650ee6122c3ce48b183224c845e8420389c607fc10192f524c102be05784d7832227aa13bcb5901ea257a057c8d1157a02bc46d896c815f2af40578435069225b462d849719362e4c13b8b5918f6195469f42778fba4824051866b09ca12fc0b788b0815f2af442e80af08d62e4c56c84e5252e31ec4b68b1f097e4b2c651937f157631e44e081fd096209dc5ac40af89ae25b455e9297163e4b2c55d868f0692236c5988c4b0caa02ba451c40f082e0412450c6d106a5224e25e897a910f0cac936873b24121f4c8b0486b957a4aac5e848558432064a392c6a3043217dc355886910aa2c745c786bd0c8e190c10c8a37257e48248b08b1b156e0254084833f23a21c9439a8cab149d21a6355821913361af242ac6a30fff1aac32382f50bee28dc8dd42f58cca13ac35586a70baa19ac10c817702be17dc85086bd0c961b7451b92bf24b6056418f83e709e202543c181fd067e0bd412b825906160c8425646a384321a8c3ff86ad03251ffe10c86b914091a8e3ff8b1122921a8a417ca71138e2abc69f8a7a8d471a8c3ff4827962202ac10c81cf8daa073c5f383568fff17dc10c87eb8daa17dc5e693e48f6f271c540833717211ece10c86d526411e2e7cf86011f2d0e7e84b86db1f490e5e3dc80dc872b17646a3439387260e547bc839f1ef50e561ca83971f09111e413893d178d0bae1f483f31739087642083151736210442e8b7105a60874420929709ca057c2fb844710821f1419c821d241202545fe8be90d760c4c2ed90b10e861c848928a9125960bb210ec78b043a2ffc35a87b316e20b4c5f88c0705d64faa3d9c7b30e8f045c80a45eb8f5602fc5f442ed833a251210ec8410f8a1e2c19c87b3252e17dc08a8b3115de025410e8beb05da2a5489287270e8e0f8c5f08b950d560c440ce82d9128e42bc59a42ed8f161ecc08a85f710824a5c577821d2596215210ec8411662025471f933f0f8a0c5435a821d17c6135c9509189205a1edc1768a8b0dda42c40c68940843b1ad400d8841166202543e285eb09b60f8c3db821d23121bb40fd82ed21621fac417819d0ffd20be99f92cb092e4cc48578a8d15262a3c6598a688fff244441e82d912411fae544819d259624fa3d9d49910811e2e420831517351d6e28089b709f5196e64e848d0fdd11565de87fe866f168c18e833705a64baa220c4550cb6129a18acb3101461dac18a43d395520f8c54f43158bee2b0c598809529324ca404d87c5252e057c2fb80b910d221dc4358b950fd21aac233831507a6021c1f0c3af01b90f4e1a2844107a6258461a83e118b91106220896687a74a843d787b3200a1c9c78d8abf07a6214c53a43d3a5421ecc3938f1b0bb20f4c4fd444198d230f44068ab087a7135c3c5902d0fd629f455481fb05be440c41781cb19250c5618a81090bee31fc6358d4718a225d462f84b709aa056420580f319662d7c4438ac10e961e743ad8a2907a61102443c08701ba49d42068e8690d7026c43592bf0d56221c4508c50910f1764449888725420f8c3d78c2b182640144298b3b24ea1e2c5bf4893987a0f8c60c486b9146224c61e486996620254994809b0f8a21a45ca92bf10d6228e4438893912622861f18c2c91270d141f18c2b129e2a7c356880c910f313c6288959152e3022434c86910d72fc41f48c3c90d31aac59880a72652026c3e2886b189e31444ac84d725420c7c3d79123200a30243a58869155121ae3558b31014e0254994809b0f8a0fa45fe8bff128a0d1440683e315222f74434c08710cb015c06e47c5a52e1f1443b886916111f163e28b95252e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28481c906b206e48bc1ae8639075e107c4fd8a0914b2294c48285a30ca5107e33085b10cbe18047c28f93083e3a0a32fcb5903762aea303d27506a20c8c0e18327061a1aac2ea86070cbe1b4c36586770d5248bc33046a986a20c9c191865f0da64a5c92f83f98d52118c0c383f88d534f9c55f85a5185519de33b867f8cfe1aa44fe8a308d53168c2d089f48cff30944fc85a714a919de94b8677184a295c52a8af7131119de94b925f0cee19fc351c98107c6260a33fd3170f5e401433f91f1191623e233fca3107c628ea33bca3307c628f2330cf6f1e4a07d47c7465f86a20c8c93a82f70582092c0e1925f01b613cc32f867d0141197e9c68b6c8cb7091c8eb465381e23382303c60b0b9d170e0cc89e88b632ab40dd8b4c8b23164487385f48ab7156c85e45af8cd2255222ac8d108aa2292275cb2b15c6247a26ac0f101ea258213bcb5901e209da243c19d11f911b65fe86b117fd115635a88d68833069c86143458c76041c1ed92b91d290cf619e83451d7604f46d04345827e054c6c2433d9d7a3cbc09d8da485eb11dc3a782bb25790b4e5968b63173e1f545b242af855e2b941a28a80855f0cf419c89e682db05b4586426981e62d2a11ec219036108ee0cd864a8473170c2d8419983f609a410c8199241208ea0ccc1fb04d20b4c57281990bb608e454182190bee02541578b83047a135484b902d15010abe0fd826905a62b9411c8a83055e215410c85f70d7a404499f893728ea2d9211ed16105a607ec0cc82af047a24dc3eb82f4847b0b4c0fd819917061354084809504d22b9411c8a830bee0f8c5ab823d0d5621a4392864716ca190c19f835d23a21ca45cf423d812a07ec13482d315ca215411c8a830e961e743d287210e3e1e2411e8a1285a7067445482af10aa1f5c64d82d3096212cc5d042d3855e21542fb82390d76115419c841905a60cdc5bd83e3160d0b4e1898219122229ec3eb8bc515360b4c5d2441990aa1aec157823904d207ec10c85f7083224443eb94c9178a173c2364419883221542d186bb043207ec2fb86e104d208e45d787cc88db1b6c5e78c1688ab09a41f3439f833a22a2157c41903f608e410c85f7055e0e7a188c33903fa121c18842af855e2cf420cc1fb04d2086411d42af83f608e410c85f7178a173c15786db212e3e7a157c23903f608642fb8bc50b9e0abc1cfc33508d90abe15787dd1d090abe90480a309d64dfc10c80ed033e03446a786df0d7a1f1a11dc5f7047508e60fd82190bee08e4134823b979e02e41cf423989562154134823904760abc5db81fb177a106435d831325d616840ce894a855f08ec11c826910aa07ec10c815f0bee0abc2d784550652096c67545af943a45841978083022a4c2a22ac19d08a912ae3ee901688ab1aec1898419122e252c49283390b420b6497542af83f608642fb86e1047208642fb86f904d245c211dc1fb04722d5c0fd8c0e847307ec10c85f70d7a07ec134823915ca06642ed82190bee08ec36d93e48477021c06c80a3047207ec134876b22c2029c05194c7010e08ec5c1916103323fe449b8ae516ca438409487dd01ca039c157837116aa03741ae829d14263d9c9a442af9c12059c73f4239833a021c06c80a3012a09a47fc88550d760c4c48b84551202458408485e1047224a2134c26909e228dc15788550cb6067422ac67f12010abe13481fb043217dc51b9097015621545408a830cb607fc49b82af16ca1a8c0cc93d10f5e40144398b57010e52dc9d042af83f609a45418ca917063c5c0ff8d110ac6215410c85f7146e425c0af8199206e40e4835807120322cb46598b9f055e0bd61f18b56855f021c4c9426983f608642fb8a37212e3bb45888269150206645c182af16ca0f8c5ab80690bc10abe42a81fb153a4f4469f8b570f5e2cb480287d70e9624da134ca370d462154105819d04d225ac15781fb043217dc51b909710aa512c3db42af896212cc5cc835d149909a651b86a310aa168c18e81fb043217dc84b833d04d20abc3d486ed177a0d32157c5af0cf62ecc258835d162d09a619e845483f708640c981fb0bee09a405c8bcf0d72086436a8fa484d309a40fd82190bee073a134c1fb04d20bd4329426983f6026c2fb8eed0f6612ac134896b124a258c69f892884d312ac2fb81fb0f6602ac7768269156a1d2c157879d165e4c3459344ab83f61ae2157c5a3063a082c3a5879d0f4a1eac38f82af27a2036c8468a2d14a10abe5c892cd05e2085450741cf8156073c588426983f617dc278821926a107ee279916103f609a41918351055e1f9c65742af83f613ac8b09209095609a41578a370bee434c85981c90cc112ae15e84290d5109a69049161298e09a427842af946e08642fb82af257e2ebc85142af83f6458451b84eb043217dc25591b702962ebc98a9185195e0abc4668cb0855f48248b0834f055e4e4c32f44ab83f64824051916106460d442f082e483f7181c90480a3012a13ac9bf866b043205dc0af927504d213c495f8bf70d5607ec255859f0c96064c55a86dd23e2176c19f879e89570c842758a3722c24824303927521c209a4278835126fe05dc0af85f709561a2c83e86611042192c37486dc8cc319849694607946e0f9a134ca3707ce2154904809504d21ffc55a809b0c0e0cfc4948b271802283a303c5a3063a) (ReplayFast.packedGroup 6 0x30ac2e7882d157d07060c3897281ef3e3c2fd8f9081eb2d644c481bb1329009693a80f501ee12dc18f8a19252e07042ea802500d6078c4f989ab01e205a438287a905e202a44ec85210bae19ec4f5859f0da61852178d29724ea0944129905b05f2075c4cb93190a421d2c4f541e3830e03d20e0c1e3004b49d407a80f7004a0704178886483c700942cf927501ea03dc25b831f14324a5c035848505e2148433d8c950f4e26ac37589a48383167c25b831f252e11f428086ab0cf61e9c37581c100d605a40c380f11355070623e85010da64ca41ae936d0b9d009693a802501ea03dc0b29329252e0d1c1ae847d0a021aac369834f038240ac0e1860718962aec1e18c24838311f4280834f2262126c24c835d24ea070406d90f900ba320404841c181a2078c0e080908c0f061c1384347a4ea03d407b82f10a42006c3039047064607fc00483468c0f49d407a80f705e244ec1c09297038608ba178c0a9117e0bc22f2d3190da6185417c85010c2e14b4127847d2952161a2d8c4bd0431148635592bf0eca4a5c28081c308fa0e04117c105030e52444c589e313b227240258371045d12160c389f2839f009407a8485039e059412584d38156134c8ab8695108d073e33881cf0495137e48392712711121651b824b01e903de07a802501ee12140b2835705f22db4269c0ab02fe0acc688448581ee49d433880f502ca041c94b92bf090a041407881870c7652448468e74890b4a5c07a92750ce2107e0c3924a84af29143158a0881ef009407a82570d5649d41a78165020e0b2407b4347861609840c642f382c6030495241c1840a504207bc6710c7612b40e08cb301ee32a45be4257804a03d410ad297069e1aac93a82c9042a061c4ef4215a52e19c431d8165020e03dc082c187135503de079862b01ee4f5466a8cd3030e095c854949081eb03d410a86d30d56286494b8671004a0b2493a8327292649bc24481c312d2173c03580ed02b6086c138810504e909e69f88a2f29662a7a13ac5cf16be296c29094ad158109c64d5898b132e11c4a56421b82b62d646128a531576169c3b9865f0f461e94396871f04ea0bcc10d415b863220fa082c34709be009493a80f51432085435586d3064e12249378671292625a40ae834f04d6041404a949b269e451c3e9841f01c21e741638707048a05ec8e581351921041693a802501ea286410a86ab0da60c9c25f867112d2524c0e1848902ba0d3c06d8105291a00c4178410584d603b450c91e32222041402b873f01c2187c0ec8649014217b467a815a84d719c45a282711676175c57b415b868e056c332841f0f3a1e8c3d587390e5a4be41358a3904f22aa220fd3f110a6304a193d297120a25d449388ef12da0c641a3832712b24b343d7900510a6258489d8967021e16c404a80d901b6021c0e18a2d12210c9e4a785a10966382c64a421581ea286493a9053257e244410a81c3120a25b44ba89270d5a506210ad05324ea249c07a92bf0a02414c10a891112b2253c2d383df128a11ec23e89670846258210ac0f50a020d5c17c92d120a64afc488867124ea22d425d86632612125410a8381128a24144ac896700960dc40dd822f80ae368a10ac8df08fa18ec67d40f581ea414c45440f5a4ea03d445481798bee19c4a49848903862f142e784f1095a52b427940f5957a1aac338927501ea042417881791152524c0e1948d100e18ec27884ad09e606ec7188135025a36ac13c8e330e5a1f94856417982122c4410a817911d5085608482f1162249d4a4981c3291a201c31d822f02720852117c095090a0ebc06d421582f218b479c40f5804a19c493a85e5042a0254454822f01ea0bc4a4688070c7623d423f8efc81eb524c93a81c30566094c30680db00624844a4688070c7623d423f8f491d4e281c07a8a40845f0254117812102321ee406c422fa4ea19c4178948d100e18ec76c4215804a0d3c8d89275042a0bc44548671292612240e1948d01de201c11742f1804a49d499280a90e7d08be33882f109e208bc59b81bb14550bc670c8ec50152146431d422f8ce2169c41a879d0e0e14bc3168ec11c323b140548519045d08561a791b1115203bca4986ab24ea192c24486710a5e1c2438690050f6a4c5c2ea84d3291a201c44a86790ee612c45d04025a4be00941ac835105ee0be4161928f04a2042404a821511521aac36986cb12da25d447785b112b1085610a802506a20be4947835905e21b4c94042f1804a0d4417c928f0497061c2764215804a40c41a8830d064e0bdc16182f9251e094412583590212025420f818706b2276410a84ed0d9627ca10ac99706b21aac2d1874b0f3a1e943d5871f259a0bc410a898a883f1aac627841f0b6227c220fc1930d9631fa125c02506a20be4128809505ee0b0c084928f064e0d64355927504961b4c3658b59083e26b45b08b470b634c3c97c441fa4ea00941a882f9251e26ac93a835904961b4c5ac86cb004a0d4417c8251012a0bdc16181092062107c5368a79261e1df220fd27506b2092c3698b590d9600941a882f904a2025417b86ab0e961e7438387ab24e62d7a125d275095900961ac865b25a2497c93a835105ee0c9c19182c105860764125860700d2107c27981c30d2a036c97680a10c5a00940dd81871249107e0e186d30d96036c9768e0f00ae)) (q (ReplayFast.packedGroup 6 0x417c093845b0b164e7c0e39432837b173c82b81bd20be4a0c2fc81451d06180474241bd84ba03ac14381bc83df122c4ee846b13c106f62e781bd091627aa0dec5f91c1a08bc1e9821102723b52069d03103fe074c36586d3265200942d582e501a64e9433781bd15e9034e01281ff03a61b2c36985ab20624b2c029932905ca47149d28103269e021c2c292d72746432c6418cbc80a7074c355802500a607fc81880d30716006c17291c5269e302a069c05320624b2c0ff832326524a5c45784b908fa44c44a6849909360c2c1b0877704fe10ca029c05301a60be41a880252871014e0e986d301a6014c23e81ef09ea00943658205060e0c1410380d9254a47f4129903721924602103c2ff252e4d3c89d8127085a4b520f7c0532276009494b812701a60bfc06d842d25aa4d3a029d13b01a60be410281d30da64a5c02980db01ba02a428c81ef070222bc2c4839283df0d740484053a276009494b81d30d96034c17c8351040a081c3699329024e0b948468c9b240a4d3c0078355254a18cc019858906c6172c457865d03de0c24137838d1ebe3f747eb8eef0542014a137c65d1f9e3bdc7a48fe31c9e27541b88a4881a744ec0699297004a049c14e920504dd133663d92a717250a7614e934f01b10a7601284cd053a4d3c9d044cd804a44ec94b84cd024e481426f44cd899a137e65f934f184e036a266d13b004a4a5c09380d304df4b5417b938081a7034c137938b087b0d7402b426f885a09ba218cf9d056317ec7d1426f81a6036c05480dd0f1a03f489d8a250fa6074c36586d30d564ca401292fb0932070c83a834f223244ec1ae84310b120cf4158826f1c4e3d2c52d8a09142234fc524426f84de0e4c59942b18cbe294a069c2b1087a02a49c580d2887b0ac499481d30da6173c365802501b216ac0e380dd269e015c07e847d05ca0f0c1e98aba87871b140a88e068563009414e948d012202949d0429d815251a41268c9b264a497a12bc25714b1085608781111361078e46d888116f1074e012941a82f317dc32e82a312223e7494f84cc820b27cc35689f0804b49d401281792652078c3559053257e0d641ab82b5056e0ac417c82fb05fa0934968810503a612542808215085a041a10ac0eb269d074e12680a5049e1aac33192df042a074c28084ff091e0a721b2d24b030e0bc6899897283a71aac127866305e2173c0e98c05093d0bc6355824f049a198c96f8215198e157c17892490c310c5e73381351afd0bc61278663238240dc3b2847b06c904160bc81e30d560d5c17c802506b20ad412680a5049e0bf417d82b1056e4afc8298105265249d432b87e309c6198c96f821505e21aac27186630b9e46cc0e1892d091e12e4075863b06aa34640cf86730c0631e2178c6ab09c6198c2e7867f236624b424784b901d615041aa821b9cc604d46bd4215820e109c94a41e382f24ca494b802524ea078c94986cb0cae1f8c96184e306b2198c15a82b70b9e085410d867f030e3c2c08788fe84371a8c4c44215a5861b2c26f81c31eaa2fd41d9892c83c705e4994929703c60bc4012817903c64a5c3218215062e086a193c511294d0c5e0c381e284df25ec117826f1f2618047cd422fa37e3c8a10ac10503c60c5c0128179252e190c11785210592085495f81870d7d08be0bc9297004a190c117879d0f560c9c5f283c314b61c4c4c5432798f61c4c4f5422f82f2078c94b91f10b3e4a040bc81e3087a4a5c012927511762f9498c86d3078618640e182f90a024b4452e908b045d078e0f1810502f24ca494b80250c8625cc47789750e261ebc802885312c20c9c4b68be507862412193c17903c64ca44b992750bee0c9a21ec1e3020a05e499480250c8610f42d6897312ea1c4c3d7900510a644ec4b045ad830e10f621e81e302f24a5c012864311de086e4f9821b02f24ca494b89f10bee1d2c8f889970b3e388c2d6421ba52e1e743d5821a887b05e427081e3020a4ca494b80250c8644ec29082b5250622ec98c86d3061a0be43319309049e12a42ea843d132e1d64477443d830e24444b98975087a253a290c35917ca4aac63d89eb106e316a269ca7323550fbe4c48a57148620dc52a4279849a328412942759f2609c62fe8fa084371a4c4ec41e382f249bc035929d01da497c164949309124c6c994927503c6086c63c41e3a92605e4994931b0912173c93a81c3020a4a5c012864303c609c413a83ef04f104160bc9329252e00943219275020a134c290892713561224a4981c3252624cc1f782748a4304140bc92752636249a269c10524ea1aac8298926820b05e494b9275020912160388d2e8787009415a817924ea22ec36985e5038644ec26f85010abe3d5432c83b30a2247ea0bcc17916da073e0bc81cf004a134c9f18b11057a34420bcc17910aa0094321848920a6524c07781650c961aac38987af200a2eb41a3c77309e1092e5388773166d073e0bc8219227a22a40bc8827049505e60bc9053146e2db20bcc0250cae28dc42a821924ea1b2434d81cf056a0d3c81d8253049602a4454848902f214645e28b5916d6108c56841cf946e497c5b641c1895a0b6c2794025804a08640e78192804b4ca401281c1068e31e498d8972868f4a5c994802505e3061c4f841c1804a4ca494b927513e207040f1ca5916ba17dc24494930386) (ReplayFast.packedGroup 6 0x4fc09d8d768b5b2d6416c8bd08b5724546dc4585833e17ec2a0cdc502823a1a29dc96d033a2f42290c5fd1ee114668c3853b06d1126e10c849a897b16c425e849a8a2714dc85d44e98a8a46e4126437186e2087226fcbdb0f7e0db226ec6d303a5133e2358bba88bb336c46443f78c76142c12b8e94876b0fdc0d38446873f132c0d843938546068422342d591aa235c35888a484ff0b54465404b809608720e7c3b50726087201fc03f241902ae94b80ab24123bb413f81cf052219741cf847f11ea3e321cfc0ab01b64a5c0cc827f039e3bb40558abd22ae026c5888cf708ba452213fd2970156482410c86850db206a40cc84cf04fe512c1cf44cf977a0ba47bb449b8ce206c40de85f70936132c1ff9094899705dc11d449ba1fa06c2188c5a30621121e10e80591821114e33e84f285db170430c421d843a2ffc22982ed1735114e22988af0136121a229c8ad093622bc5fc88410da6026c3488b9511761934990894517fa2f7454884b91666238c5f6421d908222bc10e8b9b0d96132c22988ac8997210410e8b9b2526121e0cd8944843b22bc42084cb0d8e2fe410e84868997121c457884108a708745fc8453125911b6271846c89370874457446d8d96198a176c46d108222bc243929715e60bb45ee8be9017e1ebc8028841090e22bc10e8bf91e7e2ff40ce89450fae03549a142ed85da210424388af043a2fe479f8bfd252e2bcc23692cb15221dcc2f5879c890f069c456446d90821a3c355846d097a332445744319056511c491441f9216219a134c10f021a2832056c0ad04d2249208bc2b3007a045c8b44397890e20e2122c369293e0d9a08bc245083e45ac159803d276a15a42b38393086213a408b845b091e0e5c04d849b033613ec4a1449ba01225347a281b0872f045c27484fb16aa069c0ce88ab072e250a218c12301ce116c2708840848b107c159803d0be6423c2188f41091a126424d84e109d24dbc831906120be452417282e70432002c286832123f2471418581c7048a50cca14845d86ba4a92219c6051f1d10c6159803d01ce048c20f840f211e14342f982550bce01a41b6441f8a8a45ac15981cb02120b242188433076a107c22e84cb171a2dbc4df85130d561fcc3a682191155132e22e841f22d610cc1da8431056600f4265815f043a14048788491099e2cc41a7812910c641bc9fa44cf89ca17dc3ad44cba2d610cc1da8431115d117620f916b08660ed42188841115e08748ec8bf50e21107e159916b08660ed421881cb0212210428082c9083d10ce8b582b3007a4bf495b85f3024e4f349c390131e2e4a5c0cc8219157a184c4ed90e6886345ac1c591490725107e3558bf910822fc45b886c70a262ffa0fdc61103f62af220cc0bf14690fde0678dc887a7096c34043c3a5a613ca1dbc32107ed0e0651a8ab903762a9219bc6cd0efd0c260c7924b02b6026c184819b12c10c2604d862b033625ca135c1892495056e0ad8b4d066e0c220adc15b04d6201c0db935d21860cde5a28b4d066e249c079815916ba056c33a86ab04d612c433288070a02061c92590db11762cec53a83b700ea05a437e8a2918a60f7c23d8b32866f38040adc26b100e0cdc3699053124e107c19b826b16ba2d34258880721b622ec04d8b3b14ea056c49989270f4e03cc03a872e866f0cdc20c888a866f201c13588e5252e2b341c08927036e4b2c5a28b5f14ea177405f84db205a1ebc04a9005030613bc499426b866e09ac44583d3031e492a135c33707a6492c5ac8b5d100e0f0c94992cb09122d7c0ad86ad04d50f0e19b83d30786492a19bd0c3066e064492543378996430c5ac8b5d169a12c4403843108662cec7fc8a75066e2ca442e81a7111510ce44c8b5888630e0449343d396b2201c04d8315124e066c44543c3830e249a1c0c19d21850c2686183810c560c221c0c19d124d0c260ce8972860f2d6463c862b18b50bde96588ee85e700245fb429d833a06a213fc1bd049209be1cf81a8849308443389011030a326c47a847f04921b64148865d10363fa2124c32b202219ac8b08207146e33dca1784cf24621664a5f421786260c7454142118a0606c2103d161006e48220f7c217164d06f60c9823d037a140a033c0670615078e11a81dd218d047627480a7023906f655e817982f241440c941798d9e064a075c2ff27510296a248181022a493204fc09f014a037402b802527160be49c0409f80a64ca40e980a501a61b4c2e780dd24de1b2c94b802501b20bcc0e182e5269e0d4417b809f07860f4c941409f820e0b9427a84f708f60ecc09380eb093a4a0c31d85cf013e389c1e98cb11c0e095c33f81371e11029606e926f01a6014c0e986cb0da61aac9949297004a0c840de84f509ee0bcc052812708f64522052c0d9015207bc02b80d9014a119c2e7929708f60d541d9825d0c920ef404f848b13ba27844d987f113dd027e32e8179086238341e9809f00ea129c26e81e301c603cc72e41efa06e0db20dec3212002034c99481d30da6037493780530d964a5c01280d905e6253405280a900ae0d5412e81bd093213847178127048a09240758287074a173c0f741bd84ba25342e784fb092238bc1228249037a081c075845d050e07be108877503de1b147a489f8842319740bc843107a61b1409c818708e2278c21b8ef0840f))) (q (q (ReplayFast.packedGroup 6 0x3caa05ac0130add00be009814f1e41008615b8eb8802700bc23c86ed1b3e004c117802125a6158c84780b480431bb46cf812f078611f40178f2300261804792945d01ba033c43040138dda367c097802f1e46004c71280c504da0e2a009c01300423c7a009c02f1e461bb400992d3085211e469590731e4e367c097802307aa0dd4379875080431bb4017801325a604bc1e1847b0a89004e3768d9f025e0f0c23d80131e22008478f91c3016b04d475c4021816a380c0098f110dda367c09783c308fa00bc791802328ba3c942918543004102d60098f110dda367c09783a11e3e3554010c4291e4d004e3768d9f025e00bc7918021016a380c065801324a90e2e1d08f1e816b0174376802f1b3e3c8c2a4812f078611f4a2e8f250a460e2c3bd85f1084208d437580b7016a00dca4c46ed875e04ba23cc12f075e3c740a68d9e880f46fc79383d508010f0e09783af07423c7c0178f230dda11e42038705005e10a41e147059b3e389406281b104da035c300945d1e49101e09783af1b3e0e8478f8023005e3c8c2a3843506ee1d443af8479237e3c9c55e83d50c26101ca2e80cb1c051bb609783af1b3e11fc21681411cd504be097802f1e460e746cf400d801a0a843bc412f805e3c8c1c792011e3d00be3768d9f076600bc3428477240500be3768d9f232a3c441d9812f1e3e492402b8557005e3c9c1298e250e2e08dc57344038eba100a379c75f008e101a376c12f1e3e0eb41c8412fa2823ae482b8d9f025e459c73546eb9b3e036c06e8141026a39ac3e98eb88dd347a41c180da8dcf37cc1c88fda8dc31fb43708fa9087e3ef2370c4390ff91b7e36f8eff026a37b236fc14f0272366236dd31125ad1b660c7823a8dab235445b8839118e238c43746cf93c6061c4b3433788f60cda295c52b148d170e10c85c303791b164e380bf15491b060d4819109d91afe30e86c08c5318a48038256843b319410e8a488d7b1ae435ac6b511a11ae624186b9031225b235cc483043a062448245938b261a9a35ac21d10c11aa646c8829032a23da2cdc18910a115d6861924b032a4ae21bfc4b906fd044e5ea8bc116b2270c0898b668adf3c841cc838d1e46415c78f438b871615d2201c38b080510261c58408880f0e2c2034475871611d21bbc38b06ed0dd61c58374843b15bc10e43f587ea08721f5c3eb04390fa61f4821c87bf0f7c10e43fd87fa08721cdc39b043911be237821c87230e4410e438f871e08721c6c38d04390e761ce821c87330e6410e44698b3611a2290c5211ed9140e19487de89d341c4274423b8476140a1e9c2df07a50ffe04d83fe84670cbc11946a39982211217ac4e105e91a4ea378aca8d2344bc10c4641897a1902346d2cf043108fe17e823e8d0b14c45ed4315862a066224dc89309351a063e281988cfb3cfc10c467b897a516231ec0710c7919e60388e2a8cef1b1c7254675985a1ac4615467398a21ac4627466f897e1e5a32fc2270201196e2d981028ca73dbc3008f6c8c6b033c86a4633927206244e1462da61e4c5a2d2c58f087210dc76d459b92363bdc21f8fe288e33b3c2c7843b1f0511a67778fcf08763f721a1c46911a10b462cd84a681333e140a88f6c812f025c9de8978812f025c04c8a00813b02741688d3c813b4a4c25f87ef06861aac0e9829b0cba026c093810d013a043476d409d8c8a2ac45898c3d18ce027438587270fb629221a1d2930536197404d8127021a11c40e98f0f0c8a2c4c1a18c3c88e3122425f87ef0536026c093810d0da21b4c2d286d30da2122425f87ef252611c22d2cc791576309454e8c6488e3173c14d865d1db619145588c190b4a3b52168c18f253a38043798d3f0f621b9c16880fe8093012410e40ff911603fc463446388e2118a303c61301ee234209ecee11f6e04f46e840f78c0e03da308d1051279181e2fe86011f3117ce2b4804109c20e22218c7d31995107e20f843085b3229416c888a8bb305740af898e88d311a443a85db10f905260188b310249051e9a782528263051c0988148866317644ad42eb85d6053c09c8d9485d73bec09a8de8814b08642d880a50c0e1844965833108fa0bac10e45b1a6520862052c21926520294198c2190b6243c42f94227800e015a052c3310c0e08643348ce7044e4cbc30880a508f6087496582eb85d606744a440a5a59612041d9862d017218d447984e50c6602942904635916213943198f6d014b09fc0528a3e8c670ba405282e68c5b02ac479461184324b2c6738219265214ea115c18d0455181e113821912422e5a032c06501b117e61d8858889af135c5e845f384324b2c28086d111e50e5694283951185051e0a38db3026604f46b945e58e2a043c57845b38016001c05d4555902a42da113c2270b6610ac2aa4227844e17942f5c2190da20d622aac0dd0b620cc404385548bcb08642d890f12596339c06e80871161089e06e85b10bca409c19885550b66086402680db129a2544113934f111a03f4171422781b6179419885b3204e16c410c894d12a21f4c346822721e21a24026821919ce1b0c05c92cb121116ce2d883310d1a167c00e8689204e086427a80dd00f2155421285b28bcb16c419885e508564b9c2aa80dc8bcb16c419880dd010e155431a82e90bab0864368850087e70fcc10e413b9b8a07a47a741318262) (ReplayFast.packedGroup 6 0x449c17084bf02e249b406d87d3029a06e66dd81351d9905360a681371b1105b606a809b030652640b68809030505b6170816d01ba05ac0c2c185029a050c6b841859b76050473e416d9c6615cc89540d58236026c0bb816d030a08640558217061a0cac12482af0b860b2c1708c4106320c4c35881bb01aa02ac16582e1188207bc18c81b902ee170c10c848d05a6152c08e81e314c90abe0558199157a086404d8497267e0d2c35581bb038600820ddc2af06320c4c0dd8a4f1482216440841bb85ae06ec42f43138d6e2d0455c885906250d2e15781c500420c6461c834b0df6222435881bb16810d2e010834b0592217c1a687430e8a1eac80286971106177435b81bb14050d2e42c8f768493085c195809b05d2085c195809b030a216490480a3040e086412481af1a9e39f471981411b750926195809b10b221b210bc16d0236061404d8177042e12ac1a5840d299209242e1440d84322164403863b1e750d2e08d816d030a13bc055821901360d2c50289c714a2279c52682dd10363fda1a5c185023605b4055809b098a10345df82dd069633b45018bd314691036277809b043202ac10b84ab081a13144e084a9055e064c055809b0d6209245f78ced0b4e025457d895d1765131605580bd13ee1f0453282dd06262a92206c2af03862164010848d081a222442f44ab898a43ec4d7440d83762cdc35b840d1681123651589f7149e280c37d8ff6842f13bc0bb82071c7e047410b85c28633271c52881bb165d085e04d82170492070c17082d3138e2944a458b2e85a700840f786b1183620bc295948b169d0a360d381b08237286c08d8185813608420b6c09b0351046e04d941f202e08643f780ed091a12a40c2885927fa200442a811b140e283c52087f709561bea08dc1850156020c10c9017283e026c42a84ab23c60774170885901da1a4c0b682d30be22e7c5968bf30c560c6408d8f5b0b3e0a322f8c6b103c6279a169cb650d622e420b6c2e105a605b40f18813164e18ac5c345cd8336069c49845a1897647321e6c3cd1109164e30980f71579154e1fe83f5184900362a9861b001915c66c4812d1ae10a66286829889bf1684478430f8d8648620dbc277060e3aba04ec4bf0fde0c3c0db85f70ae215bc18a85cd0be2137c64d927518d631a418e916d0d5a462c4f1809d0b2517c655183e31531173625f91f90fde1b443c8804d0bd614d42e6851b2322140226fc1b70ae217dc18784bf0fde173c26f80b915e231a48b68f9889bf12fc3f781b70ae2137c2b791f901da0c54029925f03a6009416486ab18d20c745a8916d2316314c97089e30b272bf45c0456f8ade2f0a2b8c56f09122f0a2b7c1b70bee12fc1a4856f010a4cc406e912914ee0ebc240456f983206dc1f18c3c89bf0c3c63541b798ca06dc98d8bc2836f06dc16e8a48836f137c6348c65036e164c0558b13062630f226fcc650cfa164a19cc53109bd0c3e2b7830f25260c462c98bc2861f482404a888725264cbc25f87ef178645642b8868106720c3c85887430e4217c4558833923a20c4461f45f1967e474453741b7836e31aa2c9c19113c515c635d8c688adf06dc632455192820ba22a3cddb07220e747da91791f89150e0c889d88a4b355c1e08d7a8a4735e41c78d748a13410c2e74505942a06444c444eb897e2702189c3130d62329a22cc4eb1bcd0b0622c8545058113ae1c88fd0891f4ab48ed926b205d10c62188bd688f313848d18f410f3511d66128c4d0b4e2a9a033c067094d114e275810721863a52218cba30b4e2a1a210c02f1491107667b8090881b1ac47fb4409833a25d2121cbd704861024542421b843605040968d928813168c3188c24870f164c3524245874245541228386880f19d45d143f793be061c0c8893487df034421843c3891a123c87b845a817f400c05f438ba1da06c2056c63b015a041c75343778b821b4c043920f0cc50dbe31f80da856f07fc80c881685370f541eb8e468477114c010422f837600820ead24b031e4ae20dac10707ed065623783711bb904ce0998195087610fc72441958a0a3872099ce4d1caa10e4710412f87de2d62016c633032a00b2062c1b5093502d628f85df0d4d022e10281ff011500be1b78a10805b0684476402b871a0e6c6de4021804200bc6cf402180263c8405a802107620e947918f1f0a8e0314097829b03aa00ac75c8117056e3c44795802d06ee1d4c3b6876f08ea154420e861b28ce3ca2015c1d5016a0e9478f83b11e46151c01080131e4200ac09987530eaa39ac3b687810f7611d4794841d0a4a0db42b885370c023c920eac3bf045e04bc14d80c5016a0e9478f83b11e46151c0108013022e0adc7888f2b005a0ddc20387510ea61d5c3af876f0e3614240ea823b0d1e08d4a51412f80263c8409792268477102405e9062825f0314097822f0062417c707809b05c508be00992291e4104be0098f212452031405a83a51e3e0ec479185470042004c7908031022e103482f80df1e2200b41bb87530eda11d420e810320220142062c0131e42054478e4021886a028401080b500263c841d28f1f08723ae40149226804304bc75c80b5018a3c7421a80131e420e9478f843700423cac093865d1a2605dc5ec823b036104be05a80131e4210e491540c580260544790402180263c8421b84390042)) (q (ReplayFast.packedGroup 6 0x286c69e812703a23b3200bc083259605e408482e3102a0cbc3e78a1b002e34f4093865d039a19741da40178106005c5fd847719dd005e0418017259605e408482e3102a2fec19787cf143600bc088cd3d024e1974370402f8106138433484bf02ba33bc3a7948708820014836401781064b2c0bc810905c62fec19787cf19ce286c10584bf036233bc2c083a106c243e46ce861f05c6205469e81270cba108400b813d0a923d7200bc1c9027a367419e802f0a4e3ba46ec8f5d0222005a0e6ccdb0f863ba20d8cbfb01060cbc28c417981060cbc25f81b102e105562a98155116d053e0e6814f02f107360a881bc83633fe40d841c183fe4b1c81541b182120ba40d841bd829e523a0d8c083065e12fc0b9807d02ba07fc843824f049a1e1c96f82c5057e0c0c13082b70ff600ec17a91c90d3e109c27e410981060cbc0ff929d25264c6c8188ff92652042481d90372196490c116410981064c6c19793291ff207fc11d91b524de01f481892cb253a286c0ae85e703ae472c99181af03aa26e2056c69d0d362dd2041c0ad16da042436c81b109122ad40418abd07c62eb20bdcd2701b503be2ca824e817f008467481e703e636ba04ad2c51961020e041809502121aaca0d4095838202547fd8108812b02540b281c0812b02b427680830bee06f408488a901de05ec36e810d0db206c42448bad0ee613c4a49897f07ce025455a80bf0a5d05ee04186dd01de0d04084879d0c9604340bd8ab4838b1bd430a4083821249d408480830d56414c0e04083810607060568b6c8107070436c8109036200941f380830912070c25681c50f3a1eac0e6822f0d89073620c8a50838b07141258347153608bc51541c58db208f45a08a4f045e1f020e0c109015a3fec5b6408383820ca436c81b1015a49d45b986a31936020c684836c83831b640d88109015a009427686d9036202b40c388a9010625fc66f823328b506a60429090833342349694193805605f66df83911ef105ee26d87070f564ecc0bd415987aa0f5c7b884291c71042636080ad8db206c47a186d903620abc0cc8abd015a042432182910d92191a084c159021207140be86d9036202ac19f83e682b307ac0e04109839a07ac36c81b100fe22a40ac80ad015604248b08193141e280c51a8a07148e27dc3438a50832704240bf809522c21b640d881eb039a070c05681a9038a064c0f78a71154a2abc15289c683df2ea40fe83191a4a0e020e2c1eb039a070c05681c482fb07ac0e681c3015a05f40e2c1ef004105f6100817d038908060e681eb00fe22a40ac86d9036202b40bb85c30cca02ac5078a03140e1b944fb41cd83d60964157417d82fa064c39a87b103d602b436c81b1055e06a40cc8abd04b2070ca0d82e50d561b247898c1f0631064e36c8193036105f636c81b1015605f20e2c1eb015a1b640d880ab05520a9c0e281cd063507ae27986d90362066455e82af0b9202b4146829d04021dac148865d200201fc454815f03d620841438e12853b0abc800815f196a07aa146c1eb0db206c415790010156057c65a828d01b2337428781c6851b1b640d880ab1a0a4854919859283d71b640d880211e860abc36c81b12642066455e85c9015a06a4055865d05223d4c0f581e91f2a3724834860d1f063e8c1ea8bca84df4a3482a8ce3039d0966056823b85ca40c20bcc1791b1d041608289ea829f053c65d421388060dd2108c0850ba606920b4c4170f3505561f9855311a103c60618606805b00b4468407580ea0844468831f03621b4c45b84b502ca225c45d932108e6222c07886d502d21d9437e8731119101d603a8187109101d60d8821111a21b4c1a9831f116e12d40b284e5293222ec99f8359021221bc46482c900ea222c43086d501e234e40b4846f0096055437f4211916e0f8c46041fb909601d441441c595ae096435b41a9815644e20c9c0ab07cd03b63638732815b03b4056809b03f60e2a056c1a9015a09bc24b828c81db03b40d884cb042203b607680ad092e09ba076c0ab24ea0f9c0568497115203b40e28855095a03c40c980ef063e307c3d7900525362eb20e2c0ab03322af435592bf038a08ea076c199157a49d405583e709e638fc0568497115220ec34a80a31e8a178413092d501da10f406e806b10aa12dc18f8d4b0e0213c410984ac832712dc6a586fd0f56307c0774179826e373a056c0ad157a06640d883ff04de02b455e8199073d02b60c9807f02f219c499f80ac832701fc4549275053905e60c980bd02f208420c9c1b10cfa064a186c3ad0c310b5e04283e0815b201c23f88f501590b4e453855b23710b465138f788597517406e42af80fe09ba124c7751eb20db210cc46b118d078e23e842d08564d82033c06705a105b61f188d081ab0644452407f80fe035208dc5a508e101fe08d84c902da49b40b8807f0fa105b608d84e509920bf49bf816d20ba0f1c884416d8656046c8f784e503c6060208dc0d502da1cec07c811b20223d14435814901b5046e0b6832b097e046c6918b30837711d46198423189905b60b681ba842f21fc6e987d3026a3b8a0ddc11b01aa526410c8217097e348c0b581bb01360616174818484332cc406a421781aa44ac0f1c0df097e1d8c87841bba0c652620b6c0d5097e05b4893926d02e206ec719857323d906ee04d80d502da) (q (ReplayFast.packedGroup 6 0xb3616681910e2904161ef83ff0696092c15d85c9020a0d4e04e86ce820b0d2c12582bb0b9204144ec810507be414c0c38958820b0d2c12582bb0b920f7c25786e906e204140878ece820b0f7c829824b05760dc41a585c907be12bc27286e913e6150c08283530cba07444da86451de50d4e1ef824b05760d2c2e48353135613240e1898b045e265a2a1c34b04960aec2e483df095e1ba477a81d1026a04b41a98de50cbe3a7a1efc34b04960aec2a985c90a860f7c47d824b14ee2e8a2a9c24b0b9206440ce89d911de0f7c53b89d08a87150c5d8418b8aa6062a257c1d30c7e12ba2e4c291049608f41578480885f10bc37b863b020e4ff433484bd1e7a057416183bd0085091673882448827104c24045c39e324c042e745af82923d1433343c9828204b46cb40f3830e1c544ef848301e63ab2032c3c900ca4cb22d2c5cd116d14269b483df1189116e197850883431aa40d0845a8b4311bc02a459b88c606441214597a1e60b621c9c39308b9116e2cd897c85ef0b1411d84f505ee162c22d4595896a0d9a2c9c82511a116064c7831f0d791346008849f09a106860d090b48af73d340f48dc2841b200c10643e987d20fac468416383de058c81445358a6a413a2bcd39b276915ce3e58350871b0e341cc838f1fa50e367f0838d1fb1020e2d08082861f0c3c0414245848a020a23cc479010515be3b480828ad34134041455ba432020a2a9c56f0105027604e808289d713ac041454ba26e020a076c0ed0105152642e808283c7078c04140b5816a020a19bc337010514be3cd808286ff0dfc041452b8c52020a1e5c3cb01050dde1bb80828a4f17cc041451f91c2020a26ec4dd0105146635980828a0319bc04141498292020a27fc89d010513f628f808289f719dc041446d88da020a069c0d30105027e04f808280a7014c04144f9917a020a27bd3090105006600c80828407080c04144f5929a020a279cbd9010513c643b808289df228404144ed8e76020a272c92d0105138e5fa808289c32634041407380e6020a26dc7e9010506ae0d5808289ab2be404144cba1b6020a264c8bb0105131688a8082897f4c6c04144bb9136020a25cc805010512de4058082896b4bec04144ad9a1a020a254c61f0105125e69c8082891b15ec041447f8fc6020a23ec80f010511ee3f0808288ef28640414475921a020a238c7c9010511065ca8082887b198c04144279b62020a211d2c3010510668038082881b4a740414403a932020a026c04d01050ffe994808287e7487404143e7a4c2020a1dac64d01050e7e3c88082871746cc041438199ce020a1bad26f01050d865988082869b4a44041434b8eca020a1a3d2e501050d063ec8082867f44a4041433da546020a197d2cb01050c7e5f28082863744ac0414319a3b2020a189d13b01050c0e8ad808285ef441404141838306020a17ad0f101050bc6897808285c344c404142c9a136020a162c4e101050b0e27a8082857f11dc04142bb88fa020a15bc47b01050abe25c808285531b3404142a78d8e020a152c4e301050a76361808285231394041428d8da6020a133c6d101050966365808284971404041423d89fe020a11dc4fb010508ce27c8082840313dc04141fd897e020a0f7c4bb010507ae04182f7132d07362bc80a50df106c645380da82f328fc174852082e34c1404141698106138c1af88d282a7020c2b184bb003e165c008414f81064bb40b4413f87aa153410940c98106138406e80db0bee18441e783c70a1a143c07b80c9079904c669b92ee822f198408b8f4c82230ec406e41098f5a020a07dd32f0105031e178815a80fb19a431d8c99190a13540ad4043894e109c51140418106006c3558db0805f3a0474584371cfd005e04184bf065e05c40418017005e0cbc0ff90750e05005e04192cb02120ba450d8043005e44741978051002e057418186690f0a031c161807d22d206bc99d8575137100be04192cb005e042400b81d7102a0b8401e8041000e010c1978a1b02ba1d8c69e8111039a1b82021c083065e12fc0b88083002e010c020803d23c6228c23b879a8087020c0218702818f07fc185800120f1010e041801702124b2c197815d000e4f3420b80e101f6037c0639169292e0ad4021847b029d031e04184e10ace15a4232404383fe45a484382b7090a16bc2dd8af4802f020c0bc810905c6031c0d88017065e057402186ab027e04c40a980830fc6377c7a581c1a7b202fa09fc08300861aac0638179143612fc37781268087020c0bc810905c6031c0d88a1b0086360c09f905f024e1d948f1404382f204241718815018e06c419781eb037a07046658083143605e40938cf303624c0c82f80df2562228c427804283d7020c0bc810905c6205406381b1002e0cbc50d815d0dae138c99581bd04ce049c15d879520c1054e32a932b24ce498209fd3071dd6054c09f8d9a839b499c99540438106286c25f815d0086094c093909109c2129a063c083065e12fc0b88083259605e408482e3102a06c400b8a1b039a11ec23e8d3d23c607ac88090e5018d07ae31d81272572079e56f8ee683ab0b541fa8406839b0cbc0ff8ff90e3106c60418179259607fc36d413d806a4832017c083065e4b6200bc179002e00bc04192cb00b2418c028847b006a494c3cd402f81064b2c08482e3102a) (ReplayFast.packedGroup 6 0xcac0498273053e0fd427284071ac2078c037429f84e6016443081e309ca0b520f1cccf1bee1d840eac38f05a105d615d805b02aa0aec02d805903c628fc83b821d057e10b421581750ab607543b081fb04e7012c024c04910c1075615d805b00b228fc2a382bf1b3a0754430804909f207ea0bac059147e151c83b879902ea13940ea42438a8e1d840fd804b1bbe0a9499a80b50d4107ee6e6838f1ba105d602c838102ea07ec8b1804b090e1d842918dd71ab609cc20f41fb8486213441488b703f632e2121c04900de356a10ec2bb043a47fa116c291047905f60be83eb05a9087615d85890856124c29885870aae47ec27d855d00b60164a4e908d043a01ec05f8a3f1bbe151a10ec2bb0a62161c2ab8589293a423402d83ed0c2a1e64215842d084a0ba42a88cad05fa0aac148898e80b708b41c682bb0082016c06c83ab00b6036406d82bb044e0afc0a48f6100ae00cc1168087020a0c0417d8305003a0934846859f014210b42158243052e154412c828d0b1202e464380f7043a2d6472e827319c9016e116829f02c2007402d859f085a1304150c03719050a7e11682bb00821e4c1c683aa848b0afc374421d843a043c241422d8576461c020838d055e0914212907706d2143c116829f094d091615d879284870e34121842d084a10ac15d80410f260d6c8c08295147e343a121c38d084a0aec2258053008246040b181a501ba267c02b41b7869206740c883f724964f8446e419f833e191459180ab13e5067e56d80ab136906160fe823c82d7010c2fb816b0b120034301801b0c0203dc6e083911ef6476c064836682d705ac342818508661e2a0c2c68501ee010c1b5850f0a1a05ac2fb9183206e17bc12c80fb01560614342914d11ca3faa0c2c38f1ef905ae34280f700860dac287850d229a17dc30186010f1605ac18785ec82d73e4c287850d0bee120481b85ef04b247d4472414d8902010e1d780428217135c070c07f0a75010e0a680e1056e0aec06e80db0086042c083816b00520274197808500fe070c0c28021033e19fc23181e9021e3b1c21485fb1dad067e1cf8e5105d228fc99e860121123db20c2c2bb020e01fc21784b7060e118c0878ed88217010c0a680e1056e0aec0c281b704ee02f41d083ad21f2067c741810b004106160c2804301ba036c02e82b7062a085c093802500d9010e0a680e1056e0aec0218243054210343018585048a372c12c922e85430ba451f8dba848706dc13b82430c760c1c6bf404381b603740a680e1056e0aec083816b005205740fe809d065e021403f8043085e12dc1838463021e365a021c6030bf632446e580431b8909166b88dc10c0209da121c39f0a75085e09a81411cb9010e16192df008506de05e8165013a103478c832f02de02bc121419f828239fa0a6c2b70576067c08391e3013a037406d816b0f7200a415082a9051a18ec0db8d891b8e05340878dbb2496131417141b7875a067c15d810723c6036c06e816b0f720a8416182b705ae07f40ae85f7017a184c45392df09c2010c0108d15021634720cfc30d051a0612070c217075e0adc15d8245020e478c9fe81fd01b600a40db80e1047a12ec05d82a503a619546fe81351e15038612281b70576478c08383af01ba1ee407080e302d602140fe82171a3e0b0c0cf86d700cf19ac03341b78576478c08383af01ba1ee40b580db05420a340db42a1865e109c30a878320e90916150824488170f9c32a8dfd02823ac2150c2a1075e067a150c245051a0c32122c3af05d221fa10bc39f075e06de1748a3f01ba085c06d419f873e0aec31d82b701ba370c0db82452496067c0839111013a043c76a4245828204d475791111e1106de1cf863b08e2026c18a81b6846f319462d8c7918f6102c659844316b249d45c9400d801a0e446e1400d9b8608dc006839b08b2459c0a08e9c846f003411b8de1071e37c211bc39d07223f5a0b3c167106100360068f8f28f20c4ca1f400d873a00341cc8de6801b08dc15f925d08a2364c2278f9d086a15b48338db71b5200348af8dfa846f1d846db83831ad6216c3c791db1b263e746fc82a1046e0f645c2848f161100d610d82451cc604e475182bb006a1dd47554035871e00d474e4245848a0aec122821b025a137c3ba8f0289bf0e3c01a8ef0848b05140968ef8806b00d4122446f85d228fc4cc838f1d19023e157815d260246848c0808e871b0b0c082437f87320e6c6fa437180560162193c105005612bc27b848085a33f7c1ce8de4805700ac2ca8369071a0dc404e8367055e0bd427a837f242208ec15291e909be0b441c7832708d10b462ca837108de0b421c6c59506ce0abc17a85090b2a0d9c157823b054a092c17a802b230e0da41b891e909be0a340299037071a03dc4d1859b830e1c52237c59506ce0abc17a846e8b2b165426d846f86e211bc04e846f0d9d1656015837123d23de426f838f1f09154e17485c505cd137e2a984df0b11154e01591fd0eea16242a9825306e241a42ca802b0eea16242a184db06e2062a2cac46f0b4250ac584455381a2092c307848c8a870a3412544df8c1a092a207c40f28a90dc616283130b2905f63398bb0805712bc1b8817d095e0dc401544af855e0f7e0f7836686e308ec16286e88697166c19788c509be243a116c15d05f60c146a4822d28d1))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c23f80ed03de16e42e085bd036618f419a8623094503b615381fb054a125c909409582560b3c0fd82a7054a125c23f856f214611f430480ed0cfa100c0f28699147e02540da40ed83f615bc09582cf044216dc2dd833501d9088615382a508fa458485185df016a193c15f412b83f60a9c152812b0a6e02d2095c12b054e07ec16b847d2146177c1a382b71a260b52095c2a7054a125c0fd82d7025611f429a8347056e057c167847f065214741c3822304420b9c28142d7854a0a9c0c282cf11e50b561a680fb0ba10b460e88b8a859f0a9c15281fb14960b2421e8423180a443a119c2570a163a220fdc2a7054a0b442bf80b5283607ec168823310e20d1a0fdc2a7054a0b442bf80b504fe0b9c0c2849708fe07ec323865b0b664e3c1a383b3216d07ee168857d046607ec15386150afe146c49786bf054a061424b847f068e010c79890a50806196a119c2d1054e0a942bf80b50466428c23e85df0c9e0b3a119c2a7054a0b4416a898f03fa0eb411942d5854e0a94168857f016a506a04bcd89008e025c70d42d1854e1862167d161057f33dc2564293902a114a139c1b309a107c619d94a0830707c40c1424387360dfc1cc843b1b2108c61468616843b1b9c1c7839d1bc507ee15386190c2a15fc9e740c5818a15a20ddc1bb16b1078e0f181fa8417063c4eb41e38416078c625420b83c60fec46041fb916e30941f88c0883c70f8c1f288d082cf059c096807c830720746d1407d830601f20d0c2cf171204344f0409d813a34f203ec07d1b19060e1c8839d1ddd05f630286031f1d05d620d918082b7175c2ed891c8037006c46b41218a5a048208cc36502b503066ca81411cc9018e0968d7c80b705d406080b700c60174036917f01a202ec01d811924ea021c211832f0b66145c28685150ab2155c1de805b15ea05f42c481830342300c36f82eb0b360a8a0d0c00d0586080415b948319064d4a0c1c3ad049505f6146861480b7021c191805a8233021c19193d902ea04649ed805b80b6073208cc1750ab2143428b832308460464052820b05fe088c16384c90c721624021857902fa060c7d1811b15e1060e21084cd1a3217ec2948ed71b8a3d3c411802082fb0e547cc4175899214c42c141198aae4372060c0630646034c06081ff277e046491293dc823307fc80092251979018e03193a526d9018e19180b7034a4e7406e800500c608c408c8121247a150a090c1cd0b0504661bb85f88167049c3e1845d06863c32047c0390165020e0fd8391073a3eaa03ec38f1b210126006808f02aa0b140908119010601240fe804106ce05d418d4049809241940aa8451001a023c09081190106059c08f807b24ba01f40d083b70a1501f622881210232020c0b3811f24ba01f41ed83b7131d01f608f925d07fa43bc1db827706ce0a3430c81ef00fa0f140cb844c8093012c0244083a2aa24fc2d485e920ba020a024c07b0091059e291816707223a6a0bac3c706d635242888cf881074bbc0414167873a148a047c00d02aa023c1ef84f6811f05542248451058a0104047807b20ca003492e820106ce1c3c977836b02c609540be87a1127e0a540b3831f02ea40942c0863482eb01ec832800d24ba13541ba8175127e0a520bec20105ce0a341c59037019d05d631d92b90d6a1b9a0b3c27f08de44041ed4155801a1202067cd590c0d023e03d800d095e0d9c38783c706d614448668041011e033c8c08291024d033e0af8126811f00341b5925d089a057c180815d05f6447c6a484d9052e00f417291630a5616046a6407ba0ca003406e807586d61444866836701b6010401b8d49230201be161832680c31e341b3405b851a0d5a00dc83900ea2352006c2bb00b6016415f8425085a01bc35582c30036033c14682a7001a058c0478273131e12e4173827f07261012006c2bb00b609cc03780cf051a016c2ec805b084a10b403782c305761aac00d806100f6109415d806f0d56006c161805b02aa22dc216806100b2033c15f9187001a41dc146842b0a4a0f040b38d5d131e050c1c18d5b030615420b3c05b02aa22dc15d8059230e00341e0838f23fe357a0aac05b084a10b403782c305761aac00d8061019e0a341fa85a480c30abc0ae91a12602018425340cf8576016c0aa8167019e059c02d82bb07d2012c42b416780de0b0c212842d00b60aec355801b02c6023c2c4805902ea325c6bc807b07d2357c066816682eb01bc1618425085a016c15d86ab0036058c04782bf00b21ad435c815f00f60d841c1838f019a357203dc425055e129c1d591f680df01bc02d842d055e08f4148840d220d01be212842b0576016c02c82af00de01ec33487710986156c249868905d228fc1e282fb0a8e129c88082a508a901ee0378363043a0afc02d82bb00f643e41748a3f09ca01642a38ddf0caa090c8b1407b885a10ac15d805b00b20afc0ba82e704fe01ec855854706520a4c180817d054a0e1a0bac06f06c6087415f805b085a109421582bb00b2096c0ba8293052e000484684e503c619540ea876105a2167c110801d11710b46483829f8f16294a0f1c2ed211905d602d82bb00b20abc17d817503aa05f415286a7269a13f20eac2d103aa0e446fb4175857e0aec3b0878f24d61712037c21d057e016c216842b0576016483b817505d20b9c2a88771070a) (ReplayFast.packedGroup 6 0x1c540c3815a80a30c0402882b700d200c400680590422053c1a68513133a42ea0a7c00d0a2642ec869809981ee243a034c0510062003415b80590422089c081846d0a3202e428980f7017203cc4b64051858a12d2018c3210062094c02883af022d0146129803100a21cdc846806901560c8400a830100560d741af8355093e0b9c309814f0366076404c42538062014439b908d00d202ac1908015060232c40198057001e0ebc1af849f0c2606cc2b381d904fe094c09386e10621094e20b847883973b4c2fe8ed680a300c4190830100a2015c3c9811700660d6c6584117844e00ac3c991fd269e00348af8085232e040c92e855080a300c40558321002a07bc1d7835d0a3e014408b818b08d60fdc04287a10235045e1d7802f006202ac1908301022e00c41d7802f00d20d541af8321060207bc173833f16b60cd400881d91e91045e0f7833f26620c32028c03106ba0ebc0558321060207bc0288099211a029419f40999e9232c40c582e908d61f5c1fb4051805e0d7c1d7832103de159c0088b5b067d00be018806906aa0d7c1d780150b7e00bc20b814f206a0422017c03100d20d541af83af01560c841808279024e0cd401781cb02a6007c1598085022e014404c402f806201a41aa80ab04f20cd49088253075e0c8400a83011e920c440a2802e866b000487c91c5211909e61298031075e02ac190801502360c42129c35f0b7e00c4027800300d20d541d780ab06420c040f7855f24a20044835826107720f443248e33010e02148cb908d0e82026433080518c02243a018c01500b2179c0289311075e0d7c1298031093e16fc28f8d3d04f2046a190c32108da014c26e833506d6015c81b86f0866b0c8401280ab002a0ebc28f81270606046c1a94331a226172c0a590448643005402c85e700a24c441d7835f0636094c01885bf04f2118408d8d3c863f09dc1838e8886370a3446f4317899a068476d430f9e8e0f547a7430d921e2454290430187621a1402c82fd801a00aa178cdbd086e3722121c253049e0bfc102902523b9083e46982e6810307bc00883b919fd011623583f6802b090c1d282430742011400a84b50a4e4b4a022c3a3048500fe16293b506f601c44f24015848607bc000908d05fa0f1c0408015058a0dec4f24015a11a0bf41e7824307460bc4739835f07420054022820f038e00fc663420f810e15841be860703de0bd48728253174e083a17ed08d04860d7c180837906fa0bf2180c1ef002216d4a4a42fd84860e8c17883a107124d9417e42fb8dae0bea17ec48d211a34b487c42fb8caa241a178c24305e20ea415b85451e950bc625a8527074a3d2a0e3c011194a071a16ac28d05d90a3e05b8803041d090e8bc801520ce07bc121802b13fe0b541e380dc8487005483392d320ce00547a5925d0dc639cc0068419051e4ab493582431a790b5600a800d090249740ab8444851f0b547c2400382c2000c3c6828e84831b5c32a8952802726a400941f5874a015a0f9c241004207cc0fa8dc0848300841208dba85b3013468c8307018e04640cd83152571061608c83c9062d05060c2814085af041409542d587320e746df42cf85860aaa165c41b02c509ae13592b88267200c099422f845e222a15fc511277109ae13580c682b7268c0ad833112250626151845d0312278c57489f2842b085490d42a783de13da14fc29f11ce063c418429f8336354a149c29f17620a4c15389590336061c46089d90cfa0d5c0828441257e313c1908c3518122aa44718b44854f0a7c5d8829320a50a7e1498191033a276425d895885270a345d88191033a276403f895884af29dc1ae802a844b105420884808443105c20941fb89da263a062c1fb0c1a041411080a5235207ec3068557018a05343464221897a07ec30684f6824751a48ba812283f7155c05291a903f6422433d41fb814a46a42c48043068248ba0f3c6ab049506de7dc8139086e3b8c22b8fac82a3050c0a88e80836b103c0844185826a04b46c041419b320504734417da8ba0aec3cc407b80f6057c14880dd01b6017401b87d31e8a49140c280e723020da415d836c80f7037403d812704b649d415d836d010a42940c2817d05860dbc65f816101ce46020bec619036a05f448741b58c32254c14f418585fa14f414b412b851a0b2c30c40ed8086089498a40b58c76377c12b8fcc80530ba409580b501ba036401482a907021a3482183b31b72185c2148288805303b405a812b031628fc06c80dd05d2025406682bb030a134c53991b90dc200a418d88f2830b0aec06e82e1092a13fc9088f6b02723b32066c0cd0a26010a066c63b019a133c8618fba819b18ec0c889df249611ac7dd40b5825602d487a82d8816b04ac066835d01690336095898f0636410c0768d3d05d218ec2ba91e31c2e447406681e682570ba414882e105e204ac03f85970c76114c0d3834482570a4417882e10c7603b4174809500fe036451f80a308a620040ce865d05463dd2076c2e9066e12a418981fd0c7603b499f88150526069c1a2944501b103b625481fd0626041c19b863b05d228fc0db8452816b261c0c781a70d5d025615382a5092e04ac167818501da15fc05a82e9020e02540da824a83cb0f6472141b5856e0ecc093855481db0a9c1f382a70c2e178c3a481fb0b3e007415281850256)) (q (ReplayFast.packedGroup 6 0x4c02482b70002015c1af800d00f601f401e804d223e01841818477010602742e98ff9011e42340f981d101160c94172827d090a076c2bb408b8172025c05940838206520c860938703ba094482d808b07fe0cc40784061a4ea447c0f781070ec60c941ba80e306ae0f1c16184a6809b00c4006804700920adc02b800100f6004c03e803d081a020c03083b727ee01340c240618062012415b805700021034181800d008e01ec009807d007a0182041c001081a00c4006804700920adc02b807b002601f401e835f211a43e41e586370fea0c0c030c47700c100f6093803d05720acc88e81f3211a43e4277832322b901f6006815f0522100c1b090cd08520aac8c080ce80f700c4023801300920adc000805706be4b4c7a5908d21f2490c140827b1c3e0b7c181847700f6057c20183611aa2398203dc12700c306240a0400180f60124000802305d2018402b81fa80f70124000802305ce0ba412d8031008e004c030805706be447c8c8924305064b4c8e582b3238e02c43128031008e004c0b891d300f6254c2ff865480f71b5c199898e8003018402b804906be0adc023800d00620054149800100f63674a278157131e060c17481ab06560f5c31b855103ee03e405b841b093e185c167861280f7000402b8049056e011c006803100f6004c30b8e290c2607cc16183ed05ce0acc155841b01c6011203dc00100ae01241af82b7008e003424f801f02a6429c2c680070836186413182c323010006030805700920d7c15b8047001a00c4000908d00f601f424f8153214e0224003803d29060bb420d82c31906460203ec5c1008e184a03dc5c1008e184c0238031093e0a3a009c001002501861488049001a07bc11e80610046433c17384b9030243340b140618522057c024835f0062011c00680610b82423400982ab219a0602030c047006207bc309849f00c23d2c17384c5239a12e2030c4290ac646140bf40578092011c006803100c204ac06e807b079e152430982e700ad01ee0188047001a018409580dd010a23ca030c04900c2008c17385490092018401182e9008e00c402c92e72119016606e80db0fae0f3c02c890e80c301241af82b7008e003401892e701b611b484680dd03e60f3c0a6807b05be100c181831700b34b4c21480f68093011c0068031002a055492e8049058a01f402c81f325a6020c20180ad019209646da84650442032c06d80dd00c202a498f40cb87d2032c1fe820a81972244086884281930a9c0aa40ad808e012400a803100b2003492e81f300264b4c041840302aa0b1416f82b527ee119410e804d04420c1c3b1840d019209aa041c155001a020c17480cb267e02b436b92690852036c4c7857706d6075c86940cb83aa428432a80ad97560daa041c27f05ce020a02cc0470092003492e803103de07cc009805925a610a42b181b30c320a3406d817f05ce0ba48e3898f055a05747fc84ed065605cc8c78c3b246501669778612808f0eb4006943e808b085c2b84023808a00c401180ad008e07640eb800300b20d7c28340ad8062005408d856303ae000c02c83ad2731016669081f2808f3d2c05f9333049e14cc2ac8d02804702b40238059023a02b400a83bf004604b40f6830e80473da401180ca80b3257c02c40cb9ed204fc7b84059823a02b40228031002a0efc9bc81f3005a0374535802300b2148470681f9019604fc7c8402da11a43e41e7821f010e022407b883d00590476018801506ba4e6408d90d308ea0adc853858d2166054c00381ad02e902b60228031002a047451f8991025a052408d8563029e434c05c9171216602b49e1878a829f00c400a8045023a28fc0968149023610a49af825b03ae091c001830b0656036c1b0898e829337141ea8dbc825b0b745d8411d806236ea08dcf4b24b202fa02cc04711a1015e01881f31e960d7c846808702a5011613f8031002a0efc6dd8f690046015c0228f7080af00547b48031077e4e641d68dbb004607cc7a58f6d0a7205643298400808b0f542a68047042500c60f78031008a01649e69311095205240bf40518b5e3d82022c1ef00620bd40228155023a015a022c1ef075e0bd2018c051029e04b4027811b060200c400a81ef02b638cc31f80bb06ba174c8e683af0b824a642a1818b008a3d24971858e82b701440a7811b025a056c68588f2825b00c4028814f02360c04988815b1a7a4f343338015025a0ebc1ae81332392184c1e78501131d056e146812d875e092a08dc051006200541808227023604b49e69311029e0d740f7823b08ea056c28083cf01ed056e69e815b00aa0a7a0adc46b13be063c0c38832825b046c028814f0602089c1af835d006207bc108823b09e611d407b83cf01b218fc32d812d0272072a096ced1025a1794752411b80a2053c00a8301044e0d7c1ae803104a6084408d863f017a07bc11d84f308ea01a40ad411b802a00c40288227029e0c041ae82530236013c1af81ef052e08ec23a82790619046e971811b05390c3600a8f4921f2071c487856b07a60c0a136ce451f6e09b47d4429d813a0a5e4b2818713c109e62358c5a84a701449e686670062164c00a8227262238f470d8e3b087234f2113c051075e053a0adcf911efe09b472040e985860034334829d0d06129c05c945501d20a5c085c1790215053e0aa837080d3) (ReplayFast.packedGroup 6 0x37404880a5065201243b3804b0dae40042389109241620848d792ff15e9012e0248033001601fc01880dd01220ca42a4822d051a012c1b982e724fe100a025c29102be2bd480f40498066002c00184f1188a0ef2018c03105e900ce17a8f450065011e0af82910cd2129c03f800309e2041c17a8043045a02ac0739315008a0ecc074404183de000c254836f004a049a01fc24b000612a41e182e704b20bda01ec003007a13c418c90a4807b037c001804f26de447416280191c1e42940da927504b6195c36b80a5103d00e600581a4806f07444c2401d82fa073a008c00301b600cc004861301b2088c24c83a501b2184c11480790006036c02793f90b3e007468285430492004471782e88023009c51f924501fa2062004c03301b2000c06d804f004200dc0528009031a00f468281cd24ee08a41c492130a6e0abc278801109e60cfc0699485007200fc7a4942b00aa280201fc1390396039490540398d5600e4612403d806e029406d802101ee309401e86d72412243a01ec0f701b6029401086ab04b2034c1b08039a502255c4b8896512de24641ee88ec806f00cc06d80210d560364952800b00be014401b80f7121e096412892811222255c4b88919139623b201bc5cf0baa22c2019c0db00630ebc001402b89d623ca001c02b000600341b34003807200ac020843d006e12841128c8d044204c40008f611342021400182591b71000e001802b006e10942408039093a0104250813113420f34019808528aa08841128c8d1ec20004018803d0c2603dc0a380f3120500f601b802b084a010401c84a10262268404294550006432429f850f0a1a0894000914d087a40dc2fa8691051a045c14a8232806f00ac0208039087a00dc0b182fd09020dac023803d051a23cc17e803d005601040018031007210f41468691006e058c240836b008e45343eb88e51f260e3c7c0403d8072010401b816300560bf4240836b008e2a845ef925d0006453421e81ef006200f401f9331010a1f5c3d086d702d60c1c2d684e724d20b8c7038fb11f920f54553404780724cfc12a916126e900fe0188041007200dc0018aa105fa0dac479803d8a220004287850d0056120401c843d0d5607bc43c838b09aa17b407b914908ca190c2c59275025d000e06e80850072010401b80310056000c1d5918100ea51540b3400381b6447c1508002807301bc01540378056091414c836a80630bf4a1f402d851a0412013c293053607947d7402381f641aa010c24b075e0c9a00fc02707ae084a00ac18f01a9004e0f3802b002a23bc0fe832f0d1a12a44f889e30026277c65989ab0fae2704027933705a6036a009c01511de1a344f8802b03d602542a189c503e2004c12b89d10966169c5f740158a8606744e240138a86271416e898a801f3da40ac80be800b000415f866d0a2e004c002908d21f2003c8d381df03c2012400a802d0072035c303834308aa171c36b8fa4801f000412f83290a36145c288800f035a19e2007c2e70dc6471c74c84a10c4d00160098001057e19b40f982e905ce0acc12f82b5003e00140eb8003001e09048db8171048e30ec8c782850c4e09944d0878d03f5003e0eb866d0c5e0cb413283bb001d001600f8001057e07cc336851b0a2e469c0f08015000a09041048641065a065c8e5401f80020afc336801f234e0054120862f204d007e7ff81972031004e00082bf1e960ba41738013234e005417d862f204e066200ac2a5213d004e00982b700020afc7a582e705d200542a9801f049a00dc59c8a21196a016200fc1ff0331005600082bf0cda146c28b861d0c4219448a182fb049e126c3208305059d004e00082bf0332000428882bf1e960b9c174866d0a36145c0f78013234e05a417d85c70c81004e1748329039e0b9c0ff88b90776129401f84e8800300540188001002600f400f835d039e14c40258047017a4e642c18507004615944ff82e7009a4234010813b00ae090c1ca405785ce0a442a985e1022a047c165404d83de40ec17a8049817a02dc061808921dd011e02480310026000400a81cf0a6200f428380470fae136c48780310002007c01e80152732073c298850725ce4234010813b0bf615ec1e780dc8093012c00f8031000200540e78531007a004c4688049009a175c9cc850708aa008c7a78dc51f4a07a436b8021211a1b8c813404d91ae012e0188001002a007c0e78531007a004c15293990b06008c28a820e8093004c44f8001033a20c418c81911085007e01e801e808f0ba40e0403d800200f400a8031032500f600081ef05ea00c40008015039e15f42988081078e09cc00881b306ba11ec149801303de12a412586590c1a0aa42ce81c7286a0bfc17c803d0aa2011c2a9943b214a1f4c79b809d061e07a41784047839e4d5c8b594772906036c099809c807b02fc8ce826e802700040f782f50a86011c01e803100020054009835d0496099c9cc9435009214c42c185150a0e466c133825905d61b7c1ca903b049e023417f82c7099a0b442fd8ed4809314c42838127098e43e4888840d05b1011e28f803d8026000401e82c50b120a341f9403d800200ac01880150096007c14981951a79007e2c480138062000400a81ce8003000402b804906be011c018801309960c6c118828d05aa02dc30c908d003e0832009c031008e))) (q (q (ReplayFast.packedGroup 6 0x13451f8edd026a3732026c02b008e002406d80eb049e0764001801f01520adc01f8041002200142bf8071052600c427587bd1b7216ac024d215001d001600180312442010c27580051b71007e008800901b602a400f80470022002451f8026808f004400480db0152007c1744005800a22c2020c0110012036c0548003003a010c275803c807f0e2482c84e905fe477201ec0310c260262015c0110012036c0548031007a00e401582e2807b00c40158814807300240188003004e0adc09381b8804f011c0de4011846a002401881d304b20a34029802501a60044013803d024e197401a803902824004083403d81b6037402e80030a3e024201cc00901ba00c4093865d006a0504083828b00725154a359021000100e6093804914a500d601882a3030e067c4f14027804a036c05481fd13821cf2008c0d3004a014c0e9800901b6009c026824f05f20d4419c828d04ce0964001800901ba00c400880330a3e197401a81070516515445990210002108201ac003075a331a019c3f928d6086a013c02502f5004602081228017000c09080850221002600183b10012000c02781f48013000c01086ab0062002416282b70a3e12a418984f50032484ca3384bd049214bc0849257116203dc01f803d0c860af412c87f9052a04ba004c0270042096400492750062049c118800b05a2072a005c65d062d002601380330042099c12c8231001600c401c800901a601a4008863b023209c413b8eb28023009c00480d3064600cc001804f00620b841ae801121f216cc11540098072009c01980030042099c118800b0062002402a805306ba18fc2e783f900690156018863b023209c418f40098072009c01980030042099c118803100120d7431d811904ea0c7a01cc027006608c400180310202041c029835d0b660022019c0030042099c118804f006207f4197948d06ea270404e81c309121034019863b01a2173c90880a101ee03d413c830710f5009e001804f009607f44e08039004e000a01cc1fd0006013c4e0810a804f00a451f82e901a2009a005c00b1ef5007e275804a8017016401c800b003e3e42019c003065e27042448032803f000c010826704b2013c1ea801f03fa0cbca4689c1013a12242e780f70375007e1ea803100d2009410a8ed28017000c010803904ce002c02c8031017a4844093840d004a49d431f8009077e0d7408c863b1cb63d947f6854f003d00e6005805900720154197805705d20a2202bc03102f2141202ac03102f2243a01cc003009e00c4275805726d1002e010803100aa4b8c0058293051a0f541eb8fef1cb218fc782843f0315002e0018055290a143402781dd25c6008402d826724ea0724005805f069e00e407b804308d2319201cc5150a1a000c02780310b96073404380390455017e64f83508017000ca42802104ce013c0ee927514e6145c01892110c7e0494159840d001640c4952835d000208ca02dc003009e077497181710062062c1668fef087e3c1490882b31d5a050c7e140558062015495b856700b6017c1738171024e16c4069814b01ee06842668f0680bf05c4001805f0bd6034c2b9900102960344021848d013d017e018812700060084355804f017a062c2348201009609fc0b289c10a4202bc089405b80420a4c14682e707aa09fc7e1405580aa0166149805787aa3e4202ac1d9004a000c02780310316015407b890f03fa270402180570e82423c2344057800600c407b8505121e07f402789c116b20b6c1778fc280ab0094018805700b236e428280550a42484409b81ca80b33e447b683d50259015e001888f06aa0764012804f004200c43a081710dae45f4174826509d608e4458405583fa05bc2e1401d803a0372028c13d03610136296803103a613742d8805b208203bc046404b806223ca024c1cb006f09a401b40338b9e010a018c0310a92000c28f829102be00cc335820722c204a40739181000600c41f084da806700cc01880030a921104355807f09e201240ce840912564e5c4b04049806200cc001851f00fe454a019c0310882136c23386ab0006147c278803304ce132c18a8236806700c4001851f0a921974223827f05ce3dd2018c031097a02ac0198049009602e412c847709c64d2c039899b275d012e00180950a860a3495f85912642010a024c03305920124019804b01ba0d84051807f015602442648394809700cc0558021051a0e52024c03305920d840518315080600c403f800309e201240108201051a152412a90a5099a197475a81451fc9012606e84710a8100ce2a480310066080401080db01ba100c3e980a70146000c15b84bd092201fc055815f083a04a4072804900860bcc02582030172197420588cf056214ea025c003012a18542cc81c48093088c8d6403388061524055800309e200cc04a9209014609fc17382550d160db490990d312f60382019c7470065011e06d83ef01b900ce03f800309e2429417388cf0cba09fc01981451f7900ce32e804a806300cc17a80030062010c032807f09e208b425487670a921974023828d05520b8c40a863b08a6233c0ce80c71f95011e17a800309521524018804300ca1d9c03f84f1045a06fc02480a504ce011a025c8cf1d2d012632e800309e2041c36b831504ee0c1c2668eb6806308b403f829102be00cc005825d0062) (ReplayFast.packedGroup 5 0x73c062833e8023001400580090006010c00c82a5206e003c1b68003009e0024021801909ea092c0088077001e002c0fe84a9013a001401881af09563c6427f8fbf069648d47ce8151036d0046007800b000600240fe904306ea116c021833e801f002c0028009065e021499887d72226000c021848c8017002400184bf001602143eb80288017002425f8003012a17dc0fe84a9013a0014028832f006202f4005860b05521834007804f138200a41748a3f008601dc06880cd002609b40d78191028a10c4749400f800a000c0fe84a900a2036c0e782bb00860db4275850d0a1e02a42fa400b800a000c00481fd09520144010800b04960eb4001400980060024025828d0a8600841d682d68017007430c4009800a00c4001800901ba00840258259017240e404f80250a3e00bc81a81270842003a004c04b000a00c40018009017240e411a81d3004a034c87f800b01a24b5c10292a50a3e00bc0938035001f00dc76d400b800a000c00480b9004a074c81c90ff01a608d4018800b09ea003c162851f0246117a007c031024e00d436f400b800a002405c81d30006009481c90ff046a00c415b8127006a22ca004c03100060a9407d825909c611dc211846d05c2173c0108359232600ca002c0310012036c06e805d000a02ec01d800b003a184c0078011007a0b240344011801e002406d80dd00ba00c400280bb0076002c0e78003003a010c15b80f70c2602f40b28085013a122c05789c305921c52007c00901b6037402e8031000a02ec01d800b039e000c00e8043057603dc309806d22fe16cc395801102060a1c1978085270a122c4c484631b51002e00480db0062001406e805d00da45fc05d85b30006002c00782c9003e0bac00882b70576493c081809d23c649d432e81d1004d007e00f800f059200141ca401f801e0a34829801e804f3b0c6ca8ecb1e1a07a4210401f80120374018800f005a036c02e800500da16cc08180448023030409a8062801f012c00582e919360ce2005c00901b6037402e8031000a01b48bf800f00164e0c13f8038801f002406d80dd00ba00c4002806d06b20964146925f00d21caa005c00901b6037402e8031000a01b405d8003147e251c01382bb23c5001600f802b008e000c15b80050012036c0548031024a0984160804101ba1f4c008800b09d608fc6dc85ab26d24714024400b80560014001801f056e002406d80a9006204940b0826101da004451f80430576011c1d3852d001602fc00782930a0d002e01880031b72002c87180950c1e02d2002c003003e0adc023802b0022002406d80a901d600fc395824f00820764002829307aa)) (q (ReplayFast.packedGroup 4 0xc000868f11a21ab422a84d511a9001600188a48003000c00480010026001414882a5001e234488388d7109245442068375021e01ac00b86ab04ce0054316931711aa11ac10c88030f5e03fc64d88e90e3a21840d1886e802f000c148800520a6441a00ac00900020b0c7c4400f831e002414889eb000f0fc44ec400180060a448838003000211d415290370026003c00381c9002e21bc0018861000608ba000c003031e0a9481c8291131600040f1401380060b1469e400f80060b1414882a519b6003a008c0031181001e93a8005800a000c14880071389003e168865d024e3b6a004c0030022003c004807f072d0046004807f21e6003e00180110d56002403f84c909960ed41ff8093055e092c990800f0c76006c23983091c210046004807f00221324265800301260a342398e1480230044004807f21e50046004807f00060e5a007c28d06b2025419e847702aa195c8ea400980120a34829800b8006441a004c005138a000c003c1a71091001600a8003800a000c004815d03fa12a4005800f00260044275854b19360cac003804f0352036c05491a708ea02e420d8d3100cd004e007800b00120cbc00285cf039a008a008c009001600140018043003211d4008925f004a0b92008c0030086003c0058005001207f425480510022) (q (ReplayFast.packedGroup 3 0xc0028bd107e22ec2002c1a70001000e000819b01360024000896d07e22562000c00311820024001800102da22da000c00500fe000c49d8000800b000400189768003000c00288a508da000c4608003000221241ff88d511ae004c99f88c9002200344638cb324ea222a000c0090002000c46888d70bae0044007800b09aa3fe446a886f0b460c7464a84b1001a231a005c1770015003e001800f11ad004600084b4800b0044002800303de0e2c46b40138012000c00988d08023002400188d1000a0ffc00880138d5a2352008c003112e000400181ef002212a417088c9272e231a008c0110012000c1f4400f8012) (ReplayFast.packedGroup 0 0x80090006446c0008003031e001a001c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30522 : (runProg 6 (evenMask 217) (s30522,get4 s30522 0) p30522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h40 h60 h66 h76 h80 h84 h88 h95 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30522 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4522 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2051 40),Z5788,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2852 40),Z6906,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z283,Z4829,Z283,Z283⟩,⟨Z1344,Z5457,Z1344,Z1344⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5907 u24 24) u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3198,(R (R Z7231 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z5083 u84 84),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1494 93),Z5557,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6414,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3455,Z7382,Z3455,Z3455⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z5199 u84 84),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5681 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2675 u124 124),Z6762,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3799,(R (R Z7657 u24 24) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4714,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R Z5377 u84 84),Z1128,Z1128⟩,⟨(R Z2158 u34 34),Z5809,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u113 Z2933 113),Z7066,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z325,Z4852,Z325,Z325⟩,⟨Z1380,Z5480,Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z7272,Z3258,Z3258⟩⟩,⟨⟨Z558,Z5117,Z558,Z558⟩,⟨(R u93 Z1527 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6476 u24 24) u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3536,(R (R Z7505 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z5232 u60 60) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u98 Z1846 98),Z5721,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2748,Z6795,Z2748,Z2748⟩,⟨Z3875,(R (R Z7682 u24 24) u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4775,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),(R Z5398 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2211,(R Z5827 u103 103),Z2211,Z2211⟩,⟨(R Z2998 u124 124),(R (R Z7114 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1408 u95 95),(R (R Z5507 u60 60) u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2360 109),Z6154,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3292,Z7315,Z3292,Z3292⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z5149 u103 103),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1566 29),(R Z5627 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,Z6578,Z2575,Z2575⟩,⟨Z3613,Z7558,Z3613,Z3613⟩⟩,⟨⟨Z927,Z5262,Z927,Z927⟩,⟨(R u40 Z1940 40),Z5739,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2776,(R (R Z6823 u24 24) u88 88),Z2776,Z2776⟩,⟨(R (R Z4038 u60 60) u124 124),Z7718,(R (R Z4038 u60 60) u124 124),(R (R Z4038 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4796 u60 60) u84 84) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5419,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,Z5853,Z2239,Z2239⟩,⟨(R Z3050 u124 124),Z7181,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5062,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5534 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2409 109),Z6268,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z7347,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5175 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u98 Z1752 98),Z5652,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2613 113),Z6730,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,Z7617,Z3707,Z3707⟩⟩,⟨⟨(R Z985 u84 84),Z5299,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z2032 40),Z5760,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2817,Z6851,Z2817,Z2817⟩,⟨(R Z4254 u84 84),Z7819,(R Z4254 u84 84),(R Z4254 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1091,Z1091⟩,⟨(R u40 Z2056 40),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2867,(R (R Z6973 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z293,Z4834,Z293,Z293⟩,⟨Z1348,Z5464,Z1348,Z1348⟩,⟨(R u45 Z2308 45),Z5974,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3207,(R (R Z7235 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z512,Z5093,Z512,Z512⟩,⟨(R u93 Z1498 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),Z6426,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,Z7389,Z3462,Z3462⟩⟩,⟨⟨(R u16 Z779 16),(R Z5204 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5694,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6767 u24 24) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3829,(R (R Z7669 u24 24) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4752 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1141,(R Z5383 u84 84),Z1141,Z1141⟩,⟨Z2175,Z5813,Z2175,Z2175⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨Z332,Z4858,Z332,Z332⟩,⟨Z1384,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1384,Z1384⟩,⟨Z2329,Z6060,Z2329,Z2329⟩,⟨(R Z3263 u95 95),Z7277,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z562 u76 76),Z5133,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3542,(R (R Z7509 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5242,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1853,(R Z5725 u103 103),Z1853,Z1853⟩,⟨Z2757,Z6801,Z2757,Z2757⟩,⟨Z3879,Z7698,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4781 u60 60) u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1190,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1190,Z1190⟩,⟨Z2219,(R Z5831 u103 103),Z2219,Z2219⟩,⟨(R Z3022 u60 60),Z7138,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4891 u60 60) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1413,Z5515,Z1413,Z1413⟩,⟨(R u109 Z2364 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3299,Z7325,Z3299,Z3299⟩⟩,⟨⟨(R u12 Z580 12),(R Z5157 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,(R Z5631 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6630,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3619,(R (R Z7571 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R (R Z5274 u60 60) u124 124),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨Z1960,Z5743,Z1960,Z1960⟩,⟨Z2781,(R (R Z6827 u24 24) u88 88),Z2781,Z2781⟩,⟨Z4146,Z7727,Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z244,Z4804,Z244,Z244⟩,⟨Z1307,Z5433,Z1307,Z1307⟩,⟨Z2243,(R (R Z5860 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7186,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),Z5067,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5538,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2421 109),Z6288,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,Z7351,Z3335,Z3335⟩⟩,⟨⟨Z696,(R (R Z5184 u60 60) u124 124),Z696,Z696⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z5660 u60 60) u124 124),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2617 113),Z6742,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,(R (R Z7634 u24 24) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z992,Z5305,Z992,Z992⟩,⟨(R u40 Z2036 40),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2828,Z6865,Z2828,Z2828⟩,⟨(R Z4306 u84 84),Z7832,(R Z4306 u84 84),(R Z4306 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4630 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1114,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1114,Z1114⟩,⟨(R u109 Z2115 109),Z5798,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2888 u88 88),(R (R Z6979 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4841 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1355,(R (R Z5470 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3216,Z7242,Z3216,Z3216⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5099 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),Z5573,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R (R Z7489 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5213,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u40 Z1825 40),Z5701,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2708 113),Z6773,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3854,(R (R Z7674 u24 24) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4760 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R Z5388 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z2182 98),(R Z5818 u103 103),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2982,Z7092,Z2982,Z2982⟩⟩,⟨⟨Z347,Z4869,Z347,Z347⟩,⟨Z1390,(R (R Z5496 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u45 Z2335 45),Z6080,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3268,Z7286,Z3268,Z3268⟩⟩,⟨⟨(R u12 Z568 12),Z5139,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1535 93),(R Z5609 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z6492 u24 24) u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3572,Z7516,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1860 98),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2768,Z6807,Z2768,Z2768⟩,⟨Z3883,Z7702,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z4788 u84 84),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5411 u84 84),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2224,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2224,Z2224⟩,⟨Z3038,Z7154,Z3038,Z3038⟩⟩,⟨⟨Z380,(R (R Z4898 u60 60) u124 124),Z380,Z380⟩,⟨Z1418,Z5521,Z1418,Z1418⟩,⟨(R u45 Z2384 45),Z6216,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3306,(R (R Z7336 u24 24) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z5163,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R Z5640 u60 60) u124 124),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3645,(R (R Z7575 u24 24) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z959,(R (R Z5282 u60 60) u124 124),Z959,Z959⟩,⟨(R Z1974 u104 104),(R (R Z5747 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,Z6833,Z2785,Z2785⟩,⟨(R (R Z4178 u60 60) u124 124),Z7777,(R (R Z4178 u60 60) u124 124),(R (R Z4178 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z262,Z4811,Z262,Z262⟩,⟨Z1323,Z5438,Z1323,Z1323⟩,⟨(R u12 Z2255 12),Z5865,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3158,Z7209,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z471 12),Z5071,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1474 29),Z5547,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R (R Z6356 u24 24) u88 88),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3352,Z7365,Z3352,Z3352⟩⟩,⟨⟨(R Z720 u80 80),Z5189,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1770,(R (R Z5669 u60 60) u124 124),Z1770,Z1770⟩,⟨(R Z2649 u60 60),(R (R Z6752 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3735,(R (R Z7639 u24 24) u88 88),Z3735,Z3735⟩⟩,⟨⟨Z999,(R (R Z5310 u60 60) u124 124),Z999,Z999⟩,⟨(R u40 Z2040 40),(R (R Z5776 u60 60) u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2837 u103 103),Z6869,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨(R (R Z4358 u60 60) u124 124),Z7845,(R (R Z4358 u60 60) u124 124),(R (R Z4358 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4682 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1119 u24 24),(R Z5371 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2128 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7054,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z309,Z4848,Z309,Z309⟩,⟨Z1359,Z5475,Z1359,Z1359⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7247,Z3237,Z3237⟩⟩,⟨⟨Z554,Z5111,Z554,Z554⟩,⟨(R u29 Z1507 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z7496,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z787 16),Z5220,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u40 Z1835 40),Z5712,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2720 113),Z6777,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3866,(R (R Z7678 u24 24) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4765 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2198,(R Z5823 u103 103),Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R (R Z7107 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4874,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1400,Z5502,Z1400,Z1400⟩,⟨(R u109 Z2356 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3278,(R (R Z7308 u24 24) u88 88),Z3278,Z3278⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5144,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1555 29),Z5621,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z6520,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,Z7549,Z3589,Z3589⟩⟩,⟨⟨Z883,Z5258,Z883,Z883⟩,⟨(R u109 Z1905 109),Z5734,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z6817,Z2772,Z2772⟩,⟨Z3935,Z7713,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R Z4792 u84 84),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z5846,Z2235,Z2235⟩,⟨(R Z3046 u124 124),Z7159,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5057 u84 84),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1425 12),Z5528,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2395 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3313 u124 124),(R (R Z7340 u24 24) u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R Z5647 u60 60) u124 124),(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2603 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,Z7582,Z3675,Z3675⟩⟩,⟨⟨Z980,(R (R (R Z5289 u60 60) u103 103) u124 124),Z980,Z980⟩,⟨(R u40 Z1987 40),(R (R Z5751 u60 60) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2796,Z6837,Z2796,Z2796⟩,⟨Z4214,Z7783,Z4214,Z4214⟩⟩⟩,⟨⟨⟨Z276,Z4822,Z276,Z276⟩,⟨Z1333,Z5442,Z1333,Z1333⟩,⟨Z2270,(R (R Z5869 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3181,Z7216,Z3181,Z3181⟩⟩,⟨⟨Z491,(R Z5079 u84 84),Z491,Z491⟩,⟨(R u93 Z1486 93),Z5552,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z6388,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3385,Z7378,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z729 16),(R Z5194 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1799,Z5674,Z1799,Z1799⟩,⟨(R Z2653 u60 60),Z6758,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3767,(R (R Z7653 u24 24) u88 88),Z3767,Z3767⟩⟩,⟨⟨Z1009,(R Z5323 u84 84),Z1009,Z1009⟩,⟨(R u40 Z2045 40),(R (R Z5783 u60 60) u124 124),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2841,Z6874,Z2841,Z2841⟩,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4534,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R Z5335 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2052 40),(R Z5790 u103 103),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2854 40),(R (R Z6947 u24 24) u88 88),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z287,(R Z4830 u103 103),Z287,Z287⟩,⟨Z1345,Z5459,Z1345,Z1345⟩,⟨(R (R Z2293 u76 76) u124 124),Z5962,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3199,(R (R Z7232 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z5084 u84 84),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1495 93),(R Z5560 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6416,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3456,Z7383,Z3456,Z3456⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z5200 u84 84) u103 103),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5682 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6763,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3800,(R (R Z7658 u24 24) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4722 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,(R Z5378 u84 84),Z1131,Z1131⟩,⟨Z2159,Z5810,Z2159,Z2159⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z328,Z4854,Z328,Z328⟩,⟨Z1381,(R Z5482 u103 103),Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3259 u95 95),Z7273,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R Z559 u76 76),Z5118,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3538,(R (R Z7506 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u16 Z792 16),Z5234,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u98 Z1847 98),(R (R Z5722 u60 60) u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2749,Z6797,Z2749,Z2749⟩,⟨Z3876,(R (R Z7683 u24 24) u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z139,(R Z4776 u103 103),Z139,Z139⟩,⟨Z1174,(R Z5399 u84 84),Z1174,Z1174⟩,⟨Z2212,(R Z5828 u103 103),Z2212,Z2212⟩,⟨Z2999,Z7119,Z2999,Z2999⟩⟩,⟨⟨(R u40 Z357 40),(R Z4882 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1409 u95 95),Z5508,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2361 109),Z6156,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3293,Z7316,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5152,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1567 29),(R Z5628 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6586,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,Z7562,Z3614,Z3614⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z5264,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R Z1949 u34 34),(R (R Z5740 u60 60) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2777,(R (R Z6824 u24 24) u88 88),Z2777,Z2777⟩,⟨(R Z4126 u84 84),Z7719,(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4797 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5425,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R (R Z5854 u60 60) u124 124),Z2240,Z2240⟩,⟨Z3051,Z7183,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z441 65),Z5063,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5535,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2411 109),Z6270,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z7348,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5178,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u98 Z1755 98),(R Z5655 u103 103),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2614 113),Z6734,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3710,Z7618,Z3710,Z3710⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5300 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z2033 40),(R Z5762 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2818,Z6853,Z2818,Z2818⟩,⟨(R Z4294 u84 84),Z7821,(R Z4294 u84 84),(R Z4294 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4606,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5352 u84 84),Z1095,Z1095⟩,⟨(R u45 Z2084 45),(R Z5794 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R (R Z6975 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z4835 u60 60) u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1349,(R Z5465 u103 103),Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z5978,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3208,(R (R Z7236 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z513 12),Z5096,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R u93 Z1499 93) u95 95),(R Z5564 u103 103),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u49 Z2505 49),Z6432,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,Z7391,Z3464,Z3464⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1818,(R (R Z5695 u60 60) u124 124),Z1818,Z1818⟩,⟨(R (R Z2680 u84 84) u124 124),Z6768,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3830,(R (R Z7670 u24 24) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4755,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R Z5385 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z2176 98),(R (R Z5814 u60 60) u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2965,Z7088,Z2965,Z2965⟩⟩,⟨⟨Z334,Z4863,Z334,Z334⟩,⟨Z1385,Z5489,Z1385,Z1385⟩,⟨(R u45 Z2331 45),Z6066,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3264,Z7278,Z3264,Z3264⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5135 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1532 93),Z5601,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3563,(R (R Z7510 u24 24) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5244 u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1854,(R Z5726 u103 103),Z1854,Z1854⟩,⟨Z2762,Z6803,Z2762,Z2762⟩,⟨Z3880,Z7699,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4784 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1193,(R Z5408 u84 84),Z1193,Z1193⟩,⟨Z2220,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2220,Z2220⟩,⟨(R Z3023 u60 60),Z7139,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u40 Z366 40),Z4894,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1414,Z5516,Z1414,Z1414⟩,⟨(R u109 Z2365 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3300,Z7328,Z3300,Z3300⟩⟩,⟨⟨(R u12 Z581 12),Z5160,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u16 Z1625 16),Z5633,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2586 49),Z6660,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3620,(R (R Z7572 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z936,Z5278,Z936,Z936⟩,⟨(R u98 Z1967 98),(R (R Z5744 u60 60) u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2782,(R (R Z6828 u24 24) u88 88),Z2782,Z2782⟩,⟨Z4150,Z7730,Z4150,Z4150⟩⟩⟩,⟨⟨⟨Z247,Z4808,Z247,Z247⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨(R u12 Z2246 12),(R (R Z5861 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7203 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z455,Z5068,Z455,Z455⟩,⟨(R u29 Z1469 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),Z6350,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,Z7352,Z3337,Z3337⟩⟩,⟨⟨Z714,Z5186,Z714,Z714⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5662,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2626,Z6743,Z2626,Z2626⟩,⟨Z3722,(R (R Z7636 u24 24) u88 88),Z3722,Z3722⟩⟩,⟨⟨Z993,(R (R Z5307 u60 60) u124 124),Z993,Z993⟩,⟨(R u40 Z2037 40),(R Z5767 u103 103),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2831,Z6866,Z2831,Z2831⟩,⟨Z4326,Z7834,Z4326,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4633 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1116 u24 24),(R Z5368 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2116 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6980 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z299 u66 66),Z4844,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1356,Z5471,Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z5996,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3232,Z7243,Z3232,Z3232⟩⟩,⟨⟨Z531,(R Z5107 u103 103),Z531,Z531⟩,⟨(R u29 Z1504 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z7490,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5217,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1826,(R (R Z5702 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2713 113),Z6774,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3855,(R (R Z7675 u24 24) u88 88),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R Z5389 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2185,(R Z5819 u103 103),Z2185,Z2185⟩,⟨Z2990,Z7093,Z2990,Z2990⟩⟩,⟨⟨(R Z348 u103 103),Z4871,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1394,Z5499,Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z6090,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3272,Z7287,Z3272,Z3272⟩⟩,⟨⟨(R u12 Z569 12),(R Z5140 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1536 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,Z7518,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5254,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,(R Z5730 u103 103),Z1864,Z1864⟩,⟨Z2769,Z6809,Z2769,Z2769⟩,⟨Z3884,Z7703,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4789 u84 84),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R (R Z5412 u60 60) u84 84) u124 124),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2225,(R (R Z5840 u60 60) u124 124),Z2225,Z2225⟩,⟨Z3042,Z7155,Z3042,Z3042⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4899,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u12 Z1419 12),(R Z5524 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2385 45),Z6222,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3310,(R (R Z7337 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u12 Z585 12),(R Z5166 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R Z5644 u60 60) u124 124),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u49 Z2590 49),Z6690,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3647,(R (R Z7576 u24 24) u88 88),Z3647,Z3647⟩⟩,⟨⟨Z960,Z5283,Z960,Z960⟩,⟨(R u40 Z1978 40),Z5748,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2786,Z6834,Z2786,Z2786⟩,⟨Z4182,Z7778,Z4182,Z4182⟩⟩⟩,⟨⟨⟨Z263,Z4816,Z263,Z263⟩,⟨Z1327,Z5439,Z1327,Z1327⟩,⟨(R u12 Z2260 12),(R (R Z5866 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3169,Z7210,Z3169,Z3169⟩⟩,⟨⟨(R u12 Z472 12),(R Z5073 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1477 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6360,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3353,Z7368,Z3353,Z3353⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5190 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1786,Z5671,Z1786,Z1786⟩,⟨(R Z2650 u60 60),Z6753,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3739,(R (R Z7640 u24 24) u88 88),Z3739,Z3739⟩⟩,⟨⟨Z1003,(R (R Z5311 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u40 Z2042 40),(R (R Z5780 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2838 u103 103),Z6871,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4698 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1120,(R Z5372 u84 84),Z1120,Z1120⟩,⟨(R Z2133 u97 97),Z5805,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2895 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z310,Z4849,Z310,Z310⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z6034,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,Z7259,Z3242,Z3242⟩⟩,⟨⟨Z555,(R (R Z5112 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1508 29),Z5579,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,Z7500,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5225,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u40 Z1836 40),(R (R Z5714 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2726 113),Z6778,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3868,(R (R Z7679 u24 24) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4768 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1170 u24 24),(R (R Z5395 u84 84) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2199,(R Z5824 u103 103),Z2199,Z2199⟩,⟨(R Z2995 u124 124),(R (R Z7109 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4877 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1402,(R (R Z5503 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2357 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3279,Z7309,Z3279,Z3279⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5145 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1556 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6524,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3591,Z7551,Z3591,Z3591⟩⟩,⟨⟨Z894,Z5259,Z894,Z894⟩,⟨(R u109 Z1906 109),(R (R Z5735 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,(R (R Z6818 u24 24) u88 88),Z2773,Z2773⟩,⟨(R Z3985 u84 84),Z7715,(R Z3985 u84 84),(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4793 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,(R (R Z5847 u60 60) u124 124),Z2236,Z2236⟩,⟨(R Z3047 u124 124),Z7160,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5058,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1427 12),(R (R Z5529 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2396 45),Z6252,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3314,(R (R Z7341 u24 24) u88 88),Z3314,Z3314⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5171 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z6720,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3684,Z7585,Z3684,Z3684⟩⟩,⟨⟨Z981,(R Z5291 u103 103),Z981,Z981⟩,⟨Z1996,Z5752,Z1996,Z1996⟩,⟨Z2797,Z6838,Z2797,Z2797⟩,⟨Z4234,Z7784,Z4234,Z4234⟩⟩⟩,⟨⟨⟨Z277,(R (R Z4823 u60 60) u124 124),Z277,Z277⟩,⟨Z1335,Z5449,Z1335,Z1335⟩,⟨Z2273,(R (R Z5870 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3182,Z7220,Z3182,Z3182⟩⟩,⟨⟨Z492,(R (R Z5080 u84 84) u103 103),Z492,Z492⟩,⟨(R u93 Z1487 93),Z5554,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6392,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3434,Z7379,Z3434,Z3434⟩⟩,⟨⟨Z750,(R Z5196 u84 84),Z750,Z750⟩,⟨Z1800,Z5675,Z1800,Z1800⟩,⟨(R Z2654 u60 60),Z6759,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3793,(R (R Z7654 u24 24) u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1042,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1042,Z1042⟩,⟨(R u40 Z2046 40),Z5785,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2843 40),Z6875,(R u40 Z2843 40),(R u40 Z2843 40)⟩,(R (R Z4458 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4538,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R Z5345 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2053 40),(R Z5791 u103 103),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2857 40),(R (R Z6959 u24 24) u88 88),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z288,Z4831,Z288,Z288⟩,⟨Z1346,Z5460,Z1346,Z1346⟩,⟨(R (R Z2294 u76 76) u124 124),Z5964,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3205,(R (R Z7233 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R (R Z5085 u60 60) u84 84) u124 124),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1496 93),(R Z5561 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,Z7384,Z3458,Z3458⟩⟩,⟨⟨(R Z776 u95 95),(R Z5202 u84 84),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2677 u84 84),Z6765,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3811,(R (R Z7667 u24 24) u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4726 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1139,Z1139⟩,⟨(R u98 Z2164 98),(R (R Z5811 u60 60) u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2939 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z329,(R (R Z4856 u60 60) u124 124),Z329,Z329⟩,⟨Z1382,(R Z5483 u103 103),Z1382,Z1382⟩,⟨(R u109 Z2326 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u95 95),Z7274,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z560 u76 76),Z5122,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1529 93),Z5586,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3539,(R (R Z7507 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u16 Z793 16),Z5236,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u98 Z1848 98),Z5723,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2750,Z6799,Z2750,Z2750⟩,⟨Z3877,(R (R Z7684 u24 24) u88 88),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z141,Z4779,Z141,Z141⟩,⟨Z1186,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1186,Z1186⟩,⟨Z2217,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2217,Z2217⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨(R u40 Z360 40),Z4884,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1411 u95 95),Z5509,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2362 109),Z6170,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3294,Z7317,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z5154 u60 60) u124 124),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z6588,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3615,(R (R Z7567 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5265 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u98 Z1956 98),Z5741,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2779,(R (R Z6825 u24 24) u88 88),Z2779,Z2779⟩,⟨Z4130,Z7722,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4798 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z5426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,(R (R Z5857 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7184,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z5064,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5536,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2412 109),Z6282,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,Z7349,Z3325,Z3325⟩⟩,⟨⟨Z671,Z5179,Z671,Z671⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5658,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2615 113),Z6735,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3713,Z7620,Z3713,Z3713⟩⟩,⟨⟨Z988,Z5303,Z988,Z988⟩,⟨(R u40 Z2034 40),(R Z5763 u103 103),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2820,Z6855,Z2820,Z2820⟩,⟨(R Z4298 u84 84),Z7828,(R Z4298 u84 84),(R Z4298 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4610 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z5357 u84 84),Z1101,Z1101⟩,⟨(R u45 Z2090 45),Z5796,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2871,(R (R Z6976 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z295 u66 66),Z4838,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1353,Z5466,Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z5980,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7239,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z518 12),Z5097,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1500,Z5567,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7393,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z781 16),Z5210,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u40 Z1823 40),(R (R Z5699 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2681,Z6770,Z2681,Z2681⟩,⟨Z3843,(R (R Z7671 u24 24) u88 88),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4757,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R Z5386 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z2177 98),(R (R Z5815 u60 60) u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2970 u60 60),Z7089,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z340,(R (R Z4865 u60 60) u124 124),Z340,Z340⟩,⟨Z1388,(R (R Z5491 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2332 45),Z6074,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3266,Z7279,Z3266,Z3266⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5137,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1533 93),Z5603,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,(R (R Z7511 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5245,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1858 98),(R Z5727 u103 103),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2763,Z6805,Z2763,Z2763⟩,⟨Z3881,Z7700,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z164,(R Z4786 u84 84),Z164,Z164⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R (R Z5409 u60 60) u84 84) u124 124),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2222,(R Z5833 u103 103),Z2222,Z2222⟩,⟨(R Z3024 u60 60),Z7143,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R (R Z4895 u60 60) u124 124),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1415,(R (R Z5518 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2382,Z6192,Z2382,Z2382⟩,⟨Z3304,(R (R Z7332 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z5161,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R Z1628 u24 24),(R (R Z5635 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2587 49),Z6662,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3642,(R (R Z7573 u24 24) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z941,Z5279,Z941,Z941⟩,⟨(R u98 Z1968 98),Z5745,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2783,Z6830,Z2783,Z2783⟩,⟨Z4170,Z7731,Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z255,Z4809,Z255,Z255⟩,⟨Z1321,(R Z5435 u103 103),Z1321,Z1321⟩,⟨(R u12 Z2249 12),(R (R Z5863 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7204,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z459,Z5069,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5541,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,(R (R Z6353 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3339,Z7363,Z3339,Z3339⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5187 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z5664 u103 103),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2628,Z6746,Z2628,Z2628⟩,⟨Z3729,(R (R Z7637 u24 24) u88 88),Z3729,Z3729⟩⟩,⟨⟨Z997,Z5308,Z997,Z997⟩,⟨(R u40 Z2038 40),(R (R Z5771 u60 60) u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2834 u103 103),Z6867,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z4330,Z7837,Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1117 u24 24),(R Z5369 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2121 109),Z5801,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6981 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z4845,Z300,Z300⟩,⟨Z1357,Z5472,Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z6004,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3234,Z7245,Z3234,Z3234⟩⟩,⟨⟨Z550,Z5109,Z550,Z550⟩,⟨(R u29 Z1505 29),Z5576,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,Z7492,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z785 16),Z5218,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1827,Z5704,Z1827,Z1827⟩,⟨(R u113 Z2714 113),Z6775,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3857,(R (R Z7676 u24 24) u88 88),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z5392 u84 84) u103 103),Z1148,Z1148⟩,⟨Z2189,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2189,Z2189⟩,⟨Z2991,(R (R Z7095 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z349 u103 103),Z4872,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1395,(R (R Z5500 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3273,Z7288,Z3273,Z3273⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5141,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1552,Z5616,Z1552,Z1552⟩,⟨(R u113 Z2553 113),Z6508,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,Z7533,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5255 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1869 u104 104),(R Z5731 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2770,Z6812,Z2770,Z2770⟩,⟨Z3885,Z7704,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4790 u84 84),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1200 u95 95),(R Z5413 u84 84),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2231,Z5843,Z2231,Z2231⟩,⟨Z3043,Z7156,Z3043,Z3043⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4901 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u12 Z1421 12),Z5526,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2393 45),Z6224,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3311 u124 124),(R (R Z7338 u24 24) u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u12 Z589 12),(R Z5167 u103 103),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R Z1655 u80 80) u95 95),Z5645,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u49 Z2591 49),Z6694,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3649,(R (R Z7577 u24 24) u88 88),Z3649,Z3649⟩⟩,⟨⟨Z962,(R Z5286 u103 103),Z962,Z962⟩,⟨(R u40 Z1983 40),Z5749,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2787,Z6835,Z2787,Z2787⟩,⟨(R Z4190 u84 84),Z7781,(R Z4190 u84 84),(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨Z267,(R Z4818 u103 103),Z267,Z267⟩,⟨Z1328,(R (R Z5440 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z2263 u60 60),(R (R Z5867 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3171,Z7212,Z3171,Z3171⟩⟩,⟨⟨(R u12 Z475 12),(R Z5075 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1483 29),Z5550,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2467,Z6374,Z2467,Z2467⟩,⟨Z3357,Z7369,Z3357,Z3357⟩⟩,⟨⟨Z722,(R (R Z5191 u60 60) u124 124),Z722,Z722⟩,⟨Z1788,(R Z5672 u103 103),Z1788,Z1788⟩,⟨Z2651,Z6755,Z2651,Z2651⟩,⟨Z3756,(R (R Z7641 u24 24) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z1004,(R Z5318 u84 84),Z1004,Z1004⟩,⟨(R u40 Z2043 40),Z5781,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2839 u103 103),Z6872,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨Z88,Z4702,Z88,Z88⟩,⟨(R Z1121 u24 24),(R (R Z5374 u84 84) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2136,Z5807,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z7059,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4850,Z320,Z320⟩,⟨Z1368,Z5477,Z1368,Z1368⟩,⟨(R u109 Z2322 109),Z6036,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,Z7260,Z3245,Z3245⟩⟩,⟨⟨Z556,Z5114,Z556,Z556⟩,⟨(R u29 Z1509 29),Z5580,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,(R (R Z7501 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z5227 u103 103),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u40 Z1837 40),(R Z5717 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2731,Z6793,Z2731,Z2731⟩,⟨Z3873,(R (R Z7680 u24 24) u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4772,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),(R (R Z5396 u84 84) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2204,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2204,Z2204⟩,⟨(R Z2996 u124 124),(R (R Z7111 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z353,(R Z4878 u103 103),Z353,Z353⟩,⟨Z1406,Z5505,Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z6134,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3280,Z7313,Z3280,Z3280⟩⟩,⟨⟨(R u12 Z574 12),Z5147,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1557 29),Z5623,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),Z6528,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3594,Z7552,Z3594,Z3594⟩⟩,⟨⟨Z906,(R Z5260 u103 103),Z906,Z906⟩,⟨(R (R Z1920 u97 97) u103 103),Z5737,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2774,(R (R Z6820 u24 24) u88 88),Z2774,Z2774⟩,⟨(R Z3986 u84 84),Z7716,(R Z3986 u84 84),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4794 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z5417 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,(R (R Z5850 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z3048 u124 124),(R (R Z7176 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5060,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1430 12),Z5531,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2397 45),Z6258,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3315 u124 124),Z7344,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5173,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 Z1749 98),(R (R Z5650 u60 60) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2605 113),Z6722,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3689,Z7586,Z3689,Z3689⟩⟩,⟨⟨(R Z983 u84 84),Z5294,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2003,(R (R Z5758 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2807,Z6849,Z2807,Z2807⟩,⟨(R (R Z4242 u60 60) u124 124),Z7785,(R (R Z4242 u60 60) u124 124),(R (R Z4242 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z281,Z4825,Z281,Z281⟩,⟨Z1336,(R (R Z5451 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2279,Z5871,Z2279,Z2279⟩,⟨Z3183,(R (R Z7227 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z495,(R Z5081 u84 84),Z495,Z495⟩,⟨(R u93 Z1488 93),Z5555,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2484 u80 80),(R (R Z6402 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3451,Z7380,Z3451,Z3451⟩⟩,⟨⟨Z768,(R Z5197 u84 84),Z768,Z768⟩,⟨Z1801,Z5676,Z1801,Z1801⟩,⟨Z2660,Z6760,Z2660,Z2660⟩,⟨Z3794,(R (R Z7655 u24 24) u88 88),Z3794,Z3794⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5325 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2049 40),(R (R Z5786 u60 60) u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2846 40),Z6877,(R u40 Z2846 40),(R u40 Z2846 40)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4542 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R Z5347 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2055 40),(R Z5792 u103 103),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2862 u24 24),(R (R Z6971 u24 24) u88 88),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z289,Z4833,Z289,Z289⟩,⟨Z1347,(R (R Z5461 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u45 Z2301 45),Z5966,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,(R (R Z7234 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z5090,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1497 93),(R Z5562 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z6424,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,Z7386,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z5203 u84 84),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R Z1815 u97 97),Z5688,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6766,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3823,(R (R Z7668 u24 24) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4751,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R Z5381 u84 84),Z1140,Z1140⟩,⟨Z2166,Z5812,Z2166,Z2166⟩,⟨Z2942,Z7084,Z2942,Z2942⟩⟩,⟨⟨Z331,Z4857,Z331,Z331⟩,⟨Z1383,(R Z5484 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u95 95),Z7275,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5124 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,(R (R Z7508 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z5238,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1852,Z5724,Z1852,Z1852⟩,⟨Z2754,Z6800,Z2754,Z2754⟩,⟨Z3878,(R (R Z7686 u24 24) u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4780,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1187,(R Z5403 u84 84),Z1187,Z1187⟩,⟨Z2218,(R Z5830 u103 103),Z2218,Z2218⟩,⟨(R Z3020 u60 60),Z7124,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R (R Z4886 u60 60) u124 124),(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨(R Z1412 u95 95),(R Z5513 u103 103),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2363 109),Z6180,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3298,(R (R Z7320 u24 24) u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u12 Z579 12),Z5156,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1569 29),(R Z5630 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),Z6594,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3617,(R (R Z7569 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z5266,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u98 Z1957 98),Z5742,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2780,(R (R Z6826 u24 24) u88 88),Z2780,Z2780⟩,⟨Z4138,Z7723,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5429,Z1304,Z1304⟩,⟨Z2242,Z5859,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7185,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5065 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5537,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2420 109),Z6284,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,Z7350,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5180 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5659,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2616 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3716,Z7622,Z3716,Z3716⟩⟩,⟨⟨Z991,(R (R Z5304 u60 60) u124 124),Z991,Z991⟩,⟨(R u40 Z2035 40),(R Z5764 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2822,Z6864,Z2822,Z2822⟩,⟨(R (R (R Z4302 u60 60) u84 84) u124 124),Z7829,(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R (R Z4302 u60 60) u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,(R Z5358 u84 84),Z1112,Z1112⟩,⟨(R u109 Z2110 109),Z5797,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,(R (R Z6978 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z296 u66 66),Z4840,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1354,Z5467,Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R (R Z5982 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7241,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z519 12),Z5098,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R (R Z6450 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7397,Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z5211,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u40 Z1824 40),Z5700,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2682 49),Z6772,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3852,(R (R Z7673 u24 24) u88 88),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5387 u60 60) u84 84) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2178,Z5816,Z2178,Z2178⟩,⟨Z2979,Z7091,Z2979,Z2979⟩⟩,⟨⟨Z343,Z4866,Z343,Z343⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨(R u45 Z2334 45),Z6078,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3267,Z7284,Z3267,Z3267⟩⟩,⟨⟨(R u12 Z567 12),Z5138,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1534 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R (R Z6490 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3569,Z7515,Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5249,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1859 98),(R Z5728 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2764,(R (R Z6806 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3882,Z7701,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z174,(R Z4787 u84 84),Z174,Z174⟩,⟨(R (R Z1196 u88 88) u95 95),(R Z5410 u84 84),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2223,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2223,Z2223⟩,⟨Z3037,Z7152,Z3037,Z3037⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4897,(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨(R u12 Z1416 12),Z5520,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2383 45),Z6210,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3305,(R (R Z7334 u24 24) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z5162 u60 60) u124 124),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨Z1645,Z5638,Z1645,Z1645⟩,⟨(R u49 Z2588 49),Z6666,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3644,(R (R Z7574 u24 24) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z958,Z5281,Z958,Z958⟩,⟨(R u98 Z1969 98),Z5746,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2784,Z6832,Z2784,Z2784⟩,⟨Z4174,Z7776,Z4174,Z4174⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4810 u60 60) u124 124),Z261,Z261⟩,⟨Z1322,Z5437,Z1322,Z1322⟩,⟨(R u12 Z2251 12),Z5864,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7208,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z466,(R (R Z5070 u60 60) u124 124),Z466,Z466⟩,⟨(R u29 Z1473 29),(R Z5543 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u40 Z2452 40),(R (R Z6354 u24 24) u88 88),(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩,⟨⟨(R Z719 u80 80),Z5188,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z2647,Z6748,Z2647,Z2647⟩,⟨Z3733,(R (R Z7638 u24 24) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z998,Z5309,Z998,Z998⟩,⟨(R u40 Z2039 40),Z5774,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2836 u103 103),Z6868,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4334,Z7838,Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4662 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),(R (R (R Z5370 u60 60) u84 84) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2122 109),Z5803,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6989,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z308,(R (R Z4846 u60 60) u124 124),Z308,Z308⟩,⟨Z1358,(R Z5473 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3235,Z7246,Z3235,Z3235⟩⟩,⟨⟨Z551,Z5110,Z551,Z551⟩,⟨(R u29 Z1506 29),Z5577,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,Z7495,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z5219 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1828,(R Z5709 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6776,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3861,(R (R Z7677 u24 24) u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5393 u84 84) u103 103),Z1167,Z1167⟩,⟨Z2197,(R Z5822 u103 103),Z2197,Z2197⟩,⟨(R Z2993 u124 124),Z7101,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4873 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1396,Z5501,Z1396,Z1396⟩,⟨(R u45 Z2339 45),Z6096,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3274,Z7290,Z3274,Z3274⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5143,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1554 29),Z5620,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6516,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3579,Z7535,Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5256,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1873 45),Z5733,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2771,Z6813,Z2771,Z2771⟩,⟨Z3886,Z7712,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z4791 u84 84) u103 103),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1254,(R Z5414 u84 84),Z1254,Z1254⟩,⟨Z2233,(R (R Z5844 u60 60) u124 124),Z2233,Z2233⟩,⟨Z3044,Z7157,Z3044,Z3044⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4902 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1424,Z5527,Z1424,Z1424⟩,⟨(R u45 Z2394 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3312 u124 124),(R (R Z7339 u24 24) u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z618,(R Z5168 u103 103),Z618,Z618⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z5646,(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2602 113),Z6714,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3651,Z7581,Z3651,Z3651⟩⟩,⟨⟨Z979,(R Z5288 u103 103),Z979,Z979⟩,⟨(R u40 Z1984 40),(R (R Z5750 u60 60) u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2795,Z6836,Z2795,Z2795⟩,⟨Z4210,Z7782,Z4210,Z4210⟩⟩⟩,⟨⟨⟨Z275,Z4821,Z275,Z275⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨Z2269,Z5868,Z2269,Z2269⟩,⟨Z3180,(R (R Z7215 u24 24) u88 88),Z3180,Z3180⟩⟩,⟨⟨Z478,(R Z5077 u84 84),Z478,Z478⟩,⟨(R u93 Z1485 93),(R Z5551 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,Z6378,Z2473,Z2473⟩,⟨Z3359,Z7377,Z3359,Z3359⟩⟩,⟨⟨Z724,Z5192,Z724,Z724⟩,⟨Z1789,Z5673,Z1789,Z1789⟩,⟨(R Z2652 u60 60),Z6757,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3763,(R (R Z7642 u24 24) u88 88),Z3763,Z3763⟩⟩,⟨⟨Z1005,(R Z5322 u84 84),Z1005,Z1005⟩,⟨(R u40 Z2044 40),Z5782,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2840,Z6873,Z2840,Z2840⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4710 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R Z5376 u84 84),Z1127,Z1127⟩,⟨Z2152,(R (R Z5808 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z7061,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z323,(R Z4851 u103 103),Z323,Z323⟩,⟨Z1369,(R (R Z5478 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z6038,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3254,Z7264,Z3254,Z3254⟩⟩,⟨⟨Z557,Z5116,Z557,Z557⟩,⟨(R u29 Z1510 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,(R (R Z7503 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5231,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1838,Z5720,Z1838,Z1838⟩,⟨Z2734,(R (R Z6794 u24 24) u88 88),Z2734,Z2734⟩,⟨Z3874,(R (R Z7681 u24 24) u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),(R Z5397 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2209,(R Z5826 u103 103),Z2209,Z2209⟩,⟨Z2997,(R (R Z7112 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z354,(R Z4879 u103 103),Z354,Z354⟩,⟨(R Z1407 u95 95),(R (R Z5506 u60 60) u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2359 109),Z6136,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3284,Z7314,Z3284,Z3284⟩⟩,⟨⟨(R u12 Z575 12),Z5148,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1564 29),(R Z5626 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6576,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3596,Z7556,Z3596,Z3596⟩⟩,⟨⟨Z907,Z5261,Z907,Z907⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨Z2775,(R (R Z6822 u24 24) u88 88),Z2775,Z2775⟩,⟨Z4006,Z7717,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4795 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5418,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R (R Z5851 u60 60) u124 124),Z2238,Z2238⟩,⟨(R Z3049 u124 124),Z7177,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z5061,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,Z5533,Z1440,Z1440⟩,⟨(R u45 Z2398 45),Z6260,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3316 u124 124),Z7346,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5174,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u98 Z1750 98),(R (R Z5651 u60 60) u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2612 113),Z6725,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3691,Z7599,Z3691,Z3691⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5295 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u40 Z2031 40),Z5759,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2815,Z6850,Z2815,Z2815⟩,⟨Z4246,Z7786,Z4246,Z4246⟩⟩⟩,⟨⟨⟨Z282,Z4827,Z282,Z282⟩,⟨Z1337,Z5455,Z1337,Z1337⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5872 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3195,(R (R Z7229 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z504,(R Z5082 u84 84),Z504,Z504⟩,⟨(R u93 Z1493 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6404 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3454,Z7381,Z3454,Z3454⟩⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R Z5198 u84 84),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1811,(R (R Z5677 u60 60) u124 124),Z1811,Z1811⟩,⟨Z2666,Z6761,Z2666,Z2666⟩,⟨Z3795,(R (R Z7656 u24 24) u88 88),Z3795,Z3795⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5330 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2050 40),(R (R Z5787 u60 60) u124 124),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2848 40),(R (R Z6889 u24 24) u88 88),(R u40 Z2848 40),(R u40 Z2848 40)⟩,(R (R Z4502 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30522 ok30522)
