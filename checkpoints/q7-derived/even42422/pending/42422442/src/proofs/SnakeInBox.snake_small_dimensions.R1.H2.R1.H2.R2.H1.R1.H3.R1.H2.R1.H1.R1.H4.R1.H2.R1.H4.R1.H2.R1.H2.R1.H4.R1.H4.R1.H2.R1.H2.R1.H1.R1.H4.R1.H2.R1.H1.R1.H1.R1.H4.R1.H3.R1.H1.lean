import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 9076861061328427384936) (lf 57349)) (node (lf 15570616484) (lf 98966515908636) (lf 15570616484) (lf 15570616484)) (node (lf 117111478853765) (lf 882790748645785614) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 108856349163528) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 105565330604086) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436399631) (lf 135247849324571) (lf 5436399631) (lf 5436399631)) (node (lf 7449976913) (lf 9076861015148939018260) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108257235077) (lf 1144000075715338268) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 8264952088618760306734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 138005219033136) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896633) (lf 1062977062656868384) (lf 16577896633) (lf 16577896633))) (node (node (lf 33537319477261) (lf 954868685058244672) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362575901) (lf 90170356359204) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 1099005862830047336) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 140751447654448) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 8264952078723155656732) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 882790749048438804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1107993268392067080) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3391869) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579221) (lf 116561655005256) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 1130533259848810532) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 1107967979624464406) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 13423370312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 819754093328646196) (lf 12416639157) (lf 12416639157)) (node (lf 6510157849) (lf 1107986673805738040) (lf 6510157849) (lf 6510157849)) (node (lf 1007723) (lf 882795691481890852) (lf 1007723) (lf 1007723))) (node (node (lf 53330676293657) (lf 1144024269602144328) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091053) (lf 101165472088072) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 1130537662861443182) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195149) (lf 8707800052675719594040) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 9298113862040845713436) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899512329) (lf 747682760361295894) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 140753326931976) (lf 15906726059) (lf 15906726059))) (node (node (lf 13959807116) (lf 774708756306296856) (lf 13959807116) (lf 13959807116)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433477) (lf 1044926383417786406) (lf 7852433477) (lf 7852433477)) (node (lf 16980549861) (lf 1062939679260966944) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 810742501865848876) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515673) (lf 9371810780636921724982) (lf 1515673) (lf 1515673)) (node (lf 1827027) (lf 1107993270875504708) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 8560226089090658467876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12148121765) (lf 7379400274593406222360) (lf 12148121765) (lf 12148121765)) (node (lf 35738222010417) (lf 135250333057032) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 81366008102920) (lf 1925351) (lf 1925351)) (node (lf 3244321) (lf 1153030369411907652) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 109962840309806) (lf 34637770711055) (lf 34637770711055)) (node (lf 876619) (lf 90170355646496) (lf 876619) (lf 876619)) (node (lf 1957999) (lf 828743699054985236) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 10940022812) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 900814488574951468) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653250196) (lf 107762541953072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783987) (lf 1107986671322202144) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410057) (lf 1008901984982138926) (lf 3825410057) (lf 3825410057)) (node (lf 1548443) (lf 1144024264971223112) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 1130538759688732742) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002337) (lf 1107986671322202160) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10847144912192639614982) (lf 9297933715856727310360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140750441906360) (lf 936833944040112140) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 107756703186952) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 8781695123058330501190) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 1153052362329145452) (lf 155655)) (node (lf 3154485291) (lf 10469605404) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 1044920335231418382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 17180262408) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381430828) (lf 117659958689846) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449665551) (lf 17181138976) (lf 7449665551) (lf 7449665551)) (node (lf 7449747505) (lf 891795194289324054) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136348821) (lf 11678277678) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 882806692436803640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985321) (lf 1071986461069115424) (lf 17248985321) (lf 17248985321))) (node (node (lf 85837127663781805736280076) (lf 1135012670153392192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 130852286586990) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 140753058881640) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 140753058463792) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 8264961085922410414108) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528773) (lf 936833944576983060) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266164902) (lf 1062958370958917640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611119757) (lf 3506557) (lf 11611119757) (lf 11611119757)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1130538757407031332) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 8707691947592964833302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 14227767363) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 7822320306140008218676) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054011318296) (lf 891820488761327684) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2056427) (lf 1062939679261065252) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 138549404860492) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 108862053597192) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 140754334629998) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 8781695115361749106744) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674252) (lf 100067101294636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729796874249) (lf 882790749182656534) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501005) (lf 1107962482066194444) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 864774695835664408) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 6715398563727063498796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 1071947981182058534) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 1107976775717404704) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 900814494413422636) (lf 2214797335) (lf 2214797335)) (node (lf 499739) (lf 9371954895824997842998) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 140754334285892) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 9076734923155465437220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15369281669) (lf 98966247473176) (lf 15369281669) (lf 15369281669)) (node (lf 96716463925156082222497824) (lf 17180876808) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990891) (lf 140747420631048) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 8707908145663846449220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 16844718112) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735147) (lf 1062930883167911956) (lf 8523735147) (lf 8523735147))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 954857684640301100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 114359611818032) (lf 7986667591) (lf 7986667591)) (node (lf 17114783959) (lf 1098986069003108384) (lf 17114783959) (lf 17114783959))) (node (node (lf 101165338640532) (lf 864790095440904244) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564827) (lf 9371909869724328706120) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 1044949473161969744) (lf 8389369885) (lf 8389369885)) (node (lf 141304358772929) (lf 1044942872669356080) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12282290311) (lf 8264961083723387158552) (lf 12282290311) (lf 12282290311)) (node (lf 680003) (lf 1071941932861472780) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 130849265942536) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 1153052359779008582) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 138548935098396) (lf 11745468587) (lf 11745468587)) (node (lf 5839069255) (lf 1107970730014720014) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 1062950674377408520) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 109964048269376) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 90170355744804) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 1107967979624333334) (lf 7047094321) (lf 7047094321))) (node (node (lf 7822230218758660702340) (lf 12215148598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 9371846805035894243374) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167561) (lf 1044936279022436408) (lf 5839167561) (lf 5839167561)) (node (lf 1153056760913526968) (lf 1108016358136594464) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 846763051944411276) (lf 954873083104755784) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 85222217662472) (lf 12953559221) (lf 12953559221)) (node (lf 53332555735073) (lf 1099008061853302892) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 1099009158747635760) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 7822320292945868685340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 1071941933398343700) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 1044949469739221000) (lf 1908967) (lf 1908967))) (node (node (lf 3154239499) (lf 3408255) (lf 3154239499) (lf 3154239499)) (node (lf 64324987297813) (lf 16912449612) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 91269867372582) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 8781713111068560949270) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 954862082686812212) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 1044942876092203076) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675216444) (lf 140748494602276) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 1008922875703066708) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 127553751547912) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 140753998405750) (lf 843843) (lf 843843)) (node (lf 3326231) (lf 1153052358839484472) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 116559775957036) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035271) (lf 1130531059885998102) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 1107963581577822222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 954846689523949592) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 810742496027377708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1107976778201088038) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 129749620228128) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 18143619751945) (lf 1135001675037114412) (lf 18143619751945) (lf 18143619751945)) (node (lf 516123) (lf 1008911876090331200) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 1130531063107223622) (lf 1663131) (lf 1663131)) (node (lf 141304358887647) (lf 828753594659766310) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229436549) (lf 10201169944) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238511067168) (lf 698140415009931276) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990819) (lf 936831191234035720) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 1153051260133146692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 105565196386356) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 138001863180320) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 140747420729364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235091) (lf 900805692213452828) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 7896161321232462676012) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 129749620228123) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 1062958370958917664) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 1008905283517022260) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 1144031961552699468) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1071971070926241872) (lf 16980353237) (lf 16980353237)) (node (lf 17248821441) (lf 1044943972181000240) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005875364007) (lf 7822320290746845429784) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 140747891376140) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 90163174998024) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 1153049061915164752) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 8264916049926136627228) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 1130494775867523092) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 1044942872669356040) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 123158187999296) (lf 16308953267) (lf 16308953267)) (node (lf 663625) (lf 1130512369127571492) (lf 663625) (lf 663625)) (node (lf 1657385142991847472) (lf 828744798566744086) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 47832447000599) (lf 12885450816) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937331224) (lf 9371909855430677545006) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839069209) (lf 1062950675384467512) (lf 5839069209) (lf 5839069209)) (node (lf 140753864818872) (lf 140753998102560) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8117414155484147122316) (lf 1135017068199903304) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 91269867290632) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474257) (lf 1108015258960576620) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 7305793459875714990136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 963856087936237596) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416069) (lf 140747891441684) (lf 5436416069) (lf 5436416069)) (node (lf 1908937) (lf 1071984262045827080) (lf 1908937) (lf 1908937))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 90163174998048) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 17046986878) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 9371900851529957670964) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1071964473856475204) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 7674728330355460833316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773132750418740527108) (lf 1008923975214694486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 130852286480392) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 140746883694600) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 8707755023276515573828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 139649520484396) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839325892) (lf 1098963531296833558) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307833233580) (lf 9076861011850404134926) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7748434236364146507923) (lf 1008895936929988632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 7084369473998944649260) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 140754334040102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390102) (lf 17180262432) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3825410069) (lf 878307492130979886) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558540946620442) (lf 8265105220901695832128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1130534361642156102) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099733975230) (lf 9076861025044543668262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 56628540203047) (lf 138548666662936) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 85221546786828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 140747554865160) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 8560226107782356140102) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188989884648439812) (lf 3309929) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071952929991475342) (lf 117659824472116) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 127553751547936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663150) (lf 7674674278363839266836) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 86321931657349) (lf 954848888547205148) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 9298167914032467279916) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 138004682096688) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 1062963868517138464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 900819991971561526) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 8265105231896812109908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 1062977065811017832) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 1044949469739221040) (lf 3195139) (lf 3195139))) (node (node (lf 15637880999) (lf 8265096191712208519192) (lf 15637880999) (lf 15637880999)) (node (lf 97926090784102505085681668) (lf 738675560569667598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 140748494503944) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 9076870055333542608976) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 1153051262549065832) (lf 155653)) (node (lf 127555698213028) (lf 100066027552796) (lf 127555698213028) (lf 127555698213028)) (node (lf 125907571875973) (lf 1130511268139532302) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 114354578391048) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 109963377180726) (lf 3288719405) (lf 3288719405)) (node (lf 7449747471) (lf 135250333057056) (lf 7449747471) (lf 7449747471)) (node (lf 7449976881) (lf 1153055654958497812) (lf 7449976881) (lf 7449976881))) (node (node (lf 117110136316053) (lf 11544059948) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 17180262427) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001705) (lf 1071984262045827104) (lf 17249001705) (lf 17249001705))) (node (node (lf 51129505521677) (lf 954868679756505152) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389140541) (lf 107762542403652) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 1130537662458789992) (lf 1040479) (lf 1040479)) (node (lf 3326211) (lf 1062977062656868400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 7379517370382741323804) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 1130511268542185492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 140750642249736) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 117661166649416) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 1071946881670430756) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 140747555078166) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238889312262) (lf 1335372) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145634376) (lf 1130538758749208632) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2072827) (lf 891802890870849572) (lf 2072827) (lf 2072827))) (node (node (lf 1297071879269613592) (lf 116553870311491) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 16980091037) (lf 138001057775624) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668560) (lf 1108016360619688046) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244301) (lf 8781587028970692018232) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 9371954881531346681884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729259970569) (lf 1130494776001740822) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 140753863868424) (lf 16040943819) (lf 16040943819))) (node (node (lf 13959807116) (lf 810737553325326360) (lf 13959807116) (lf 13959807116)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704818709) (lf 1130531060959739942) (lf 5704818709) (lf 5704818709)) (node (lf 16980549845) (lf 1107975676205760544) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759301653) (lf 819749701120606252) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 7896107283534492270646) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 8707800041680603316260) (lf 2089087) (lf 2089087))) (node (node (lf 11611185285) (lf 702645109854011416) (lf 11611185285) (lf 11611185285)) (node (lf 35738222010401) (lf 138005219033096) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990887) (lf 81367081844744) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8560226106682844512324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 11677564974) (lf 61026049777679) (lf 61026049777679)) (node (lf 614411) (lf 137999715434528) (lf 614411) (lf 614411)) (node (lf 1040495) (lf 882786895388737556) (lf 1040495) (lf 1040495))) (node (node (lf 46731190542357) (lf 10469531676) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 7822320301741961707564) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 138001863180336) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 140749836845088) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 1135002774548742190) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 9298113886230101524552) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 140750777180230) (lf 6241820701) (lf 6241820701)) (node (lf 141304359002305) (lf 140749836845104) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12282355879) (lf 9371729699350954491928) (lf 12282355879) (lf 12282355879)) (node (lf 565315) (lf 1044920335097200652) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 108856349032456) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 1153049061244076102) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 9076897092324469669996) (lf 548871)) (node (lf 3154468875) (lf 116558702215196) (lf 3154468875) (lf 3154468875)) (node (lf 8412670170696942895236) (lf 1062934733740933134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 882806686598234120) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054918) (lf 17180876832) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315726417) (lf 936831191234117654) (lf 7315726417) (lf 7315726417))) (node (node (lf 6641530511650192507012) (lf 11677491246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1130511270958104632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985273) (lf 1099008059235991584) (lf 17248985273) (lf 17248985273))) (node (node (lf 85837127663780156267462668) (lf 1135012667535679552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 85221546491912) (lf 4094009373) (lf 4094009373)) (node (lf 139653010940118) (lf 140754334580840) (lf 139653010940118) (lf 139653010940118)) (node (lf 3514795) (lf 1071986461069115440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 7822284264148849655836) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 1044920335634071572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1071965570347876360) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 14227767372) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933395) (lf 140748494503963) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 1153022669743390742) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 14362632278) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515703) (lf 7896107282434980642868) (lf 1515703) (lf 1515703)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 1071946878650023972) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 138546787221571) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 138001997414408) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 1108019659154571380) (lf 827459) (lf 827459)) (node (lf 3293461) (lf 8781713129760258621496) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028745) (lf 1130511268676403222) (lf 7047028745) (lf 7047028745)) (node (lf 8389500973) (lf 140746883858444) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 900809545872900120) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 7822203208151649861676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1130534359494672422) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443416757) (lf 101158828245024) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759301641) (lf 94568939356204) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007677) (lf 7822320312737077985344) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 936857584546742342) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 1153035864822644772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413499013) (lf 100065759117336) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 17181925384) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 82465519747080) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 8781695121958818873412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 138550143057966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 101165472088096) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735143) (lf 1071938082556870676) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840614172431630340) (lf 810737553593761820) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 963864884029259820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839052823) (lf 138002668585008) (lf 5839052823) (lf 5839052823)) (node (lf 17114783927) (lf 1107993268392067104) (lf 17114783927) (lf 17114783927))) (node (node (lf 101165338640532) (lf 900818892459933748) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056383) (lf 1135023662652096588) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1130531063778312272) (lf 15101305045) (lf 15101305045)) (node (lf 17249050849) (lf 1062957271447273520) (lf 17249050849) (lf 17249050849))) (node (node (lf 15503646887) (lf 7822284261949826400280) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 1130534357749841932) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 134148203479048) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 1153055658313941062) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 139648446742556) (lf 11611234443) (lf 11611234443)) (node (lf 5839052807) (lf 698140415546802196) (lf 5839052807) (lf 5839052807)) (node (lf 6912794663) (lf 140749836845064) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 12885524544) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 828752501791981604) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 140747554947094) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7822230220957683957892) (lf 12214362166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 1008901980485681198) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167513) (lf 1130531062167699512) (lf 5839167513) (lf 5839167513)) (node (lf 140753999134904) (lf 140753461166112) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 990878240020267148) (lf 954873085252239432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 10402136072) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 1130537662727225452) (lf 6510223393) (lf 6510223393)) (node (lf 3227913) (lf 1108016358136594480) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 7896107269240841109532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028807) (lf 1098963531162615828) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1062963868517138440) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154239495) (lf 3441023) (lf 3154239495) (lf 3154239495)) (node (lf 93089501971846011145191444) (lf 17046683724) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 137999849750566) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 9076861016248450646038) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 819738705199775878) (lf 15033983072) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526453) (lf 1008905279020564532) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 1130531062973005892) (lf 778267) (lf 778267)) (node (lf 14020088513050138345532) (lf 7674674287159932289060) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 1135023665269669972) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 138004279394312) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 140754334695542) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 1153055657374416952) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349391) (lf 117659287601196) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 1062934734277804054) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590573) (lf 738668407435853838) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1130538757541249062) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 130849266073632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2214797333) (lf 1135014320024813612) (lf 2214797333) (lf 2214797333)) (node (lf 1007679) (lf 1135012667535753280) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1062958374113345606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887615) (lf 1153022670817132582) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208974138999439392) (lf 85221546655756) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 8929278100447367282850) (lf 1044917583901540360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 9003083072441500418116) (lf 3260711) (lf 3260711)))) (node (node (node (lf 891803995751956615) (lf 3178857) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 108862053597216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663206) (lf 738671705970737172) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 8265105209906579554348) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 129752774836272) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1107994367903711264) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 237595) (lf 1135006073083625524) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 1135030259721961548) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1130534362313244752) (lf 14832803997) (lf 14832803997)) (node (lf 1157564759124213952) (lf 1062958370958917680) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8486322024707295297670) (lf 7896107267041817853976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 140754333827084) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 882795691481792520) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 8781713142954398154832) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 783712102170083356) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 85222083657748) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1062957271447273480) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 138551351017536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794705) (lf 1044925283906158628) (lf 794705) (lf 794705)) (node (lf 1657384043480219696) (lf 1044917583901753366) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 47832446984211) (lf 13087801408) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405158271937314840) (lf 9298167915131978907694) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510256201) (lf 1130533261190987832) (lf 6510256201) (lf 6510256201)) (node (lf 1024123) (lf 747687701318516772) (lf 1024123) (lf 1024123))) (node (node (lf 35736342732825) (lf 1135017065582231619) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058205) (lf 137999849668616) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 1130538762238869612) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457291) (lf 1153029269094957112) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 1008892084881031196) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 140754333892628) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 140753058463752) (lf 1925227) (lf 1925227))) (node (node (lf 95667109314694) (lf 734172511369134104) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 139652204838996) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933445) (lf 891803996086911014) (lf 5704933445) (lf 5704933445)) (node (lf 16443662517) (lf 828752495148040224) (lf 16443662517) (lf 16443662517))) (node (node (lf 963870386017198214) (lf 17046683715) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953526425) (lf 8265105214304626065460) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1130534361507938372) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 1153029267752779812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773348923200854310916) (lf 1144052854756982908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 138004682096648) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 882783596853706760) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 8781541999571487998020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 98967723868206) (lf 61026184060967) (lf 61026184060967)) (node (lf 127557309112518) (lf 1107970730551590934) (lf 127557309112518) (lf 127557309112518)) (node (lf 138554371817644) (lf 675621310113693716) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1220629) (lf 1134996726496591896) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 819749695282135084) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 101165472088112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386258998) (lf 936849882931986464) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31338296188937) (lf 900815593925050414) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564861) (lf 9298167925027583557696) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1098987171132375110) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099197104318) (lf 936849882931986480) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10846928735012479320070) (lf 139648178307096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151800) (lf 828747552983023628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 90162369658888) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 8707800060372300988486) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143286557491204) (lf 3342697) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 123157382692916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114897932) (lf 138004279394336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017630382) (lf 8781478922788425629716) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99516339658901) (lf 1008895937198424092) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 9371954890327439704108) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 134150821412912) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 1071971067906097184) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 900827140072210486) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 9371954912317672259668) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1130533264412213352) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 1062963868517138480) (lf 3219847) (lf 3219847))) (node (node (lf 15637880997) (lf 9371909843336049639448) (lf 15637880997) (lf 15637880997)) (node (lf 97926681079912863791333380) (lf 747682759824424974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 140748628738056) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 1153052360450097232) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548869) (lf 3277113) (lf 1153052362060709992) (lf 548869)) (node (lf 15570763942) (lf 105563585773596) (lf 15570763942) (lf 15570763942)) (node (lf 1026937276696404162) (lf 891797947900542990) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 127550328537096) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 4362477615) (lf 12214435894) (lf 4362477615) (lf 4362477615)) (node (lf 7449698375) (lf 135248185573408) (lf 7449698375) (lf 7449698375)) (node (lf 7449944145) (lf 82466593570838) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516339626117) (lf 11543273516) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 17181138992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001657) (lf 1108013059601661984) (lf 17249001657) (lf 17249001657))) (node (node (lf 85837127537679366701088780) (lf 963875879145463872) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094074925) (lf 114359612170320) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1108013062084804712) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 1071984262045827120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 819740899189112860) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 891797948303196180) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 936857579513495560) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246853) (lf 3441021) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 123158724870216) (lf 29140480991253) (lf 29140480991253)) (node (lf 15034097864) (lf 1130534359360454692) (lf 15034097864) (lf 15034097864)) (node (lf 16577880275) (lf 7305739397988488773654) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 622659) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 864790089602433076) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549285556453179416) (lf 140749837656120) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2089211) (lf 936838887815643172) (lf 2089211) (lf 2089211))) (node (node (lf 1297089473536073752) (lf 123156241842252) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1564735) (lf 107762541953032) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1130538762373087342) (lf 140752589652176) (lf 140752589652176)) (node (lf 3162383) (lf 1153035866164822072) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674276) (lf 95669054717996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7047094345) (lf 85222217875478) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 675616913140924428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1704078) (lf 819744752580083736) (lf 1704078) (lf 1704078)) (node (lf 134702322458773) (lf 139653010145376) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 1062940781927301158) (lf 7852433429) (lf 7852433429)) (node (lf 16980549813) (lf 140748494503968) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 864785697394393132) (lf 1677910037) (lf 1677910037)) (node (lf 499763) (lf 1008906378532192310) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 140750642962500) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 8781587017975575740452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15369347237) (lf 94568200896536) (lf 15369347237) (lf 15369347237)) (node (lf 35738221944865) (lf 17180090376) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892547) (lf 828743699054886920) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 8707800059272789360708) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 116559910174766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 91269867290656) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 936830091722489876) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 7896107278036934131756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151175) (lf 108862053597232) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 891820483057057824) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165338640532) (lf 1144021519413788718) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 9371900862525073948744) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 140750776918086) (lf 8389369933) (lf 8389369933)) (node (lf 17249067233) (lf 891820483057057840) (lf 17249067233) (lf 17249067233))) (node (node (lf 11745419399) (lf 7379508360984463310872) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 1130531059214909452) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 114354578259976) (lf 7852564517) (lf 7852564517)) (node (lf 3522861) (lf 8781713137456840015942) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 1153055660864077932) (lf 155659)) (node (lf 7181033515) (lf 117658213859356) (lf 7181033515) (lf 7181033515)) (node (lf 1026937276495052932) (lf 1071941932995690510) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 891813885987192840) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 17181925408) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7315726385) (lf 1062931982679539734) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822122132367603810436) (lf 12080930868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 9371810776238875213870) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 891813891691561016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 1108015258624950304) (lf 16443580601) (lf 16443580601))) (node (node (lf 121506572181645) (lf 1144019869408149568) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 85221680726024) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1071986464089030764) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1108015258624950320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 1130531059751780372) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1098987168514752520) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 14362001484) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 140748495478820) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 1153029266813255702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9298059832039456702516) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 936856485035114564) (lf 761931) (lf 761931)) (node (lf 14020088513050675347548) (lf 1098968476816900132) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 139646433067075) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 114359611817992) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 140753864188020) (lf 827427) (lf 827427)) (node (lf 3162391) (lf 9076861034940148318264) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 109962706092076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455614661) (lf 891797948437413910) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 1153022669072302092) (lf 7315497005) (lf 7315497005))) (node (node (lf 82814444134824463330082835) (lf 89620398833688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 8264925065921484406828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1098969578946330662) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 114354578391072) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910025) (lf 107213927055404) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 7896107289032050409536) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130517868967493702) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 8781695104366632828964) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 105563317338136) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568160) (lf 698136016963354636) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 82466593488904) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1153049061109858372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 139649654702126) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 138001057775648) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 1098959680723746836) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657363) (lf 864780749122306076) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 1008900880974053420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667543) (lf 127553751547952) (lf 7986667543) (lf 7986667543)) (node (lf 16577781975) (lf 140750642249760) (lf 16577781975) (lf 16577781975))) (node (node (lf 12349284502) (lf 900827139937992756) (lf 12349284502) (lf 12349284502)) (node (lf 1466539) (lf 1144030862041055308) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 1062963871671484496) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 1071964470836232240) (lf 17249050817) (lf 17249050817))) (node (node (lf 15503515783) (lf 7896071238244798824472) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 1130537656284774412) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 135247849324552) (lf 15638241477) (lf 15638241477)) (node (lf 3211569) (lf 8707908152260916215888) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 6641602571436743295004) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 738675560972320788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 891820483057057800) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 3309943) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 116561118134336) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 882795697320525860) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479536) (lf 738672805482364950) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7822230220957885309060) (lf 12885426211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11511056563710617616408) (lf 8265096203806836424750) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510272585) (lf 1062950674377408539) (lf 6510272585) (lf 6510272585)) (node (lf 135256306679992) (lf 1108019656671526944) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651873428) (lf 963880284506996808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 90170355646472) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600452128) (lf 1108015258624950299) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260681) (lf 140753461166128) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 9298059818845317169180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528713) (lf 1107970730417373204) (lf 4899528713) (lf 4899528713)) (node (lf 15638241481) (lf 140751447654408) (lf 15638241481) (lf 15638241481))) (node (node (lf 1215997189164187654) (lf 3473791) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130504672680280102) (lf 14430134419) (lf 14430134419)) (node (lf 112434676543674628493180980) (lf 1153051257046138902) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 963853893275631750) (lf 16912769148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 1135006070465986612) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 1062957274601717828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 1153022670682914852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 1135023662652096579) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 129752774836232) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 882782497342062600) (lf 942147) (lf 942147)) (node (lf 3391773) (lf 7674737355146901635140) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060971) (lf 123156845821996) (lf 61026184060971) (lf 61026184060971)) (node (lf 114362699792580) (lf 1130533258909286422) (lf 114362699792580) (lf 114362699792580)) (node (lf 138554371817700) (lf 1153022669206519822) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12013723795) (lf 963859940656201752) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 7896017206044386557996) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 140748628738075) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 134148203610144) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 7896161332227578953792) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1130533262130511942) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 1153029267886997542) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 738675560435449868) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1062931982679457800) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1153052359644790852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496369373188) (lf 3211625) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 855780147877691534) (lf 12080218164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 138001997414432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983726) (lf 7674584206371291693076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670547) (lf 85767007789084) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 9298122878036193493036) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 138004547862576) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 140750776483872) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 221203) (lf 1144013272338382900) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 1144037459110920268) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 1098992668690514000) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 1071965570347876400) (lf 3162371) (lf 3162371))) (node (node (lf 12416508069) (lf 1134990677303197720) (lf 12416508069) (lf 12416508069)) (node (lf 46734412161093) (lf 698139315632504846) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 891802890870751240) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 9076861048134287851600) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 8264925057125391384604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 137998641790996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1071964470836232200) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 1130531060825522212) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 1062931982679670806) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256632912558071889926) (lf 13423108168) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288719541) (lf 9371954891426951331886) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510256153) (lf 1071957876786708536) (lf 6510256153) (lf 6510256153)) (node (lf 1040507) (lf 7674593222366639472676) (lf 1040507) (lf 1040507))) (node (node (lf 53328528777241) (lf 1135017070347386952) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091061) (lf 10402267144) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 140754334613612) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490059) (lf 1153030368606601272) (lf 3490059) (lf 3490059)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 1134992876326453276) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 738675561106538518) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1071986461069115400) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026924173) (lf 10939990040) (lf 14026924173) (lf 14026924173)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433491) (lf 1130512369261789222) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 891802890870751264) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 783720904101576748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581241) (lf 9371954894725486215220) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 1098986071620747332) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 7674737337554715590692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348927598900822020) (lf 1144052852273938499) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 134150821412872) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 140747017928712) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 9002902928456405270596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 127557309112516) (lf 140747891458070) (lf 127557309112516) (lf 127557309112516)) (node (lf 1135037413930598572) (lf 738671705165398036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944596496403) (lf 1144003925751349272) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 101163324604464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 1062950674377408544) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2214797321) (lf 900827139535339566) (lf 2214797321) (lf 2214797321)) (node (lf 1548467) (lf 9371954901322555981888) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1130537660177088582) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 1062950674377408560) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912193109418018) (lf 774702703892070424) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 140750441922748) (lf 882790748511567884) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 3221487624) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 1153035867104346182) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188989885655097350) (lf 3285391) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1071961176664227982) (lf 138550545711156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376005703) (lf 129752774836256) (lf 6376005703) (lf 6376005703)) (node (lf 1144045712696983726) (lf 1153022669609173012) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525703317) (lf 1134996726765027356) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 7822230230848925761582) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 138005084799024) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001717) (lf 1107999865461932064) (lf 17249001717) (lf 17249001717))) (node (node (lf 1286173) (lf 105564055633984) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 9298167937122211463254) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1071984265065775208) (lf 8523620447) (lf 8523620447)) (node (lf 3285391) (lf 1071971067906097200) (lf 3285391) (lf 3285391))) (node (node (lf 12349391012) (lf 94568469331996) (lf 12349391012) (lf 12349391012)) (node (lf 97926681115941660810297348) (lf 85221681004558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 101158828245000) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 1153055658985029712) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3309881) (lf 9076870070726705397868) (lf 90119)) (node (lf 15570763940) (lf 109961632350236) (lf 15570763940) (lf 15570763940)) (node (lf 954873085387358340) (lf 936833944174329870) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 129749620228104) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 3539313) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362477613) (lf 116560447045686) (lf 4362477613) (lf 4362477613)) (node (lf 7449862215) (lf 138005219033120) (lf 7449862215) (lf 7449862215)) (node (lf 7449944113) (lf 828744798566613014) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108525670533) (lf 13087637548) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 17181925424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577798329) (lf 140753058463776) (lf 16577798329) (lf 16577798329))) (node (node (lf 85837127663781805736280084) (lf 1008911880586788928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 129752774959212) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1130538761970434152) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 1099005860212703280) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 7896026204447548293148) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 1130512368053829652) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1044943972181000200) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988677) (lf 3473789) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 138551887888456) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1098968479434702884) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 7674674279463350894614) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879251) (lf 14228414548) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 8265006135112823734324) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145536024) (lf 140754334187576) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2056435) (lf 1044925280483147812) (lf 2056435) (lf 2056435))) (node (node (lf 10625756967207516209176) (lf 123158389325900) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592311) (lf 138001863180296) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 140753461534830) (lf 843877) (lf 843877)) (node (lf 3522835) (lf 8707908139066776682552) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 98967589650476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436416009) (lf 137998776008726) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 891789696731185164) (lf 1941613) (lf 1941613))) (node (node (lf 1704076) (lf 864780748853870616) (lf 1704076) (lf 1704076)) (node (lf 6936804533563976614036) (lf 139654889193596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 1044926379994693664) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143619768329) (lf 864785690951942188) (lf 18143619768329) (lf 18143619768329)) (node (lf 499755) (lf 8265096208204882935862) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 140750642700356) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529086) (lf 9002947946860493013028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12148056197) (lf 95667712540696) (lf 12148056197) (lf 12148056197)) (node (lf 35737953509409) (lf 17181138952) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892515) (lf 1044916484389896200) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1153035866970128452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 117659421818926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128656485138570) (lf 10402267168) (lf 128656485138570) (lf 128656485138570)) (node (lf 909359) (lf 1044916484389994516) (lf 909359) (lf 909359))) (node (node (lf 29139004465157) (lf 774708756574732316) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 9298059827641410191404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667603) (lf 138001997414448) (lf 7986667603) (lf 7986667603)) (node (lf 17114783975) (lf 1044942872669356064) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268885140) (lf 819754099167117364) (lf 10268885140) (lf 10268885140)) (node (lf 1564843) (lf 9298122893429356281928) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 140754334302278) (lf 6241755165) (lf 6241755165)) (node (lf 17249067201) (lf 936856480001851440) (lf 17249067201) (lf 17249067201))) (node (node (lf 15503581351) (lf 8264952076524132401176) (lf 15503581351) (lf 15503581351)) (node (lf 614467) (lf 1062934733606715404) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 127550328406024) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 9076861042636729712710) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 1153056760375722092) (lf 548883)) (node (lf 90068884478223274941366282) (lf 123155772080156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 1130534357884059662) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 936849882931986440) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3162487) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 139650191573046) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407054862) (lf 747687708499165220) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315529777) (lf 1071939182068498454) (lf 7315529777) (lf 7315529777))) (node (node (lf 7822230220957885309074) (lf 12080144436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 7896107279136445759534) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272597) (lf 1130512370469748792) (lf 6510272597) (lf 6510272597)) (node (lf 17248886969) (lf 140753326932000) (lf 17248886969) (lf 17248886969))) (node (node (lf 121508719730829) (lf 1144019866924638272) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107741) (lf 85222083428360) (lf 8389107741) (lf 8389107741)) (node (lf 6510338081) (lf 1130534364192292972) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 140753326932016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 900805692481929244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416071) (lf 1062934734143586324) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 140750776483848) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 15033172044) (lf 64325524299813) (lf 64325524299813)) (node (lf 16309199059) (lf 140754334023716) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300533) (lf 1153035863883120662) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 9371846808334429126708) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1130517868833275972) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 1107975676205858852) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 963886874261880899) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 138002668584968) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 140754334679156) (lf 942183) (lf 942183)) (node (lf 3277079) (lf 1153051259327840312) (lf 3277079) (lf 3277079)))) (node (node (node (lf 882795696851353733) (lf 3293529) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 11543347244) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 9076861010750892507148) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 954852741401444376) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7379508371979579588652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 1130537658029604902) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 127550328537120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825410071) (lf 963864889196724268) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 954868679756578880) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1044943975603830854) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 9076861023945032040484) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692565637) (lf 109961363914776) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779502624) (lf 698139315498287116) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990851) (lf 828744798566531080) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 9076861041537218084932) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 105015105872015) (lf 100067638165556) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 107762541953056) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 1107966880112705556) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 864776894858919964) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 1135001672419475500) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003847) (lf 138004279394352) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 1044943972181000224) (lf 16577781943) (lf 16577781943))) (node (node (lf 12349284500) (lf 954862087988478004) (lf 12349284500) (lf 12349284500)) (node (lf 1466523) (lf 1135024762163740748) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130533262801600592) (lf 15101304989) (lf 15101304989)) (node (lf 141304224555201) (lf 140750642249776) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100617059360903) (lf 8265006119719660945432) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1107970729880502284) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 17180131336) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 8781695128555888640080) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 774704902915325980) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 747682760227078164) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 936856480001851400) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 3342711) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 117660629778496) (lf 12282388627) (lf 12282388627)) (node (lf 663629) (lf 891802896575283236) (lf 663629) (lf 663629)) (node (lf 1657385143260282928) (lf 7674584207470803320854) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291032) (lf 9298122879135705120814) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510272537) (lf 1062950677531951160) (lf 6510272537) (lf 6510272537)) (node (lf 140753999036600) (lf 140753863868448) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 990895282651873420) (lf 1008916278633300040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980123837) (lf 137999715434504) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490641) (lf 1108015261108060268) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 140753998102576) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 954848888547278876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 1130538756333289492) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 1062977062656868360) (lf 1908965) (lf 1908965))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025196665124454420) (lf 123159530176596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8929188018558074372242) (lf 882796796832153638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 1153052356557783062) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870386017198226) (lf 16912449603) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515701) (lf 8265096207105371308084) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 7305793448880598712356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 1144030862041055299) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 138004547862536) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 891789696731021320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8560181070686570725444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994343) (lf 138550008840236) (lf 34637904994343) (lf 34637904994343)) (node (lf 1044949476249747652) (lf 1071941933532561430) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930598572) (lf 1153029266276384782) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161207443) (lf 963853888912908312) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 9297969755648862617644) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 140748629696550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 135247849455648) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677893641) (lf 864786796906020910) (lf 1677893641) (lf 1677893641)) (node (lf 1007659) (lf 8265096213702441074752) (lf 1007659) (lf 1007659)) (node (lf 6510321749) (lf 1071965573368102982) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106302) (lf 1153035864956862502) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 30239724199943) (lf 123155503644696) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115624304824) (lf 747682759690207244) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1071939182068416520) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 1153055658179723332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143286557491204) (lf 3260777) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 116560312827956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 114359611818016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877742) (lf 828743699055116308) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136283283) (lf 954852741669879836) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 9371909854331165917228) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 130852286480432) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 1044949469739221024) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286299) (lf 864791194952532022) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 1144052852273938508) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 1130537660848177232) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 140750776483888) (lf 3187075) (lf 3187075))) (node (node (lf 15637733541) (lf 7896161310237346398232) (lf 15637733541) (lf 15637733541)) (node (lf 55531042086981) (lf 698140415144149006) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 936838887815544840) (lf 16443547845) (lf 16443547845)) (node (lf 3506485) (lf 1153051260938453072) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 828747553519894548) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1098986069003108360) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579237) (lf 13422395464) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 1062939682415673380) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 1098960780235505686) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777027746147745798) (lf 13422362691) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639157) (lf 7379517383576880857140) (lf 12416639157) (lf 12416639157)) (node (lf 5704851481) (lf 1130534360702631992) (lf 5704851481) (lf 5704851481)) (node (lf 1007731) (lf 828752495148138532) (lf 1007731) (lf 1007731))) (node (node (lf 53330676293661) (lf 1144024264971190339) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 16844718088) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 1099009161364930670) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522827) (lf 8560226100085774745656) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 8265096193911231774748) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 1130493676490096662) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 1108015258624950280) (lf 15906726091) (lf 15906726091))) (node (node (lf 1163404) (lf 10201096216) (lf 1163404) (lf 1163404)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 936839992360697894) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 936838887815544864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 878297596391964716) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 8265006136212335362102) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1130537660042870852) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1153030367264423972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044026257412) (lf 85772107743256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 138005084798984) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 675621309442588680) (lf 1876131) (lf 1876131)) (node (lf 3211553) (lf 9076689904751377694788) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 630859) (lf 140754333909014) (lf 630859) (lf 630859)) (node (lf 138554371768492) (lf 81367081943060) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 29139004465171) (lf 1143997876692082712) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 8265006130714777223212) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 138001057775664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086115580952630) (lf 1098979471933243424) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3825475609) (lf 107214061273134) (lf 3825475609) (lf 3825475609)) (node (lf 1548459) (lf 954873077803089992) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 1107994370387132486) (lf 6241820749) (lf 6241820749)) (node (lf 17249067261) (lf 1098979471933243440) (lf 17249067261) (lf 17249067261))) (node (node (lf 10847144907794593103878) (lf 8264916047727113371672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 140750441922744) (lf 891797947766325260) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 101158828113928) (lf 7315693637) (lf 7315693637)) (node (lf 3440941) (lf 8707908146763358076998) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1188989885655097348) (lf 3375473) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8781505959233624260750) (lf 139650057355316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 130852286480416) (lf 7449747527) (lf 7449747527)) (node (lf 7449976937) (lf 1153030366190682132) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190661) (lf 1134992876326379548) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 7896017207143898185774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 135250333057072) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896681) (lf 140751447654432) (lf 16577896681) (lf 16577896681))) (node (node (lf 18143888187405) (lf 105558217089088) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575917) (lf 9371954913417183887446) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 1130534363923857512) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 1107999865461932080) (lf 3293443) (lf 3293443))) (node (node (lf 127555698213028) (lf 95667980976156) (lf 127555698213028) (lf 127555698213028)) (node (lf 125908377215173) (lf 828747553117241358) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 107756703318024) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 8781713156148537688168) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p33760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b28b8c61d0df6172433e516fa1f621ca8b6c07d1d7f057475f516b84b6077a8b4c3e30bc613041fe450b8c72116a284c5090a82142a84ec0712139459e2568506a2cb1a7c2fb85d2a2c7130c1fe503787d640da8b0c121000601ea8a9c2e322a527ce0a684eb13e5457e30784f30829457689e805910f2456e03d830790ba1e5a182c30506ca0c1a08fc05b023d43be0d490eea2a706ac8a95159802e004c0995157802604d28aac1ab03be443403d51538c0e01840f0515187da106a8a7c87d0f5d4536035841e85a31ba43758136859b0b441ae82cca29715ac8a4c5850b39451e07e857309b5451629e853707761d6209dc16102ae398209bc13b003e04da3d5c6eb0f55376e6e08deb0562376a8a1d1431cc2053c72d514382b205147435141819e042a32fc56b0b39196e32f85bb0cb544fe45387e1910a1f823f2c81f0fc944f6302862ca27717ec0e942f5899a154a179c2f505e60de289cc9cd13920c344e54fa387720bfa7d0c0cf02693e7e7cf8fa30cfe3e82898c7250cf11f7689887dc837706a401c822d037544de0678110a26b042416551338cc63e527bccf7b1efa19fc7bc5131914622c2897c1b103e718940f9512d8ee2168a895c3eb0ad610322d2c33d07bd168e2d285370b4544a645c881186b2207c408512785d222cc3fec8990ff9065e0bb8196a24b0cf41eb47538ea60ed433a5123895e1aa2444c89d111144863a78672a23f06cc109802aa23b0b640f0511b876a0f5a88cc0210ba51ad61f28065082906fe2f281bf0d6a445e3e4888b90fa222a88ac29106f1444e1b08373048544460d886210ba5443e0f0910d8cf61e3a885c0790f8b1f14884c89d0f211fbe44887eea20f19ec439510580f2440e415889b0f1d212644c8848a05b1c6c81646a58ba61c9c3528552a203012c20550ff87520f2a87ec55b0e590fee1f183faa1f7226c41550f9835206ea397c71b0e5d43de13a86768e5b1c6c39650f583ca19da879c71b07121cba350c7270d4143c61f185db08760fea350c6a10aa543be15485dd007a06f2876c5db087e18b2875c3170f9e226c40050e98da21cf2873c45f0ab211d2872c7250b121be43ac50cb8752432a366c6cd0d7a174a871c38d0c9e1cca86ec595079e1cfe4328867103514b639283b70b0e1da43ac861d072e15b439f863d022911ee2c390dc88ef11dc296847aa1c31c8c2b886c30e81437e2b28649205943763928769076e1d6a1f0c173098a061a08ac7230e7a1cfc34f85f10ba5043e087801702290f7e1f0835b07bd1dee02584068ef300443bd87788c87190c233442380de108a86dc5950e96409c42f442387da14043118422a1b30ef43ae50d78bda101286ac07f0a4a42a43ca50d38bba06ea868c32d0e2d1eae1dd87568f031e043d550ab8dba16a4316400b8016000485550cf85320de2866c3ed08a2186421050cb87060f3a426d0b710051df63be884d0a49432606781388ebb1c943ae480590fa2012863c3eb035e013401550c589721492861c44f216143062f9840ca17f084412150bd981e30342a950bba16e21d285cc5fb009a1022413c85d104d42de44e87c4a16b138c29250b388a242c630c90a6a15f130c4f850ad81a20de23e6c049058a04423c2c7850f9902460bd8090a157176c316907707f942a643e884c883b0fb420e50a787da107a852c61f2147189c13b509d87da4272850c1c3005540d60128132908740d4421509f8c7a19ca84ec627083d426e0d881f281ab03540995099819e04ca84bc21104f542561cf8194a127041c07a802aa12303c4080802a832b15cc0ca508f81f200aa846c3ed0845422e83d8594a1130fb4843c627084542160d8862703e5208e41187a391221e8a841c39707b920fe457883e8f5321f43d450818e461cfa83fc89d10411e263c48842a0fb228c3ee507ba052218283ac17720e941e6413885d0f95212e410889d109541d62ba90748eaf1c943ab50779042227443a50758746065a839c63d0cad41c64568696a0df1fd444c88a4a0db084413b506b8b86172433950698b7216ec33950678f1622a2450c0930c8e41623c3c8a10c961e1c440869a915b22b4457887e91071e24441504987164122832d027113d418e38e85830cc61d12830c39307ad417e19d83d6a0bb0cc48104345868a0ba282dc1b3036a0de282cc2110491407638e8663203940ee38d903aa0af41041e647d9902e1ed645187b48eef41041e5420f8eee1f64107505583820e64121505387060dfc5735051902e1fce45187f2a09f0fbc1f88552a05740ac34d504d87da187c037841ea097192c11a50498ad2192c39950478522411251ac383070228d2822c21107320de2821c1730ad2061a820d029102d40fe50389cf14e640f61cd80fb07a540ee2b48730a073040c0b750378bee102a33dc89b0f9d19e633c85c10cf5207645c83cb0f1b1e3440e47eb8f1a1faa435c77710d616da81ac885116940ce094816c8fd322143f447e7915e1f9a818c0cf005540be25684daa05b1a5c399902b910240a645188a0a04f22bc456502581260922811c32f20430e441eb501f8732091280ec3ab0b061d2c80dc3cf203322b445788148f171e2c3dd5017893640562bd8594832b05dc07e819487a705dc0ca43d187a60d0c1e8501382e615741c0819f030d404618883a707a1) (ReplayFast.packedGroup 6 0x1cca3a5c71d0e95207e21f91b2819b207c0664087903e021a3ffc81f0ffd1ef640f87bc9017219c405479b90ce1e6a41dc86710c9204e433883a8f07204c3c1479990261e623bfc85d0efd213e42e884e905f21744174775910a1dd241cc88510711fd644c87f48f4f228c3d3479d91461e7241ac8a310692036457880c8ff322bc3fc485590fa224a3e0c8910f811e8644e87a08023226c00845b790e216da429c86f0b6d14d642d8534901f215c29a480d90a614d2405c8590a691e9e42a853486b3203c1ac479f901a0d623cec80b06b103363d380cc810f1e7c043479b8f3a021a3bac79b010d00463ba80108eff1dfc00847838f0600428dcc5c90cad46860bb91a0a36f187c8a8518180ca46028b0c43522c145361f6914ca27706bc89d51238e4e448a0ddc5e10375190e1f786428ef70fac3bd5061876a4182860c3eb2181435e1f590d681b305e406c46a98e4e1aa210ec1b304391d5639287548eb31c943ac475b8e4a1d6a233c3ef08cd06460bb8190832705dc0c9419982ee06620e9c1af03a5101e1f58406881b0fac20646458e52191239ec7230e791cee391873a8e731c8c39c442187da108214dc1b5053512de1f884b68e831c8c3a0503b871e40ea204c3eb081110161f584049013188c40450e587764392842c071210942e61f590b89e870db41b383009e4b0a748a0424d887e3d0a0f0c60703563c940f04247848e0d7c12651638a6a0d648b188589d7f10fc75f51b58c46429a8d9c03f1d7d46c630f90a6a35f18f432a51a58be64672823c3b9208d1eee3dd835922c7219c40750db843e026a86ac6210ce5432614e81108faf204c3eb50ab8a72140a2d4c5a90db142262c490d8a10f138c09b4f498c7a174a7a1c03f21da41dc75f4f3d8afa436a792d1070c59211e45188469d7f0f8c2ed91628f2f058443c885d0f2e01f274bc163026d39d63ec83c88247048c7924df787ca4692350c6a10aa6035c25b44d380e2422217ac4d305e920ae301882a93e717c486a43fd87c60ff244bc1ab03c121ee30e916c83e701b40d882fd03e520ae43d88972155048e8d78df713e6138c4158f3d024618ac1008f431d2e140475f81231e92180c2258e751e97204c3cc807c9ceb048c43d8e749e87048c225814d00fa048c2258799102621ec7a18f490c0639d631685d91ce93d0e271882b1e7a189c7a1482b8246112c1f2860500b2105475f882a93e727cc1f681230c56080403890869e8f00c47a2c15700f539d67a3870b1e9527ce0918df70c563cf422d91af04020164091844b13e639d40ab882b22f63d147a449f38246112c8d889f31d2e01b417b90c8a3630164091860507ca112c09f81631056469474b51af824618ac103516b835645aa8d6c60722f146ae035908ca327176489e4f458c4a3d0e091868d0d0e3d0c7a58f45224318f489051898c7e154a8bec5f121d718f486ac7370ca920ae091843722fa20aa7a0d10d00e913ee27d91929e731864799c425214d20261f6806f0a021082091cf33002637dc7a0880907da048c21284411e7217b42044f339012048c21290b11e81107e1f68071083d20264048f3c9e3b0f1c18c4809824610d46fb47b185b243ac88e47a591361e9220dc02501750b6e457880906b1048e7a090d500a20b6c038806f1e3a3a5c6fb841b0e0e1c347a48f47029a0b8c30884ed0d3a1b7444b88130f62048a20dc0711e3a06ac6fb806f1d2e0144799814b05ae106c0ed87cf8f9e45f644d878f00f9106e03780711e3a37dc79980511d2e008c88786111e9218347a2824f0cf21ba431c86190835440631b85d285b73d0486a910105b545e60d5917c85b73ccc79e80511bee46240b082db1e3a1ebc74b8f3d0c2637dc1f2805100fa1e643cb881310ba20c43ea84152302138c16981368f5f13ac3d742db9e6601b474b8f3d1bee0b6c8bc51a98bd201fa8c4cf331e7a05b40369188a2eb172433b47af87ca45d216dc2db0f5d45d63099175234f0b5c8c051a589d6105286ad0d51bed1386378830489bb137429c84e0a3133c748bc861300ca13a416c917b105e217444a86dd0d3a46228d1c6f10a11102e1f5840aa2eb45d420a51a18ae6064a8cfc5bb0ced1eb644d87ac8b5b16b42d382d703c146761f58047081144760d5911ca3370b0408751998b8a171c015519787ca0b8c8af918122eb45d4417519587da17a4023844f0811464e27a8552a32304b40b6518f8c7a4636339918b8dc2174a8b0c05922f51ebe0a6860f0f5d21b644e886d0b6d223e44d888e8f5f01641f284eb082a20ac416889b10fa1e3c3d79160a3133d1c3848f4aa30f06ac02b911d8c22447203fc63d0cb101f603e800100fd46161f1803507f945b631e8676a213058c86450d59e8245b486a8f3322031c3c7a550d58c320fb40b086370c72108427190d5000200b401a807d1e721e6420588130972214429250d582c2435425c8f4b0e123d1c26084c51e72440473a482184320de236fd10910411b6e36f85af0db5460e01a9168a2db45b47a051818356184c0f0510f8356052c16b910f00f945f612c81dea2db45f4383916ca2ff093c05d516d9e7a01647a4917b1056226c3c7916ca2fb3cf402c8f3302c201f43cc8813106245ec8bcd1791e9145ee1f2860f09d210528bcc7031e9545de43c862ca2eb21743ea51738bae)) (q (ReplayFast.packedGroup 6 0x176c71f803507fa12e43e68f4f24ca43240218e4ea01f396471f84cb1fce01c424286211e66014c2c58fcf006a01e43c8907f211a3afc740916920160fb431581b1201e3acc0938163040e02fc02485f9058a00ac05081d2a01f045c0b6858b1f9e121431084cb1fce01c47998e3f006a396402980790f2241fc80791690e16402a2c5c4cb1fce162c7c64d9b808e101a2c5c07109a3472c348844d1fe9132e3028e3f086e39640299247060e21e48ea8e3f086e39640299247060e21e42658fad03ea3d3c2ee913c899738fc72c8053086e491c18388791122402c302878f21f610542718795215218ac2428d9b1b2e0c2c0b08207201e498c25c84d1099614a42c680bf24c2162a923ce3f00f201f40198161248e3d3a932c5dd23f1498e2fd804d081949860468642883f109421b841f1fcd497e0198078a4bb00d403d50e5890a38fc84686770cf2138c2e485bb21ca058429284b90ebe1b4a92dc30710f238fc92cc4372279495e8bb9255805e401e0298078890b121480090070d0e3e3290ace3f242a01f2929c02f00f14946026840aa49f1e3c87d8824a3f747ec03d524d80aa00bc925c87924930c1c03c5177860e45da923c1f51f594916226919ca4871354448900aa483179c8ee52198bda114c8ce44859c7e48647f38435200e48647f3860b1c7e01647c684851f9e17b49208f5904b611fc0ef8ff50faa114c183919d00f200bc7275241890a3f3c80392191fce38fc02c81f7248211fc7fa52418bda114c8ce8e4f1f1a38fc7a7803300f21e4485b822723f206e42f281f920163eb41548e81247f012c81b4485a00e48647f3860b1c7e01647c68d951b3200d403c8485090e11fc3c8878f20fe42dc33d90fb22d610547ac81f71e9e179c8fc923d87fa0fec2af84a9247711e441c880ea4733c747865237a1863f3a91ac4471c7d48ce2f691fea2d718348b552199f1a401c90c92210d123fd290ccf8d200e38fc72c92190cf6489c7ac848309123fd47f380712165486690c8fad245638fc029878f00f201d49199207a40e3a02919c4251c7e48bc918c4411f9d48be2f6922d80961022915ce3f006607ec7a752199c7e3e348039219005a00cc01a8f4f1f9e17bc0b0922b0f1e01f42128408a45738fc33d922709123d647f3922980e2430a90cd219200d489e306887ca43f0aac90f52198906122491392191fe9489e71f8f8d00a6401c24492271fce3acc858814b00e201d47ac878f0c1a19ec43e522789123f9c912c06f2161488e2f383faa4431864904520f8c1a00bc907521f8bca06f28aec5e722b9487680787092015486e30c914c909b213418b521988a23f9a90bc70d09b9485671f815d1e19475e71f91d7085a011c7e7521382c238fa905c5e5241548463068057241f098c906c079221a077a905c70d20154826228914ca40f055c71f52059c7e07e4901c1611f59480621a8e3ea3ff113c20451fd8e1e403a8ebce3f084a10b48eb51fb828e3c328fcc039044e43e28fbc03f055206f23a8c06105ae225a2c5c5530ea2162a8f4c041085647a40de51f585220ee418151f38a6e141a8f8c39920b147be081902ea3db049c06c51eb876a408a8f4d0b710ea44f28f3c5410b3927767e781b71f1a393c123822708da27728f2c0410bce477415491e390521e140de51e1844e47428efc8050635477626183fca3b710fc8e851d9897204428ebd1971f9d47568768fcea3971a1c8e551d389d610bc20a51d18bce43e483c83fca39f1a447fa51cd87260f5c1b382488efb1df441651c9a3923f9a08ec2d70239472e8d89006a39312047fa50c980820ff40de84b921910a963c8878f216e19ec0de90f903be225c1c282a504120eb4174c79d0ff60ba26fbc0571e8d060e01f8182828709cc310909a823b032c0a1811c904b018c6fb43258d3a45a436e8855104908ee19283d6811708ec320808a87b30ecc1ec4f2b8d221a1479542198432174a8b1c4d5081908762e086548117022c10e48238c2a45b21fcc5df010600ec115809d10460fea0c1c4c307f106060c0818322c5471e854882ca2cb45ec2749164a38b41ac37d51c38582135a3d9c80d0f65470630f908ca37f42a429448718c7a21c28ded07f10ea43b207bc0f701b146ee2ec862ca1d300ec87445e38bc60ff28d9caa302322a0a8d6c4ed1e5d469e0d08aa4a32f17b42045165905a42a4293515f850e407281bc4d5206d326664b8c990aa5457623683faa2ab01748d650f18c0e077a7a6c6910d123d32874c46d21e1439e2f98408a1c70ee418050df813e00aa869c77107bd413e30a909ea09715bc1cd8196a0931d942d141938ade064a457c54109b5228e38483de8843189c21043e18aba0f82350d04f0d41227602b9154913710dc8ae41bf835206fa44cc71b21bd1ec602b87b08f5f01943d74893871a412a448c4332325221602991ac90fb015c8bc45ad80c216b2438c3eb22c921be032919690cf0f948af486580ca469a42ec1a921a5216e38d90e28a5b1c8c874447b8a5a11ea42cc49521cd061e0b981868e6b1c6c39a41b9835206e20dec1a9037906260b98188831705cc0c5418582e606121fcc3e307f1076e0d581da882b0f9420a41df8356077a0eec1ab03b91d1e38e87468e9b1c743a647498e3a1d223a2c71d0e89215e38d90488e631c6c39847338e36) (q (ReplayFast.packedGroup 6 0x7e47ac86130996107c0c08e591c7d1346265841b083e060408f8e3f02aa162c03d44cb890a032414d91cb24023f9a20dcf4f090a032414d91cb1fce047c0fb8f590c2607ec7d6841f030238fc21a8161248e1ebc44e878f1d66093c33d90fb2302105416984e30835107e24280c90536472c7f3811f1c7e00b40198035006200bc9158f4f1f9e3a047278fad035e07dc1f5808923ae3d643d78eb3078b019c818435983020324242824f04e63d6418ac61303bd0a6e31c811e834b442c8fc4181890a047c30a80c91c7e014402a805700b23acc7ac8fe7240a09cc0fb9085239611442278f4f211a49447fa812d0112277208fc0c9090a38fc80091cf1e9e060402b80591eb23f9c0fa8273023e42147d68f8d05a6484c265807c830306047f39001090a187c064806b1e6638fc0d28e811f1a134475f8fce834b06047f384850c3e03240358f331c7e0694727802f05360c1c923429ba0020a6c7e785db1c7e06047f381a51c9e00bc242861f019201ac79991cf1e9e21e4403862d0c0e3d6413981f5210a3eb4169924724260c5c3ca829d2152439438a429b83023f9c80080c900d613447c641a5a00203240358f8d034a13447e741a5a39e3d3c02481af07da032403580890056033c75984852002187c7998e3f006a176c92487910f2a0c1c83f90a910f206948c1900a8417034414d41a5a39e3d3c1629001090a187c064806b1e6618b43038f5904e607d484290e51f5906068e78f4f200238fc0c0803500623f3c740820b2002181471f8437030200d47e780311d02069420a887310f219ec183920300f9069671f9001086e181441788790349082e9219262834b473c7a790012376402c26a9262830338fc80084370c0a473c7a780c9090a491c3c78793060e19ec87d87ef10f210549018315022e06048788f5904e607d47c68fad2376402c2fc89c702ca3c3402482c5078e074c10f8288828701a40a14181a39e3d3c71f9001086e491c3c790fb0c0a19ec20a92030f2a201406484851e1a06047ac8069028607d4169841f1f19060680086051c7e10dc923878f21f6105418a84f10cf6480c2bf87930f820f9406480af090a19846ca8d99035646041d682dd02360044231820b1f1a021c0c08f1c810f118c043879b108a14d41ac848f0b220f140d24315819240043028e3f086e491c3c790fb082a138c759867b062a3d648c082d321e2436e127841b80ce106c09e4f1d850a068a18ac0c900ce473c7a78e3f200210dc923878f0cf6181487d841524060c1c43c8795100a1e443d08485028609cc0fa8f8d1f5a3c7474091cf1e9e38fc80084370c0a46ec80585f905a603240338f0d078e0c5414e90db240f393c04480baa1b705fc05d80150102436c0e94f1da39e3d3c71f9001086e181418388792376402c2fc80c900ce012416280cf24b6074c2ed8fcf07d63c7426a911f04920e7c089520389c6473c7a78e3f24ce49a4759920703ea480a903cf59040a46041699109240d49a671f814b02323eb48c081f51eb1499e064806900ce3d6475981192301491e03c8e3ea463177401987910f1e42dc33d885d037a43c41c282092461473e80092471fce473c7278e3f00b210dc7c692578066442c93251cfa00203247c680bd239d491e0db80c9090a01ac9238e4f01120804928c2730175492671f805523f5491e80084850c3e03240358f331c7e00cc0db8f8d24ca081c10087cb02860c1c17b807900aa3aca91cc05700f148de0b0807ca46b49243ea52318c0e015c8788897051a0eb413487e90f3d48762c38758a39701ac8d84ebf80623d1c36f8ebe9cb30504927807a8bc7131c2f1411d8c0e18b2064c0c91eb204747e791cb1c7e3964029803500f20c1c43c91ff20021e4483f9169243947fe30390eca39738fc08e923084c3020c05a425f8bba00cc30380530f221e3c85b867b10ba06f444290f1112e0a341c2825f04c2403e16d87db046904768078e4f2396400490c8ff5246a04728e5ce3f0896047690a80c91eb238fc72c878f0cf6047480088851f1904763ca90a9201e393c08e804b1cb2121471f86150bda48647fa923509023f9c227840b097242c48a8806f09c63acc0a68524a06f181c225862ca01f047402580c91eb2396471f900f2002181c8e59037201617642259256a39710948e551758b8645d28e5c0c91eb238fc72c900f2002181c92a878f0cf621f47c6500f9cb2403c917811c8f5b17b402591fe823b03247ac8e3f1cb2014c740803123963eb40aa80750f22047483f8eb30f5a169c30986071fce4004037923723fb00c422091dc8f5b03247ac8e3f23963eb474080311cb2014c0aa80750f1e19ec8bc8f8c823b1e3c3d6811c83730aa40dc51cb9d0247f480091cb1f1947562fd9250a39703247ac8e3f0062396402991550faa0c1c0ab8074a393179415880750f9b1f140de40c9819240043e681f91f591f3671f81610f9943262f390c88f9b47247a78e5901921f3480051c9819207dc800500f889e114c8e446a38d460a6a78ec04322c51f3671f803300a601d42c5c791216e487c90e44cb8f2a201491c441f9e3a3eb208fc4850c42107c71f40c99c7e3e3472c84850c42014c2658fe700e23ccc2c58fcf006a01e43c8878f20fe42dc3d6908d09c63afc8b48e812016403c3e680c9019e3acc0a6811e8f9b) (ReplayFast.packedGroup 6 0x168454883df06160cec4e7819d140e0f4c06d82c1255229ca953c7b5072e1dbc9538a070132159c0c583df0676273c07080e314e614b455052a78c9a1dbc83a8093254d4aa615a828d07ba0ecc54152a7906a1b0c550855f0b4612448d347358c9e159439a52a387464202900c5870eca167a42dc56510b540fe1d1819486ab0dfc1aa881707960d3c1a682350fbf0ad43fa87de86ab41f43f983548b4340fc552819f0b42281c1a0816d02de033c06d80fb01f203f45398aa10aae48042878aa2a403248448e812b025a00ac541809f061a0a3483a927f154d423e1a0816d017e05bc0678067016e423a8d3c45f08f140fe2348a4d207e2a7c2b78a07013215b4553856b154215542d0837f10b622a43c589dd031629cc06d9147866a05ba81fc469149a469c81f8491153e193414391b3228d40fe8d385a108d2293481f91478eca2aa281fc3ab027e0dfc42388b1205216742a0876b154e192c42b872f140e40fc35586b1228e2a828d3c469149a168c2488a9f050e19348d98aa91fcf161c2cf45a188d20efc90089cf03422a942d08aa7234e273c2b783a3254629341bf92a70ec22aa41d58fe6a54f273c39e879b0d862a8c2898aa086ab08d41aa82b4a5470c4c53992758ed63a028fdc5f100fd46ce1d586630b0641c28d3c469050e29322d0c3bf2402273c0d08aa508d229342d08aa907560dfc3258a350e663ec67d8889e946b159454f45a18ade1d942c3837f0b42124454f828724ea2262234c469077e28d490089cf24e6469a51ac34114693f9e1e588151f63409c423485383de3e8a3bfc77f10a53ade1d58748946b11a451a8aa5033e46ca51acfe7155211a42c387650b3e168c2b7856d09222a7c51a8aa723f63adc453888324ea226434983c70c563ebc7d887190c7a17c432a52758cc2199c3ad83bd14c13f9e7f391b3a546281a7f3c46907561c741c0819f154a211c45888b72052160c75b8a9f02e6159c22f880b25522a9c3b592870f361b0c55184a915413ade2aa856d153e2a9c3248732908f160c93a446995220e4c9518a07254e2aa42348aa5033a15742be89cf04762a0c1d7833f20c20f7c530876d154e19941c792ab0e9508ee1d9823a88d34a9c55492a3140e2a441c98eb7154e1dbc9348a6120de199454f85670ede15b439e86ab0e3a05cc36291030f361b0c5398a8315462a841c3858109521b5c074874d11621ed442387a7031611a42644eb7a54e2aa49518a0715220e4c2b487712206434c93483df07ba2a0c4e7830b06660d9c539828d1fce2a842b5879b026e46cc33c86631d6d4aae4589029255347ec39950d3867e434a953ca91240f0edc1c99206a54b0e243588730a54749cc05484a5018d4a860e08293058d4a7e374840f0a054a76037816ca537029c050802aa53307040fe529785220b2a94ac6c3250d4a4e40588a8a5230a3493f528f8c924a361e5928ba0821cca944c66320e14a1e1d0876b0ada1cf2942c73325071dd4239528188be11ca93fc6b11f1922b64568692a4fb161c3b0859ea4f719242395279851a3e361c48f8d0e6149ce1cf927281b312c406c5277817209d293ac6630e9549ce2b78590a4e30edc2c383db0e021d62937c33b02d940ae815872ca4db0e3c2b486470e6549ae0e082c8a4d30e4c7275267815241d292dc7f5056d492635582caa48f15b43cd524388be123a915c10305954856034802aa427199483844858b7a1212905c3b7240f1d9c1ee520580de4262838d0710e95471630e91c4a4070ecc19383d6a403281c548819b139d47ee3248a9ea3af192c42b91cfa27e08c2881c3b321cb0c9c1ed506f87622982818ca91154e40861cb8e4ea017188c8a850019086122a7fac58308be3d627f3c3890d6203a415a87f70fea1e2c452818b0e6a024c32382489f9f19b43a54fad81c2061a7c6d06f05693d663a58843091d3d3e1b682449e8b0edc3b483dc9e3b419481d4f0d8a5e11e2759c10907a53a06362873c88ef026423b4e598d861cf2727c3b507b938fe36b87489b331dc44224d95851a0b6a3cdc5850b3d11de1fa89dd0f3611da4eec3850abe0264426c0e9031521162b5859e900f0cec1ef47eb8ee216923cfc7eb10891e6e41c87b88eeb204c45446a188ce154a2c8c0a9032d162e10a865489a3136c267c4d70997012c87344858b921952231c3b3063a408220fc1e304e9106e037841c86b3015c21a861300f6440c20a42e18bce47e2152d21f0556213214dc05300e908960aa91f704431f1403e418d8082487c83c9168830314e426786a0823f010c0898177031a154a064c4850192047c14d91cb1fce06043098f5903f213420c0c2a50996106c20f848501920a6c8e58fe70302047c0578e3f1b2a36641ac8eb31f1a069426881f91eb247ec0d483e50f221e3c85b867b21f643e48c08415044a088417082dd02361e7c3bc84630ee913460648e3f0302132c20f82a508363e340d28e4f011206dc24281fd00d249421accf8d090a032414d91cb1fce13443c7867b06b2019c15284cb0836107c0c08e3f034a481a152c2a51d02106c14d85e70bca3f3c91f900a89a3132c90a42a58836107c24280c90536472c7f38181023e38fc6ca8d99099613447d681f91eb2184c2c58591054a3d122c8c4d11f5a106c905811e8b171214064829b23963f9c08f84d11f5a)))) (q (q (ReplayFast.packedGroup 6 0x1a0c4a74953992a10b464b494fa636328c5f4802d03761f2c183894f00962ee461885510a8e14fc2a6817b12a60a6c05d90bc92a7054463f494f97d234e44a6c471149d241e474836106e609240bc817702f6431c02486831a722fa461884710456285c0bf8c7e91d305e40bd894f120e06bc4a9802b264e23a4115933891d30dcc0bb836917ce36344a68277198a096c4af809911d125360fb86871af1241e4a7836106e609240bc836902f64c7c98d894d120e09dc0d8802b26464cdc99cc68317d14cde2389336a6472f9c9918c9e920f4c6c49f817b017605e40bd93350362241a99bc3eb0d0634e298dd33726362f9a99bc2270456327a99ad33504ba096466453358aa2151c29f854d17f6096c85e533182f602ea98fc36106e60924679931f17b14cb605d8bfc929f0d841b98249129e33cc5ec8953263f3244116817902f62534237847119d233841f5802b036216fc998840892a72f64679817902f606bc863802b19c20fb423885df007633944a983fb10522e743cc931e92a710b45ce494f929e0d841b9824912a605e40bd9327045208ac5ea81af265a00aa997c68f17c14cb611583ed17be05ec0bc822917aa431c5ee8bd7265a01943098b8b006a10b4995532d8b9617141b9836921ed4cae0bd80bb049e4832993c36106e60924993494d82f205ec4a5894d00554ca6994846f08d62f72994cbe108e234b2483c90700554c9e0bc817b120e240c015494f86c20dcc124895302f2151c1b4817b17ce3314994802b035e171c2e68c9f044e4cac69a932d1aa64cbc4a48411264e253c3e890b724ca47e46bc85e51b2219cc37493338e121d62997c36106e60924997894aa663114c100532f835e080422984971ad94cb6853844f04014cae1b08373049233140d78c9f17ce089c17087c3129619ec2368d6d264e354c8598200a64f05ec3098065264d4ca61b083730492254c5f38cc507da354c032861307d634d401d817b176a10b403c878f0cf64c9e8bc932583be45fc605495382f205ec0d8802b07d60fb44a98be71a6a354c01d9323193e07dc5da8d79088645de02c86050bb645dc03c532387d634d42f3803b07da354c5da842d26454c7e02c807892a74c7c114894d264a4c7429f8229129a4c941b0864912a62fc2992c22907d60d8429f84710d1a34c43248d4512a7254c3848740a64701640d2531f87d64c7c115894d08e232540fb93218d1a34c298fcbd503ee4c763468be2927f05e40bd893f127a00aa98dc22917a914b62b8839d0a591df6274877d22f54c6604c8188a62f078c1948204a62b17cc2f884d6a627156c82b8732a62306cc0d88274a61f15747d6530da0ea010c965530b8afa1c740b9855d0f4d4c2616292f4a60f085c13d46cf8ab2469a35fc6bf0d9e174a1a3c45d08aa186484642378a92150c2834233846e0d1c11953058afa2a72981cfc31c6210b47ec53018ae61dac36192fca5271c6c94952ff8c7e119a97ec3a30e794a8e2ba92a2a59715d496552fb86824bca97cc0fb05994bb61bf828125d949de1af835b03ca49da97bc5c90da54bd62fc81d2a59f15d496752f383ca07f2978c3bd04fb1ba42c4875884f309f41b38278a5df03f48d052bd87364af2976c20904694bae254845f10154ba6254880ca5274a4c39952e781fa1362972c1e31e8609da971c4bb10194b86325828723654b7e095816ca5bb17bc0e952db850e19348d952d9850e4b5e32692d5892e46ca969c5870eca4b461de875aa59f03ec96552cd8ed6168a965c3a307a5406680c8748a5930ed413b52c7867e49c63b683daa0bf0ed482f47698ed20e5c2b692710e794b1619f877107b54a9e19f92a6a5870e5c84052c185060824326809904694afe1db876307b54af607d81908f3f127c838426984d21e7c247524981b6492295dc3b520b91cd61c589dd0d621ef44558734a56f0ecc1eb52b18aca1cca807c209201d4ab617b806d2131484e1419212a0df1a9c105503185b61f6c1184a3586660f6a2d0c6eb0eb111ee2b5879a88d31684548833d08f62a9c2348a4d0c960e342d08a9107be41bc1eb83a5076a0edc5549031116240a451a8732a0632984332874b0afa40c2837d2ad155216845488469149a11ec5538395140e215c44f87e7204e0d6c1ae92b7150641bc18086d520c541be0ea81e314c241bc104828325614ae60f18276a56f4ab455485a1152211a4526847b154e0e5450392b590ae4ace44f9027255f0ebc42352ad8b422a443b383dea54f0e541ed50318ee22a9223dc469149a11ec1c58a07070a29cc2ba85a1152240c45528a9f06660e5c1ef83d7076a4ab2818c3970ede3a0223dc5a115220e5c3958921123a2a7c95388b1255e2a9423d876f0ada2aa4881879b15062a8c2c086d720622984837866d0e994abe9578aa10b422a443b6851d100e273a958c66504c94abe2b88469149a1684548839725563964956ca610ec62aa4326849f050619942be906f20e14aae1cb876d1c9d4a9e2348a4d255616845488835254e1dbc55285590c9a127c8d352a984120a0c11a52a78f6a11a452685a115220e5c1ef92a70e7a15b42ba8571154a281c550819d13ba273c1988a72a54f168454883df0676273c953856d0aea2a940ce8a06a54f11a452685a115220e5c95392a915494aae049809920ea281a954c6ab0fe6) (ReplayFast.packedGroup 6 0x189c676802d188a151c2a68b9d089605349998ce12672141c846533980fa1e4483f91690e0233ea999c05508964cb4016804d0096324460d8f470f220c1c85b8879037a0ac467d93250e0233fa031c02d188a33b43028433104a018c4188799173a053403b532f8b821962996c5db0bba33840268c90a64b180c316531b8396090a877c04d009632448778c1a83072f640bd817903064c6c01585cb044217a41b98361264a090c32c532980b24c82992c3ed19ca0fac670803b085207dc0fd8cb119b62e740328d8d2643058403d531ba636088298ec78f00f14c6e0d7836106e6090c2e685e90cb1482609e82d3230146660bc817b2331363622087910f1e41fc87d918322c233ec37f8cfe929b1b8499986a8913b2ff42448cf683072e740c18615044217a400c801b0c7a174c4a68ce1088222748598ce51b1a016422087910f1e41fc87d918322f633ec34f8cfe913b33845ec8ce9241219640e1804e830725346708bd9173a110444e8ce908da482460d815715a6060a904c441005a0124648915d10521e6403e8079027e05840a6805719b631149568cb0913b25346708b9d088208841b98361113a01241218d8d0f2241fc8c18cfb0cb61cdc6824d8d80fa0574633489d844225346708b9d088233dc01685e917b20dcc1b48c1b009e055c03e879120fe47f42d381f7038632c413b8659113a36342e0826319ca48245fe4d8d80ca05ec216920f265930e6672847f19d12536110837306c201341218c39129935d62748358987317a4229844f19d2339423f807f19ed2536025853f0a9a435c483c65b11d31b0c26d43f988d2319a110c8e907f233cc5ec894d19c22e741108425086a112c4834ae98f8a01d2110cb9d0096306c0ab804d192208840dd494d87f22f6467988e90bbe25341168c9100922e7460d844102ae2b8e8fe8ad39e9620a2483c90719d925361fc8bd919e60d841b982491299241e8588ce487f30fe44838bb4929f11a463e490787f20d841b9824911d2241c69a8be7005a2b4c64f8049129e35e42218ae315d21a1c6c64ae9a66209cc5748cc495c70fe41b08373049223a44838d35005a2f9c5698c9f0092253c6bc8443185e302c0298ebe929f34d44a78425085a42c46a9494f9a6a2b4c64f8c2f129e1e443c7907f0cf635d45718d53187244760bd861310fa4c92571cc2f1a6a05dc29f854d09b2060c261846d1ada11445718099146135d602b8c3983ee3312569c2e10f960c1c61c8d7915a6354c02c842d00f130e617087cb060e110c92a80790d0e302c02b8d8d266209cc6624ad385c21f2c41383071e7249548ae8c0b244235b2483c02d009a012c98d8c9f176a30bc483894f82ae01f414d8435088e112c6058d531ada48846bc490797ce1e4485b90f924ca06e42f28d791a2e1c346c843f986c20dcc12488e907f22e2c1158d75120e11c44a78ba500962b4c29f854d21ae30e426d409d810602726bac3f91716031c6ba8471120d35d65d2845315a71a345d8490787f20d841b98249171608ac52743f987f24c741fc890717be42cc997490787f223a421a802d00b201e43c8907f216e2b4c5ea85e1120d2b4e0bc817b218e01245ee8bcf0bbe47f2483d31b21f22f521fcc90711d200b41b0837304922b4c0638d7500b20fe43468c092662093c1398cc10c26077c99587d1085a42dc69881bb009a326a1fcc05907ca08ac01680830d1a0fe4698804d0096326c61581a903761f0c3e387cb00221e8c183809b01ba01d21fcc42d07f135d60168d750d1a353a6bac22b02f6187c8538425089a35d488e80bb04e625346988ae9196d44763468c089aeb0fe49904ae980ae181c9954ad38456241c474802d06c20dcc124817706de2ba40db81a90bc247e43e187cb060e447499c8ad307ca01640d28075085a10c46968d7500960b3c61482b1142a2b4404a80dd00212b4e88e802d2652109406191cb15a54ca62f091f90f960c1c3e387a30456069492a8007013a11bc9948c071a96113c8e5533995d217848fc87cb060e241c474802d02f642cc99c81a524aa016402b8c0524a232ea99cd11d086a2b4e1b0822b06e609246ad81b706c214fc1b7854d088234a402582cf184a136c15884c515a544762f091f90f960c1c3e387a3045600b488e809d000e020c0d28075084a1c3421a81611a1a472c5ff5337886a111c6a5511d8bc200b41b08373049211bc99c804b223a1094229844f034a01646a5511d845630e686b83610e121c3436590e1267634941548c38995b1c246a24ae9845623a4016836106e609240bc817b266e32b48638049038e07ec99e8ae908e2342465b8c2102aa015c03a878f0cf6447437f8d4095d305dc50b8ad10a7e153499f80e909b22ba299fcc210c721104570533d8a7e0d840bb854d0e82137c99e8ad1142e2bbc5748c338d6203a4619533d88e2342469e8c21055a4cee3248ad6995b07f43878cac8dbf0fec36f8078a6731c242388d44a66f241c05f932782f649424afccad0e12329a1fcc47107f1241e483868317711fb685b87ec929f2e940268b94920f0dcc1b4894f04f623a4016890712be178434686830d1e35f45f48d712442355c02c843503494c8e17b9158a63f2f74216842517be189c8a6495f8d06328a0a0c179027e05540a08c93187a0bdc099494f91d20d841b98249120e)) (q (ReplayFast.packedGroup 6 0x5ec1b98369017607dc13b403b8b52088426f803b0c72018c1b98369120e09dc13d81f724422f540fc893f0f8e254c2348c8892a74c7c4a9822712b2292c1e38d2492b331bc2168c728f8f1c0c3e3493f86c20da41eb4907a66202fa3e3d2211a4211a4641896d18e5137e2f4853f0a9a114c2658907080906fe24490b3175100ee03185a904422e2c32d8ba517720dcc1b4803b03ee09dc0fd81f71732096c5e38737174206bc5d283610a7e15345de873d037e01240e38b8f09be131c1568afc837f05e40bd802b127e0a1c3b68958813b0c84165403b97721f1c2f48b95013a196431d85e7044e06a4395803b07c60d841b782e10f8607e45d08bc70e6e36b45de82c910d60aac30581bf17520fd42288ace9b5b1cdc5de869d0e062f023e3cb95044e2ee41b98369173209dc12d8a44813b179c04e91f88f471c3c386873c813b179c113803b0f8e1f2c3d18827013a0fec5c6922108522ea22d4c2210c7a16a47a48dac97ab00cc0178bd49e9317a432b861506c2151c1b4853f0ce61d7c39e86ff0eb136b611085a91a8a060c0318be3176234c40178dad19360b842f387cb060e3d240d2925500ae30249938cc09e93109421691b11a9d36b62fa807e98670124984499d8cf621f460445a98442060c1b9836104863d242d48be30c7a17d46d6817b02f2431c01781af133a30cc6d5c45908d231e2619c61d07da42342e986f30ce526760bd8179035e36144b68d4f07da42824b6c059220a4582479c4e305f116a630a82210c7a0d841b982431b5a151c1b4896d0b52153430a817b02f20d841b98243218e08842fa81af0c7a14fc1b7870909ae1aa42e9867300361c241b9875f20aa23ca4b6c615044218f41b08373048617d46d6817b02f2431c0d7853f06de153438187070dfe135c39e90a3005623cc1658dab0ce605b437486eb027923ce0bc8177022618e44c9899d12da30cc47950a38c2a06bc00d918c9e93060c1b08373048636b45d8863918d536c63818bc69b5b05ec0bc90c7084a46c46908ba908522e92690c441086a34a20c1c22106e605e41b0817b030634846d690c7048635126d6c4252362112c5d4842b174934860c1844b1a41369e3438d389b470dcc1b4817b0176428c8a64d9f891230026adc6871aad35162f9807e9a432ee4343806298d711a45c94c598d0e2ee25e7c61d224116a63ac86728307018c0bc817b030616a45c58ba5218e2e549328687216e2ee443a817b02f2431c5ca85dd227a1a445d48c6b175916a60318221179e2f7462c86871a72351431e8d210f1e43ec4478d5b1a52187c84691210ce6138c6a087430c0616a49924d5ba2c222446a086fd1a79348603e815d18dd3166017887510f242dc183926500fa01e464a816100ae34240fa8cb6979f018c110837302f20d840bb817b218e090c62c8bd50bba00cc690887510f242dc18381bd00fa0a7409f814d02ae2f445e7804b228134860bd8179218e2f542ee8687227a1a445f48bdf17c231ae22691b098b317cc6908c6b18b134860bd8179218e17cc343807f194531ae2ee926521764c9262cd26524ae1a1c3e5805900ae0c1c32c8c590c7a355a0c1c0630306088262ecc5d0c4218746684c5d9b4618946644c5998ba187c3118da285f3016420a418385f21e44183907f10f2060c87642f99b4e356c2ed8c5920fe21d434390ed264a44f42ff860718d631745ef8d571abe32ec92a82f90286301262ec17b18ba33446d18bef24a249546084c5d88463174890933318ad31769998c5c98d7347469091211a49316601a85db07e6207c1fe91690972316403e815d18d5316603e8079027e316402b8177199a466c60b4c5980f2016403e814d027e05e40bd81b103ea3164612804f1b3d31660bb92ad021e0b0462c4dab82f205dc024810c9b4f356c5c58ba11b4e181c5cc81f5172a49943e588270305369e01d85db02f205dc316824d10ea2e3c83f90b707fa45a417084b9177a2e5416080490225356e2ed817902ee356c316824d10ea21e483f90b7060e48dc5c58b8f00760b841fe9169172a12e45de80491ac70b140894d5b8bfe18043018da70f22356c91b8d629b4f41fc0c14d9f87da00aa6add2371771060e30386050c0618042ff81831ab62ee46b1cbc122422f1a6add1831ab6367c6d591211b59356e2f88d5b1b4643ac6d84d5b8be21a7c37e8da719ae20ae31e911083070fb45d48d5f1ac6460c37e8d5a80c708845ec818319da018c66d8b9d005e112c0b0807d0f220c1c83f90b710f220ac1f583ed19c23394469c60521d920ae4158ce10bb645a48ff90ed264a33ec65885ff0c0233fc2f8869f03623d2467b482b82f205ec86390ef192200ac2ee81b10c5a181c65841ff835e06c40ff41dd87d60fb422c40638682060c676822102f2018c09a813305a60bdc17d8cb103ba4cec99681e100ae2e720eec54d0a8e140c1f68cff0c0e138c0bc817b267a00ac0d78c910bba0784415805d0fae2ff48bf81dc80c705e40bd8c4500c6234c1f5933f005606c465848d382f214fc2a6817b19c2470c60d84d90986051446988cf0055470e0bc81770a7e153408691c302154cfe0c181d502f205ec8638200a67b109421f9339a1ce3382031cc45030633b40318cb126724cee2258b9ca673181c996862d10f20c1c5ce9333829a01f2031c06319ca) (q (ReplayFast.packedGroup 6 0x13546b150e9809a2ed40bc8177027e058408582bd1a2d3c965da802f21d230bc025803b1ada253c5da802f21d230bc2298d790bba11346a9842502ee47fc6c8889110ea493444d90b718a604fc79281bca3ff43a4617803b1ada253c5da84531af217742268d5302f205dc26a810d027e226a874c03b1ada253c5da84531af217742268d53170f055c44d494fa1d2253c8ff8c0b00d62e1a8ffd33123fe34d48748013007635b48519219081217ec1005331929e43a40388b87970e354a98fc67b03bd4c2692a808324a347843c7523180a2184c8508c5300ce302c91a887ca3ff253c2208bb4a21709640a582d7053644340ed50e9a1d235e45da8c7d089611a2874c03b1ada42cc6a98c7d08d22e1e21a8bb4960b364437f8d968a1b05e40bd81b100e200aa060c5e70082442c87c403b818200ec5f3837306c205dc0bd8245015a030464f803b17ce2ed463e8047008634d4617843d0bce05445714457802602b2060c03b17ce05e40bd81af008a0304662931f08ae431c0158d3507da354c03286130a1a2ed401a932a8a1b00ec5f3817b008a05e422b81af00560fb48744457960a354c22b91ff18a5115e5828d53170e33cc5da931f0a1a115c4a7450d80fa051c63e44578182331498f845700a21e3c33d90fb24a21a446bc4457960a014498f80c1092248c45da8c7d0a1a11a40fd8456a4632c146a991ff80ce2e1a582c051263e0304662806b00de2ed46058c53160a34d401a8cf304b21a4403c8d790f1e19ec0ef81db0c220b5c6cb87071a2d2c16037806b263e03045828d790d2233ca582cc53181633141b9836906de113c0fd8cf304ea345c17f825905ae2c12060cbb5018205e40bd8431087a354c69a8071218d0306060806900e243a68ff8c0a970f120460540c180762f9c0bd8045092205e486381af00560fb463e846903ee115a01dc0930182302c98f930900762ed40608c0b0922024c5c38d790442015c0ea806b00ce07ec2864b87976a00bc02b80790f2241fc01d80c1181612440bc817b0c5643a469a90c7217201ac22d403b976a00bc0608b8702e2327c01d8d7908924cc466280570d0a01e492b9230a6630304605809300d2088201dc0c11816024c01d9309998a01a4008403b993e00ec69a9309263f111c5da5309976a015c01780c1181601e43c7867b21f6253c928c44f1aa6184c8c091d3082a077c1698c5309c6436a01dcbb5005e00ec67951ff8902354a060c0af0126124406051e18f4a02d28e1c06b2661466e00980baa33301a405d518d99d235c48b58cbea2ff355c8aecc57214233228a0c569071e1cca887c14700c54416676843719c943be5838ac8a17742ec47688bb034223ea85dc9171b63066c45e4b8b8fc22062583c48315b312046ab4ac98aa2151c29f854d180e42f423f8c048a1b33146298d531a2e35b43098431221d06ee00890a3171a01a45cc806717222c1c0dd81fb17420b5c5c58b9d0a1a2ed4115836106e609241b7836905fe02e4564828507ae2b620ddc01121462e340348b070a1a2ed45c5806b17522e640338b91172a07f40dd87c30cf64604171870717811436583801121462e3403580691732019c5ce837306d242ec5dc827704b636c428650bb960e004485190bb171943ae8908114a17718f430a80b90ced2c1e00890a3171a01a45cc8b9d2176096c5dc824f1762019c5c8806b160e1a345da4b0797522c1c31e886f0cee18745e050bb971a01a45cc8bb100d62ea43098067172201440ef87d5105e2094583c433175114365c88b991752151c1b4836f0a9a2f04184850d09e60b8c58350b58c3e45b2851c0af017d1ebe21a87aea143053427583589e8301042f38f4105c141e6651848917f13d263b683dc9e8341e41fd4f338d0e2fa26d6c12d06071bc41814c7798ee31cc23f8c7e9b5715442a3853f0a9a2f7c1138c989b13302412c8cc09a4b323c12c8bf89913323c8aa8c9a99071d7c39e47c786e60da43e34c79866a07f25eecbc70e6e2ef23d1c3610a7e1e8c0fe40118022031a57ec6b70e7900ee21e803a95971adc3544a158882111c696495982c234222d4c161183d060e0aa82a913c903763448bb8812b01e4886916a80c7015c7a0916a80770b8483c915c8023060c03185a900762f8c6be8bb1005e004404a89591982015c8b587d10faa42dc1838079084a368c60480dd2332012c0248d3105c2326a4acc3ed02f205ec0d886270056012c0248d3119360b843e5830701ba30246d1842500fa057463c40dd9e66495204ac011030600ec5d885a9012a368c05f4095985614fc2a6844d09b2018c5f18425089a34c426180951936055c017822100fa1e443ca907f2152178c6c080dd043e196c39b8d8881bb05ec0bc83ed035e00ac2128d7d00c603749988c0904ba070c56540dd86e60da413b8627216a423204ac02f23c100460c1803b1762018c5f1802f0b520dcc0bc836106d205ec6a7809504ee06c406e83eb218e00ac121804b002210d44b68d850dfa362206ecd4f176234c42168daa812b060c01d85a91afa05ec24480bb181100466158c9b044e06a402c83e5005e0d840bb836f1b020b3c2f282b1239247e45688a1501ba1f0c04a801092a7332465d893f89122fea01dc03b017d241e39f90168f8f09dc99844df805e00d45ee403b86c20dcc01d82430b52) (ReplayFast.packedGroup 6 0xec10f823f10ba32425f1c17702f62f8a5e8c89d17a230446ad803b02ee05ec02c860500f21e443c7907f216e43ec20a86871a0a302c42e8d53843e02b262dc57f0bb61a4462d83fa9a0b2e242bf809302e2011c0228d391946176c911869118b7117c91e4bf982ee05ec5fc80ad017a30e611f8122982300ec01680330d0e302a606c55102ee151c29f854d02f62f4c64c4c0b82ee05ec5e98ca297f305dc0bd8bd317f12f465e8889c97c700b45f14bd199ca33dc2448bd117f92f8e0198c9117a708fc0564bd1817a30e25e6c057002600b4995489d802222740348bcd17a234d46584bd1802222740348bcd007630345e88bd317c600bc7998bd897c7004402880790f1e19ec8788667002201a4033917e97a700440288ced17c633046be802f01292f36606803b179a2f4668284351822353a5e6c89d007618f4008806700d230340288bd1179a2f7c65d8c4d005e01e43c7867b21e2454c12782211abd2f360088051181a22740348067007618f45e88bd3179a18745f8d12117e12f4e01d863d005e01e43c7867b21f62f4c62090f1049e08844b68c5a97a3353c5f18cc1189e00bc309886f00f236143c78c0b04412f365f18bd117ae2fbc21b886e913b303444e8bcd1aa6353a6c4cd691ada04526b4c54706d20dbc2a686a90e6e1d626a9cc0519ca2f7c01d8c1124aa1e3c33d9155197600446a98d5a9823109422190b91a512f36606801100a235a421b8c1100da2f3401780790f1e43ec6c4806d17a62fda6c4c01100da00ec2448bd31aa6315a5e9c60510492f363028437179a2f449278bd29823181421b801100a200ec1b9836904ea30440178bd9179a2f5c44284890faa2fa4417863d082a08842748bee98230da41b98275002210dc028803b0aa2151c29f854d00f21e3c33d8d8917fa2fec8b590bd0c7a25b41108c109b1310dc008805100f21e3c33d836906e609d401d84891b1233dc31e822112da33fa6c4c437007645544a9863d0cee25b462e4d69802201446768be3181200bc21a80790f1e19ec6b48c4f00da33046bcc61310f935a66048011181a045c6b480729adb18f43a786749ad300ec2448d7d1aa7188431e90f4913b3034008805100760dcc1b48bd51a0a01e43c890b71aa622746b1c1e504e9354e6a78ce51b56217464b489d802208040f68051007630346828d531ac641e444e92571e65358e8b6803a9aa7004410081ed00da01445ea803b181a341403c878f21f61e4485b802119da326c5f18c09189e0b840d2848910ce34c42f28d7d1b0a21c64388d809a0b444c88284351a9e110c6948d451ab5227644e8ce4981b00440388c0d040131f622690e684c718348b581df04c62ff2606c369002201ac1b9807104ea01bc028803b18fa42d468e8c0d19ee33846588bfd19da2f64221920e981b34146a98c0d0d0e30226a9cbd30f1e19ec69a8885244e35f269accc10d0e332268ec44d2171341621290b9089633162208d3098fb004463e8cc50896111c6b44cc580d601c40288cc517c630246c49308998b0144038806f00d61a4464fcc0717c232fc5e9808304b249425e9c07d24aa2f4a63ec369002201ac1b9807104ea01bc01d8cb117fa33b45ec8c4519d200bc224921124aa33dc3c7863d0c3e19ec8a98cff0cea1d3c6824c53a1161cca61ec70f1a0930be2f983eb089606c42a881790a8e14fc2a6817b009614340158c9900da181461e814d09d6209441690a9218a10325ffc48117192c1e5838d1c97a72f4c0a38bd097cf18848b64b0789122ffa499c617231d246e5648b07091235c2472c177123623940cf8932976b1b141674b0586c214fc32d86590be21cf24a7c17902f6172c2e6802a8443187433b403b976a2f9c69a894f084a2c143c8907f0f1e43ec01d8d5304421162582c03b1aa601645f38d3518a6327c020894f084a30ba110d18322c22c1201dcbe71a6a314c64f8041129e1094110803b185f01ec0ae8c7c8077358c6178c53193e00ec6b6894f08a235e45f38d350bce010421281770f220c1c83f90b710f2460c1fe81bd264a364425c829d1b2e043c211870102d908866b18c2f07da014402b8cc50a1a010c1104d6398a6327c4a78be71a6a179c020842519e7055c56991dc98a72f9c69a894f084a00ec6b68c5300922ed46178cf31aa611446bc8d1782ae2b4c40f4cf398a62ed402c8049185e00b44a7842502ae01dc629894f081e2f9c22c8d35009230bc2618bb502ae016401684250f2241fc2f18d631b21314e5f38d35129e109401d8d6d18a635e42288bb51aa600d402c81fb1a2e07dc0b0807b19e633143c792310cf644726b1c6ff0efa0322629cbb517ce34d42ed81af129e10940bc817702f600d47928d5307da00ac028806f1d7e314c617814d00f61e4483f83fd230612e46b18d909e4b2f9c315894f081e1162605c24f263d2f9e4a78425007635b41b9817906c205dc0bd8453089a35e46a98bb50c0a3c945f38047015a02f46058c7d19e609140ae90c700fa1e3c33d90fb22aa2094662806d18a53c9601d8d6d129e2ed48748c2f02ae3c9464f817b02f2431c017844d1aa601642298d790c0a109403d878f0cf643ec4128c5300ce01b46058cc522aa33ca874cf25193e013401d8d6d129e2ed4017844d1aa601642298d79084a05e40bb90e900f60c1c43c88911b22))))) (q (q (q (ReplayFast.packedGroup 6 0x336a00dc6190032006c2f4863d10f9097e0098011008a010c023802d0282097c49f886b12be2b640fc8ae300b22c1c5c08b83160a41e25c1cd9f1a712e060098011008630c42448bf4960b22740aa915b0f952b8e6948c25192e08946864ad980260044023825f10d6257c05e845508d231da4cec19f137d257e0098011008e3482435c141127e186c00d803b0bd218f44359110927f267412f8019003600ec0a085e912be004c65d8cc90f8e24fa4cec25f0026004402381410076075402b8d21133a1f1c99a8ad90f1e19ec8b581df0c26355a56cc02d00f1267600c801b0bd2257e31e861510fb174c435c6550c7a006400d869f86c214fc33990eb1ad1184602b81d500f21e3c33d916b15b2463212fc0130022050412f81d50e42015c30c80450086011c01680190026006c01d85e9142a184434f8c1500f203043c7821f0cf645ac8d48c308d3f011c50a80571e8e1e443c7907f0cf645ac8fe80450076169c2f381df1946093c00c801b0bd20d8429f863d0ba619d46c486548c23285402b803b184232540ab8f4700c647243c78d391a7a19ec31e85d30d3e3504308887d2656300212fc141002642cc12f481f82ae42ba12fc14100260044022825f103e011c016886b03f2055c03e879120fe42dc4af8d092482324a4afc0130022011c022802d133a32542f1895e933b227490f8cad1a7908962f38224913b179c8fb486b8282004c008825f103e010c43581f9183d21ae0098011008a010c60a80471842179c614802d028200ec0b0807d0f2242dc87c821f2352004c00880430d1230c240fc25f002600440228043008e00b465b8c17191e179c67947218026004402281790a8e153486681fd06821c1c19581330a0d097e0098f39028305042258141113a00ec21291a51989050644e814119da097c6988035103e33044358d4f0e42184c02b8079179a26743c747218282207c6608057113a33b412f8d31006a00ec390807919361e442fa823f03a641fc10282bd057e30ac2f18d8090d7050440f8cc100ae2274676803b02ee05ec43580130e422f4c64d486b87da050444e817902f621ac64d8871835e0114015486b913a207c0a08cc119da015c12f8d31006a01e43c8907f0bce1c8402191dd1855207e0a0889d19da097c698886b07da143402180451856326c2f38225103e344402a8c4f264604fc571481f82822274676825f1a6221ac1f6850d008a326c2f38043103e30aa435c03b02ee05ec6a7886b193608fc02280ac90d7016412f8d310e42010c61585e700b2207e01a80790f2241fc8ee472184be34c438fc17702f616a66a980c084bf00ec0bc817702f60fac02391a5015a087c11f8c9b0066097c66081b10a1a00ac6a7805100d201b403c8c09189e1e443c790b721f643e424488670bca35f46c28c5d10e1097e019805700f21e443c790b70cf643e42d3887d03be302412780bd2386116a0a0c89d007605dc0bd871f07da16a40a0802d006a00cc018850d0e4202b44428c38828316a438f889d0076050412f881f17f2097c01d83ed0a1a4c9c0238043008a30046108c9500a601e40ab8791239242dc4358d3c903f227438f814107da207c28680471b4e338240fc89d0e3e16a40a0803b103e22146b8868719d1207e6708cb7160a015c40f8078910b17cc922481f99c24cd45c0425f8076024c0b8817702f6004c028807100d602b4442823f18fa325403c8b83196e097c60041418e3e227401d837302ee0da40bd8141103e004c028806b04ea42d4056821f047e01e40608c911a4a2e02442cce9110a32fa40fc1410b521c7c44e803b103e2fe66038cbf00ae2fe2603c37306d242d405e827497f3181c5fc4885980e48d44424bf980760dcc1b490b5265609d240fc1410b521c7c1f6889d103e32c402b8bd100863afc60d4bd182f205dc0bd802b015a06bc10f80c11921207e5829335103e014c03c8b818f1e19ec8788d34960b02bc40fc687103d050644e871f07da143402280430c4e01c42ed803b0282345c60d8c150d0e30c431e932717ea014c99280c1186a087c8908b0490d721742f8821f00fd207e2a885470a7e153485e80bd1ae116a6348881e8283004c43a887920fe42dc18383fd00f201f402a813f0282304c99185a88283050407281bc903f207c44e80470922319c22e8468903f1c7c1f6850d113a00ec0bb817b015a08fc1004721992a30842fa823f03a60af4102471f913a00ec5e88c0b0e3e00b401a803300623034390849102ee05ec056823f192a116c8d24721807605dc0bd8bf9015a08fc64a8c150be6103426a8c2f194e322488388908e3f1a44390803b02ee05ec40f805900f21e4485b80ad0e3e087c42e8bf88e3f016403c878f0cf61e4485b907f007618f404981770a7e15340bd80ad043e08fc42e871f191232540d8862107d617cc2068655185e1b3426d481f807605dc0bd8d4b017a02b4602821f047e014c64b80790f8a2172390c03b0c7a029c0228043008e024c390879100f201f402c805700aa04fc6948c25192e32ec62685db044a4c8c6864721807642dc3908c21192a17740de8659056217c469e4721a0fe1c7c40f8c248e3f176c1f1817100b2181403c878f21f6105462d871f0e422e040d4886a981700ec0bb817b19ca01645f180790f220c1c85b8879181602b4996913c9817) (ReplayFast.packedGroup 6 0x115422e83ed0b2605e40bd811b173a006c06e414182f205ec1f58047023724bc01540b580c606ec2ed803b084a00b40218045014e2e3c5ca865b17ba178c15891e2810f01042f390f880c700ec12f808700c60504690893f266d018e05a801100d6030c1f6825f0a1a00ec0a08087127e018c2208cb680c705041fc808707da097c28680b5002201bc035803b06d20dcc13a82dd127e05c430c84250a8e153403187070a0e4542031c4411a72256403140b5810e109401d91a5028202d49108a14816b00ec1f6825f0a1a05041b9836904ea0b7412f8087084a00ec8d281410236489405a411b807600d40b88d2d1802120c69c40b5810e109401d91a507da097c28683f9088232dc6378d39221e3122043c3f904be00ec0a0837302f205dc1b4817b023624fc0b8808707da1434228922104ea11a485a933512b600ac02880b5015a087c11f894c816b4cd403c878f0cf61e9405a826317ae09845fd40b58aa2151c29f854d17d2098485e40878076050412f811b02e224fc04383f90bd234a412880110046008402880790f1e19ec05a8069197645ac4358d56816b021c01d814104be046c49f8d2904a22f7c1fc81710022014403c878f0f4a30141b780831aae097405a4251807605dc0bd80bd015a301411f80530e3e325a08dc08707f2095c6a5811b0d12355a08dc257010e00ec0a082510c3606c42f4863d023634a41f585d30b9e195208dc3f3023631ca128c08704ae094412f803b08fa06dc606447d84ae021c65d805707f2094412f803b028217a464b803300f21e3c33d916b1aae18f430a871f1a5219541f585cf0ba631cc6a5825f007605042f48547081a197c26f425784a2097c0a0803b02f2151c29f817b07da14348ca847d0056095c2d484871a5a13c4637448787da14340bd8179005606bc2438177006a01e43c8907f2656169c1fd80ad043e030424b8122890f121c65b45a98a8e14fc02b8cbf18ca13c62ce84df8b2624ba12bc3ed04be143412b805700a62fea12bc36907da097c286837304ea0fe40bd817908fa00ac0d7894f04a2050401d91950c3219dc12b448782ee05ec2d48c8e88fb09440a0803b232a0fb412f850d07f20dcc0bb836902f60144035827505ba2f4c12b42dd8c3245b212bc2570d1234b48c680352469095e0bb817b194616a469c425184be0fe4043801104a201440118d4b0a1a01bc0358c9e84a30044128806b018509460088051010e0fe40a0803b17be21f401780790f1e19ec0288d5722d632ec03490ee810f097c0a0803b00b2021c017817104a22f545f081fb17b6058403e878f21f645ec5f7861708fe2fc45f442518076050412f808702e200cc01a85e904a2048c64a840d097231840ae859300fa46fc3ca42518076097c0bb817b17a505c6019803502ee05ec49f84df17a63252043c05904be050401d817702f61b843f78087127e02f4056821f047e41e40608b82810f1fbc370840f07f2097c0a08087123607dc0d8809302f205ec034802b07d6094402c80790f1e43ec3c8907f02e235c45c28d2d0246182c91185e7082a117c243923c84a305ec0bc81b100560fac207847f18fe046e22a8468810f024c02c83e502e2254c30880af0f8e019c03c87910f1e1e4c33d90fb0f8224cc8c6841508fe11f45c48cc918ae06ac18a9181028e13c412b825105ba046c04387788c23103c56490ef0c2232fa3f7c03b028217a431e86550282185401d863d0dc2016412f85e906e605dc1b4817b0b9e01e43c8878f216e19ec33b824f062a219c13a9111015a0fac02c803b0dc201e43c987ef07f2087c11f8289077e0314472894d98de030463048e588d2128c47248678076097c1398867043e08fc64790f919ae179439b8ccc90cf05dc0bd80ac8d3f008c88c45cf8c2a18f42e785d10d3d1b86008803b028225341b7806700d200842f48615004618f42e9805900f21e3c87d867b0cee19cc12783151882219c3708cd086df185431e837306d243dc00880210bd21854011863d0ba60dbc2a6895f0d521adc0fb91130cad257e01085e90c2a008c8c7494d80b201e43c7867b00220fe40a0895f129a01b456c85a70c162fa40d281f720f12b6602c80790f1e43ec20a8ad909d6315a56cc48909d62fda4afc05900f21e3c87d867b002201a40338953082a257c8b584eb1881257e008806900ce45724a9c60b0c2633224a6c40f12a64cd418a493398fe45ac632487d8042008c2f4886b8c7a18542e986730a8e0da41b7854d12990fe601d83f912be33a401d825f10d6339443e81410bd211541f58ad900222f64010802f08fe25b467b893319fd2b6601d825f10d6339443e8059028205dc0bd8be3015a087c11f8c9100f225b43c88cff216e43e42f286ff19f5257e01d825f10d6339443e8141127e338401a8ce500b2363403c43f984be21ac672887d07f124fe22990e690fb1094216933890d7097c01d886b088e11046748c7d19c121ae435806b17fa0da41f6825f0a1a0dcc13a8cb100ae050430c803b127e2f64907887c927f21ac0378c45029a0da41f6825f0a1a0dcc03582751962015c0a0861900762f8c03d878f0cf6098c43ed16d19ed21ae1f6825f0a1a32c402b8141007600448ca8ce108822f4212fc0130022011c12f8ce10882004c008804304be306c0228c91008e33840a08c3d23ca)) (q (ReplayFast.packedGroup 6 0x1d02647c5831eb132262b1838101c6061a429c12910a5172e2069263008e090a2e2c5c50b9619ca371c38f20851aa635582c8896712cc37186bb0d5131fe3318f1298fb10ac7124c13871e304a63bc29105fd31ce44f902709e131ae12d8f1098cb0db412142b985720de262ec2910dd60c0262dc1cd05d53166212862c979b0ef45e64c57898a1cc25d6c5731759313e40a9027183530c62b2846f0e6530361488c0d208e1c9c6184c4d874e0c441e64c4987024072622d1170d65310614980cf058d30f61c187308ebb1be43ae4a1987020dfc50c4c398cca19e47694c358b0224ca618c291208e0ee43948b82985f1b2c08182cc985746a438c4c298ce243625e6c6710cde2f32612c75f0dd6451439e4c21838e0b1a60fc0930311306e2c18fce883304ac20c8508982f06d45e94c15a0ce0b72609d0290f6a15a416e87330126191c8f84c118e5208541bc4c0d8732073436482c885bf0b7c1324c0b8c9630261048230980f073436482cc980b15a43994c01a0521cca5ffc179052641125fdc569071e2fec0c34bfd839603fc16647ff8ffe22aa5fdd06720752fe63f087b881e703cc082802a97ef0e6c89a4bf5875229a25f8c63d04892fbe04992ec97d307cc0b64be78b72467a5f1c1c105992f861b6835f06e608625efc36d06be0b225e8c6390e311aa614a86a88c6b18d45e84bdd8c721c525edc1e306012f663258aec97af15942b48a3a97ab1ba48444bd3852600aa5e8c6c90e292f361cc904520b60a542e94bc7808e117210cd05b04320de25e0c3a715152ef61d483a716112ee6023840c975b04240cc4ba1a0522e661c18b88972b19c42e94b93874e415a5c8c78d07992e3e06d86ab09b92e3633086968f470e6c3d14b898c924ac25c2c10309b92e0e2e986ef03e20c025c0c29110e11bbe37286ef0ba52c1e23c87e390261f8a582c1c1040d2b8e1d89212830315240c04ad9871e475a564c03d2391285638e8f3c84a310ac12841bb807a06ea40fc441103d25b602b910a92bf0e0c989495b80ae4c824acc4352651254e21a896c929f01048ed494d8bce47a204ec6cb013924ce1d88fce92371764992403b8bca00ea472c397258d221625692e68d9f1254367487d833a4c3a43dc3871f5921c61cc926a90d7112c6fb41b9807a06e2107c03f23b905d602e9178819b05d406641ad835a083a433c38b0cbd13c61d784f086df0e741b742dd871e0b72407c04124450c5603283148fdf158495247d7872e4afa3e3c4412305178e01f85e28f4b058c9564591873e16423d1c5731d651dde2b6927c85771ddc8794195872a065212ec5f504b905c615d817081bb17dc06e450d87da14323a3c57525f9108603884208e43013489d471f8ab21b8624f85948cbf159c98c46118ace0f343ec93188c1715f424d9288813b0a44084809c8b9f0e3c2b487b52052061c924903a8b531584071838f030d15461ce81030da20b2a29ac1e31f4513c62c08e3e89bf161c1dd8758890f02a495e42dfa04e1d2c3a3853305be0b6a241c36706b6091223ec39b0329107e1dc841e88ab0eac332828520e10fe622f855f0a690dbe362873a86970db41ae81c104890bb613b827b01124852175c3991e9e49aa16ec5690311098e374871284c31b9c8c5425f8cda2c3a12ec045047e074a12bc5f11055094601a917684430bb41a682ea83bb0d2c1a4880e837f00cc2ee889a8377131415880ea82e30344351414180ae43c208dd07f216e432206ec04b22c502d60bc817b10e1018e31e80518c3e19ca01dc2b10379008e00990a6803700ec1b9836900c6006c5c68023175a014405a8ba90c32037413a848322da2ee206ec06300462eb402881bb007602d45d49195174a10e41f6850d03ee010c5ca8b8f23ca07e45d040b580c6008c5d6801b17fd01460318023175a2ec43488b9c8047006c03181bb00760dcc1b4802300a209d413d80dd1762046c5d483ed0a1a22148d880b51749046e03180dd1762006c1b480512622008c0dd840f0866046c023845918d5046e0bc817b0056077463540dd8076006c1b9836900a209ec31e82750046018c0dd83770aa205e42a3854d0bd207dc90c90b3235219545ca8ba51752087c020842923a212e426084c3177a2e3c362811e80a3008c00d80630076014406e861b22da2e340df8bb881bb018c5ce8bb118b201445f3803a80a3008c031801b171a2e7401d8b9904b201740288ba9062a1f5441780dd176210cc244917b177221ec5e040dd80c600ec011801b171a01445d4848910462ee2028c1bb173a301c5dc868717620fb40bc817b0bd21c844a7802b0caa06bc3d1402380c606ec01d801b173a0dcc0bb836902f6008c0098051015a087c11f8b9501ba10948d28ba5085210fc0438ba917621f0c286867b173209d48b582dd1771037603181bb0076004c5c9817b02ee02b411f802308d203745d4850d08a2080206ec01b06e60da46b1803b00c62e7400d8b8d01ba014408d806d1732122418a8bb90faa18f4417822122f62f0208dc40f0a8e15345c8850509d6299a06ec24f04ba09645dc8be71731006e03181bb017a018c00d806b1752019c5c880691732184c028803b175a10bc23f91d310de2ee44188bc10fae187418a824f1ada2f1a00dc063037600ec2a3853f017a2eb45c9859d0b2605045d2843908d2) (q (ReplayFast.packedGroup 6 0x4ade2b584d70a82167a15dc37d050e192c15d52b18ed61d1a956c56b205d462698a86550e524622952c287134d4a4e1c9823aa5130e0c143864b2516269a93fc76d2585482e362920aa4fb0a1c1e55271861a0f2a821c76d208549ae1de8756a4ab18648a851298e3a08248948932a4a30e1c0c34c5d864231728f0c34117a1368e8e58da292b300cc4ac50eb874243aa29ac3290a692f5e2ad8bd698370ec460d409d8736027201dc03d007521f61c3887c999b0dcc00d864706c20922176cccd05d9016e02d91e0a49f0e0c9494fa180ce3e82629c55b18a510062878aaa81ef100407b802a96070ebc58141898702062262dc5eb18b54936164923f058d49261c68730a34704b48d15241874a0de291ec6fb0e2948d60f98714a33f467c48b404f8396013a600c383180130be19c8c2e88af007422b4189992a06228e1c0ef238548c62be8579158148ae2fb840ca04b419c42d45cf8b9e0b741b69024a44f21842ca52238c4e174a90acabf2427143c55c52118a1e2a5210dc21b0c89483e1c090dc8a93152429d84daa4170e743a05163a2c622da8ffc36506b60b228fec57d075643728f2c1af23c947ee2ba8740a3ef0eac50a51ed82c20a925d6c39b175903de25880f68c230e2c30851e9870206228f2c1b3048907661c181d8a3c7191c00d51c3896a470a8eed0b9080a1dec2fb82cc992317ac2f782c896ab0e7464849ed86fe295a4f5c9ed13d6145c5aa49ed8a3a143c4f651db8aba15642ab8a368d7f0e7435f8740a3af0e6c60b82cb059206bc0795195835e46528e9ca4b10ce28128e8ca53157e193c55640f7852603da8e4c5bf0b9a19728e1c29323d946fe2ad855d0ab228f28cfc19f11c129062ad855d0aae29028cac1b103f9463e05680c6a31b1ed4433518b9526067c504499d933a27340ce8a04933b06844ce51838be610125dcc5f317711bd61dd86f51b55013e07f804e88e311c45704c7780ce01a463b517f8ab6156455851798ab615645a94bd3a0b62f4c1bc51639076165263cc1c118f145761d382e696d7156c2ac855716d5456e2b98590a2270cb4318911299f7007c00981128d731ae467d513b90ce1f644d347dda5521f744994d3d8ae234f289ac3ab1589197e04c864d0cbd449e3a391fb254544862f886589c7f42440b742338c9a02641194c05871e1ed481482dd180a024c71f511d926641968328b88a2334bdc32a5117825207bc18247118bd217c4388511383d6081208cc1191515443e2f49072910b15cc442510b80f61f1487c51078ae6065a7a1c32b03c63d0c20f51058bf21b4a87bc06d213543d61ca920a823304644eb50f3815643c607c81909aa70edc6a950ef836a00a40108135061143ae32986c10e7543a60e9804902dd43963238454909b0e1c42650cd868205b2426c563109943260b98a0ea18f22c425487a6989f313c1e550c58be21b4a85ec3f51f8d14d60928534a15f2074278508b87060c343f79089a08243fa83cc62b0e2d415e365922a9b0b44fc119474d875e1d32408c0e11b09088e1c2822305560a7c4084d5f872e0ecc6af5043872e356a7e7c37d05693eb6580830d16113e8e40a8f59a04e33a27a7c3830e653d1e70284331c011a9631186a49e7b08241c2879c9e7319e43144f33a5964c340884f25a0fa1e74153823097b341a48d74b7397b22dcc3268af897b319245ec4afd87422bf275fc1c504853ace1d083789a2334448214e8181c2042c72f4e598dd2459a71fc647048d36561d68d949bef1be48b34dab85320c026d3c1e3077241b2363c4d909b61b1c2044d9f8b8e17343394d978d6215840728f8c9b230ed41c991248e9b16043a64d8d86560e4c95b4d8986fa40726c2c0e5147d36061c48b889afb343483387ee9ae31f646864d69871e35a26b6c313192a21ea6b4c8b111722e466928b909ac71bc438b4d5f8eda43926adc5711cb1355e33186671639354e1c983dc96930e9c1d58b489a9f0cac180475d87761d726a5c6190ba5350636187189a7b1b0c39c465fa5522fe432f4d398c72081269ac30d151534961c78d248a6b0a5c29a4d31875e1b5c89384f08f07037c073878290232044455872e9a5b07bc13a426b852e0de2133c26b069e099a694c6ab0e2534963da902920860ab481d4d178d8e1ae45ca4d11856240ea686c3870ac603a40c34d098ad203a493f4d05902e33fe1d383cc91430e3c2b487b520520b744508732967713c459d47b78f6e1fd41594cfb8d8e174a64fc39d1d010f6e1ce8c9f07b533de1da839d066649c2679c3b511c933a61d5884699cb0dfc1184b958cde2e5211ac37f04693386009810c99b70e7436885710e81335e09b8e8699a3227c81d41d1882e116a08cc1191579041608281d1059933360d981b104ed332689f872e8e9b1b5c3a64cc585221b2435d8b8290431ca44104cc18b82195a610c0431841320e1ce86c51905327e64f8746997f1b143af8746997712d42a949a786fe0f3a4d2c9a5134e00aa084c6cb0ae604222d0c3bb0b4132de16385f905950426084902e994f2fe411a477f994e1cca16fc3b10fce0b7a0ecc3ab079d075e0ec81d70efd32c60338132845f08241174cad9162211a653c52b0e95328e3c588b68f7705cc3dd4c9f85824b2a64dc365192f0cdc4384c958fb20f32649c211048932462ba92cb0582) (ReplayFast.packedGroup 6 0x34cc01a80790f221e3c83f867b22d635fc8508d5107da187c2e985d50bf246142608d8287c3264c6a8886f1342361a04ac5ef06560cdc1a081fb19862ecc67789951a6600d404a844124720fb45d980570e521c9c0d787910f1e41fc33d916b1afe187c2e983e10baa07246169185019e476204acbb31a6600d46618d51054a0254309803500ae1c9491c878f0cf643ec0ef86b5049e138c8b88bcda2c2361a04accc300ae33bc04a8d7e932b26544d0c7051b15265666189931aa2361c4ca8be5005e254a4cac9931aa217ec02b919d084a498c25c877d02ba31ea4c9c31b0c3e35fc6778d1d0d1235aa2f7c5ef0409257661987149113056c63d46339aa210d403c45ef8c6206bc2f78ba3111218cc39487270636174c4ae8d2b006a222c4c987031acd264e65e8d61230e25ee3ea830712b525762a2836b0e4a0dc42a58bcd085a264c180895d0c7226844bd86d70a0626524aeccd31a020dd41b586391b7a09dc6d2825b12b9264e5e6842d0a7a152c38186ff0c72135c4c984c11b5d2f365e68d430e0635225e6ccb9230e1f544179160911335cc0d78bb30bde18c418d8ba717461ca439385d3173e2e6c3948725111236e45e64ba38e521c9c1f68d4a962311a4638496582b631c2319c6331a160c6c6b986311a2518ce6d48d0f0c66344c1288ba28c672e8c6d48d0f085a32d41ba836b0e4a06bc2f78cdf12ca18cc30a82771a3e096c3318b1092cb337c65a872906ea1c9c1b587250ba636f413b8d1f04b6198c4b24dbd8e4a17126dcc37506d6198412d82770c7225726d4c7290e4e06bc1f68d731a2617bc6a54d738c560812665c03121410146394872500a12f363398bba9793110c92e4bc5888234ca574cd49085a2f2a445c889174e10d46954889885211045d54805933a275c401ca990336283a400c6871ae51f4e219843f1a551f263438da88f8b1a1c665472d8d56191c39647a98c3e19f22d9ccf90d0a33aa2d7c68519ce187c67c43e18e521c9c0d7831b0ba634cc2fc85e31b050f0630e867c86371ca439381af07d617ec2e943198d1a331a18bc6871ab10bbe3488d72854b3544699842d17650a3e2ed85d91a7d06ee11490f8803b007423341ad893e1924629416b872a0642090c6651429032e1c6864b18a5020e3928bcc80c30e742b6927480bb1ed481483e1207500de01a85df07f90026114910a8007002421287070e064afc00140238106384c71740038e061bfc02d80090006020c0b58023088206b47218e091bf20104155921f0f92201401b831a80473f5c7aa8e231f8207dc9108f3b1cae00cc14d87c5243d000e381870700b6002403080231f8e10947b780cb1cae017412c8083257e388c7e088091d5a0b5c4b681db00061f4c8a7812109c6402a065d22101063f02030c703084a11042148061101238ba030c70300b600243838429088210940b592bf1bb238bc704922105ae01846de825903b61f4c40283191c1200de1e38dee804712440b540098e0600240118037019638d20d6c1f71bf5032e22392291bf500de7ab92291c69008e00487031c6a1c0c37f8009006e008c21280cb088e42e409140cb8e061bfc00480370046109485c8df8806f3ff42238e428047016c3818009084a202401b82d70c6e0aac2f28023081612e4065814f062d032e4018801111219ec2d740379d5e111c6ec4023805a012c74182a4801310948cb8009084a185c011400d95d2487a004c7030dfe18dc02d80090e0e109485c81fc8013486421281f71caa3cfc9168e831c9a00246e48db9006e00ec15287c9001a477a004c0330012487a006c3a70f92222c3d487c30bca075436a8009178a2f247048dc91b720f0426281bb044e1acc00680cb051e16cc6ec82ef03e61fec12781ad0f3900263e583070f921ea44ac8e7f037600245644f3f9c8610d47f54e359c6a10d42238fdc9c6b38d42178e2e9d0705840ac8dc89cab37e421a8f3e9c9b0aa41558e829c2711047e0416b82d6388c21c8e3482d7111c2208fc6810710a421a8e2280b705ac97387070e0618dc2128e13088e10d47d28f9d248a488440492291c9a39547558f53005e014c041814d00ea1e3c02d82591ec505ae38387031c261c0c38392e726223aac0b58f9d029a1bfc7d986370c724c4c9878f4b10a105ae381870725ce1bfc9888eab029a113c9198fb300960134166816b1cfa3cd415889e4a62712e4262840b009639f2988d2e70e0e1c0c9888f9d089e2022988d2e70e0e1bfc3818fb30c6e4c4425c84c51cfa012c31c840aa6231c0c383931110a21e64771815d00f94c46381870700b24c4c9888f52a6274b9c38386ff0e063ecc31c81f71ec63cd42f28033034a393490c91a51f4a1a3c7d75311a5ce1c1c38193110f1e19ec87d86b509c6184c38387031ec605d48c083151caa436e16990daa6230164771815d0a52164c7d292191c9a00bc03b530f829a13ac29252e78e061c1c7cd86ff1f66384c3e388290f3200d4973807900b201547ce8eab0c72202235ac6130d694b9e383870325ce3e6a2d7c6b30b5e1d42984c1491b9d4bf63da92f790c2405a80cc3ab0b0240640ec52e78882384a8b1d1631d6d35c66b883c8a58f37fc2148e00a5870e548834fd19fa24032670c01f19c14afe95f816108823e6a95fce231c2610a40a78e2f101237627e8c4c11fa1)))) (q (q (ReplayFast.packedGroup 6 0x10a42198e1887d710943e484a507d60fb444587c907de10a421a8ba517c92ea621f8e2687df1f241f583ed11160fbc5d48be487df1f241f583ed1116348422083ef1f812f961f7802287e311fc78843ef87de0fc42cb85990aa52f3677284331dcd2e9e21f8eee8f931f241f683eb174d2eee2218c7c974f2e9c70a842f1c2d2e9e21c84291c491f2622087c89137226c3714b9ba04a219a569c285219526862b4928322812656441869293270704123492192420fb41f589658c72116248dc7b520521b8c262903a87bb0e441ee48d387560f3244dd0672281225e35580db17f521be3de83f8900330548a044c38982130c5fd47c987da0fac22384351f6900262f080088f8b16e499747a980aa00cc0a5807a8f2f0e34325855b0e651a962368f408cfb19f474484ed1de519f627584e91d2119ce3398e63098239b2339c4c509863ba2319c4811ca106ee2f081ba8c5301041fe45f98c4a1c522f7c25b0281178e02b920c8b8b46f48b445af88d231a226acd2f0d2234ca18dc0590062055403d431988d2323218bc46918d90bbe01a815b11350afe4ca8bb280a310cc5d5400b80160afc212909d057e014400581f71756112c6a842bf801607dc02882ef1aa2339c15f831685df06bc00582fb0bea189c0fb82ef19de33d439487250cfe19cc67c42ef801607dc0fa82ef035e0bec2fa85f90632189c18d43e188d231ea1e0c68d1add0c6e394872506361a3434386731b1d0c6e01a8d131b060584569916886330c64028800b03ee06bc6958d3319c60bec2fa868d1a6d0c66028800b03ee1ca439381af07d617ec88882fb1ab235443438ce685f71ca439383ed2445014602882ef801607dc5d98b9f0e521c9434390d51775014621a800b03ee01440fa8d1305de20c43cc923685df014400581f705de0c6c3128bcc85df103c02c8051001607dc699803505de1e3c87d879120fe1f1c8b08d831b0e1bf46c542ef801607dc31942bf8e521c9486a405180161ca43938605086e01441f585fb22220afc394872322e60bbc34386551b1d0bbe39487230caa33d215fc2bf086e1e5a15fc00b00a21ca439385fb07d644440fa8cdf0d0e347a028c25100a1051e162825c80a3014469f85f90016338c39387250d1a34dc3438d3b0b8a20aa04ac7270e4a189417e86fa80a310dc302800b03ea01448dd8879060e01f44b28d0a80a310dc02c80352496464a005c5ef012a002c6598b9b00a232e40a382511979051e1f687290a9e0ddc2a2853d035e051c66986a50bea0c620a3c4430bb600d439387230c064c941268875183241fc15e82ef22d212e48828cce80a3002c659809500a232f418d861f0f89014600585ef012a2e6c21b831b0bfe01440188c1901ba333c448887321f60be48b0882509c6334c62182fb1d2d0146005809519662e6c18d895319a618743e2400b80a2051c439867b173e002c5d5806522d62eec4c98314851f0974063400b80a202540a388730cf6181c3948727035e0fb414782bf0c3e1ea418d85d3049e2e9c2fc81df001613045df42bf80a22eec5cf868701290a3e0288095084a10fc85c8ba6828f01440a38ba70bf6025430387290e460a3c8b98655176d0a3e0288147174e109485c414780a22e7c04a86070bb6234c3168bab084a1a1c1f08bba80a302542f781470fa241fc15f85af012a0afc1478095028e19ec439925900a10afe04a8051086e051c33d88730faa0c1c2f782bf0782464c67e43c18bde02540a387d5060e19ec4398051086e0afc02b92530d1a22445f689a104ba364a15fc5fb0e4e1c8c15f86d309aa1c2c3144051828e19ec43987d5060e1f4483f80950bde01441e085e28c5321ac61d43c187820c6a028c0510bc716bc14790368b5f1c9c39182bf0bf21b4c25c870b1a920bbe2ed84432309014624885af05de21bc38580508b5f181c62c90b887830f0434885ae878333ac6a6861f1001051e04a844b028d01463e480511acd0bbe2ec8d771a3a35720a3c0950bde0bbc0a3870b1a9200d43144147812a0bbc2f1867d00ae17bc04a82ef028e21e4183887321f645ac8aa8607112e0b4c0a0824f1a76300c1e091531896019c3d48d2b0d6a138c88480790062308a3d4c7290e4a1ea21e0cd3b0e521c941e08d428cfb025417785e310f20c1c01a92388bc70a3c08e41478c0e015c67180350bb618a467e862d0bb621d443c907f060e46142f18bc90972307409f8049057a04440678c47028e31a2314c5db0e4e1c8c15f85f90da612e41fe907702390bbe04a85ef03f61ca42a783770a8a14f40d783eb0bf60bbc314867d0d4a340448d8cfd0e16341a33ec629063605041278ce7232633f4380867c90df17ec3938723057e1b4c26a886b183918a643c830700fa057463442ef80ae02548b5862910de0bba4d0c5fb0e521c8c15f81c10cba364a437c9a1012918a604a915500ae45ac3148879060e494c43789a18282264e127913090df303c05e8bea8c53015c8b5831b0bf60fac04a85ef03f61ca42a783770a8a14f40d786290c3a1a946ac88910e023682314c31b0c52187c437462986363474314486f86360504127867d8e4a3ce21f0c72906ea0dac392861f239609d433e40958bde07ec6618bb3012a31441f0886f1a66264c4cac4351aa121be2208bb287c307ec5d9805719de1ca439381af07c2) (ReplayFast.packedGroup 6 0x105427180948237014400685dd0612046c101913d10f20c1c18b82ab12b22efa08dc00b06e20d8c02882c90612046c62e8ace82370c24391864b16590106184800d00a2046c1f0846116220c5c2ee818d09aa09446ae847100821774393872320fe42dc314880f010e06f425c829d0da617c43268d5489ab177439385450e46152c5d58bbf129a44f414e887520fe42dc314880f010e12e436985f10dfa2edc2818bc30c9e13a45b3447190ea4c9437e8d6088c3002c2348c6287c342741814309801a0c0c2258433213a2eaa181c00d0c56014418142fb8afa227c454902710761d2c342859485b322a43c5887c857f1e34152c30d19fd080e6ae82ab1a1d060e0c1864b0c922b420c1cb350c9a2b5a006c00d0e4e014439483eb232a18c4880414b801632a41548c36801b002c028811b04060f845d98183057e2f140d882fb1a2631440a580550016327401985f7001a360a0c1c1b11766060c40482fb07c2110469985f70e29060e0058c9d176600cc6898d5100b20afc0c1813f00f61e443c790b721f6487c6c186fd22f6361a0c1c2bf17660a940058c9d1a260d8c1b88183247e0b246c182ab111227920c1c00b193a344c1b18371058e060c61642a5854a0f82028c11b05b201441848bb28633016421a916486130c643828d87213a35440058c9d0066254a02fcd4314a9014602882d90631014618484910236002c382909d08e22e5c5e18bab0352177430183e500a21c2c89e8bbf10ea21cc34e84e921f6223c43686dd0db210541d7805f0cd211846474471a13a112c234811b0e0a002c6318c8718ea17748b0916f26490f0602b925e86130b64184831886d73cf440b431980160802184c30905b20c6467783eb19d61c9c39491110d1633d42f98ce3087616ba18cc30905b216cc677430985b20c2418c836b1ad61a3c6bd436b86321a441e0431986321ca439185f30cad0c66005837506c6090c8d28c5c86130b641848d331ad610e416c83e106130c243488d2f0e462ebc18c821f0cb50c66005812300821ca4391885d0f96195441385f10f8e35da184c2d909aa0b6408d83090d1a1a3c6b543099ade35ec21d870b07d635ec00587290e4e17f46c983090bfe181c2e981b1198d0c260058ca10082171216cc70f02350b0633386631631046e08d8d67063210d45e5411b8bd636cc2a2836b06e2152c3118d490236317c28384ed0842336418482e3168611045e5411b8c4617ac6d9811b244a362a08dc00b195e35242f3804105b21c9c3918603087e171412690ed1b5e30ec43a82c1019e058c83f811b0c52010c25c90c508e1188e31186191b161a7c2f586230c4e186466c89791795188e2f58db30c46362c0058caf0bba1ec49928875216e2f2c019885d12f233640d882fb0be632d24bcc00b195e36cc6c585dd264a00cc43c830700ae01ec0ae8c8c8f63188c6c5869f88962f2a311c7290e4e17b434f90a68bd70c642f58d8b0c4646d439487270d3e2f2c2f684411a9117ae5e5880918be05340058caf0066112c02a807b060e21e42ee811d213a336216cc00b05b2081a181c00b04050b66574871307d62ba46d98bcb1a4e05840058caf00661ca439385eb05b2174c5d1861b1ace35d466c42d995d236cc5e58d2702c20c0c0058caf0362336416c87b112f20aa42208c3b247e3522574c3eb1a4e002c65787290e4e0d8c1b886170c6e1bfc00185d31b5e0b24155896a860731dc5f98ae91ace10841b583710606202438b4c7797e606c45748d6705f6349c0058caf179600cc2f585ed1b5e352490f87cb104e1f1a574c3eb17e606c4693800b195e1ca41ba872706c60dc463b8d8b0c36174c2f585ed0bd232446d78ae91b3a341c12282ab04522b3a63bc00b195e2f2c69381bf02b632325f9c2d31a4e002c6578bcb06d60dc466c830105fe20246b391810faa0c1c4ac44719a9236740058caf06ea0d8c5f9824b045a11c20c2c0e3030930861f583b904220a448238bff02f63334610802b18ee34b26c7c36d06be0b1a6a5cd4b14a935661f580a521bd27ae4f58d588beb0fac2fa882a816b0fac05a80109aff005c8ab4d7382de0bc40b34d5996ae2d6428989ee9a9b462c5574d4b93fa067c5254d4393fa06744e24d3f8d8a4be269dd027183534de1be8313079934ae2c3875491a70e044694d2188b211a268fc76d100d34762be893282430ec40904d0b876a41b2680c39320bd33f6054824299f3391c75e822d1de1339e0b9838b076244a266fc3971e91334e3258ae2999f0edc3ab4cc39c6610b42348ef8997b3fcc7f686871ef532e63268ae2996b36741148d0698bb0dd462e4cb39f4a0f1c7c04c7d8222066218ec391063931ee1d78a1498e3074c1034c6d8ec6420a634c3931e89317600582448fa7036c0498184854b1f4c152465f8716197a625c39507ad310e1db8c42988f10dc70b4c438ece4a9a619c83910c5308e208848a983b024c3674c19a31a218260ac6c50eda1d1a5c2c6cb1709303e3588e6c9807499c32c4bed892e469a5f5c75f1ce12b66104828315b10f661d18198863b0c741ec42cb873a0b2a5f2c42d1bcd2f8e19f816e86970d2c43847d98fb2061a5d2c3831899248619b8be291170eec62e43eb87d624823f6c57d1d6d0a26113828905c11f262b7859e85131fb414443ef886a112c2208fb687db)) (q (ReplayFast.packedGroup 6 0x1b4e3f581d8872f128c89641d997460e5c00c8029132207644b488c70da615ac900898d1b3e198c3979273021623b407088fc8e5f26242e685bf128a195c3258f088da7231c4c489690b7e006401485d10da604445a1898083b323ac49f88db13222e8c1cb85cd0b7e49cc32b81d9178a23020ecc56f24020e0c143864b1e1e2074785872f0e1622ac76e878d0626076446e481d8c9606bc76083830556207249fc8eb0ade236c1c1899124e62504900828712e923ae46d899117460e5c2df80190052174408589730da623ac4d9893f12dd26ce4d980e511ef038447b49b39cda1ac4493497380522e8c00c810b11fa2e8c59588bc91fb15ac9008d9f13220e5c7388e6b12e623f47334973932206bc72e856b174606c438787090e0639848178e6d159e2544155830512cd25460108029026923f62e685bf0cfe195473448db93222e8c1cb80190052236c4b98951021623f407089b30ad648044dd8d9f0cc639aa4d9c991072e24fc4d94951872e49cc4a8856f24020a1c5e5499193222f4c5e28bdc97c3229c45587e10f1a08d41a783ca978b24342b7920106260df440ed27312060a1c5e28b6910392f765e9856f13220e5c2e685bf131249cc4a286570c9648044c68d9f0cc6057471e4bd3932223840cd89169333230446d88c30b7e174436988cf0d6223348e4864f201926465d188bc898f06bc6f08dc11bb637ac263896e92d7006401481110b7e174436988cb133225ac4c88b4381ca303a4bac969203a25d2475cba311d6233a3aac5cd0b8e1d645a18754979725cc6c489ba978b2da4423893892fb25a46c0897c95a33b1477182a915a12e561868b94978717342df839f177f19548f24bb78cca192c7c54baf836206d48714bab868205ba5d1c34123292e5e2b59200972b30146824b83a0521ed41c48d251a223cd25b4c3ab12712d9e1958bdc96870ef433b4b358fde410469b4b2b91c203844864ad185562fea49fc39711c224346be893491d70e5c46188db1afa22ea2e2c0e301ca23aa1cbc3970ed6103695185cd0b7e300a1cbc3970ed615b43cd85c5117a249c289892a872f0d043b5890d072e168c00c840d1a7a1b0c6a0893f256d103647080190052249c0898ad0872f0c2c486876b003200a41cb835b1ab6044c0b74397881a0e5c962440d86161dac2e385bf003200840da8917061a24446d685a30946423448e84cb081a008a58fc12d09c12c6645b88468b8b1dac2b6801900521b0c980810b0b892c463b59246961f1b0c8174ae9870e066c6b64ad78b123962568c0e91cf92b3e567830f061a231a567c8c3062225a24fbc019005206d40d782c9058e1b2c08649798c9625ca473c94111820384473422b84563b041138ed0845708b41158eb892a711fc6f1494d892e490a457c1c303f91be637c858922460f8486c488f8da247ba30cc6192355222613d830304e921b61f68e1490571bc47a144cb8ad61b0c3b587390b8a132c95b482787520a0489d4825881e129c281480f850243fa3ecc7650d4d1f0e2c287b18ed6167a37ec33d18951bce37b86f300a11bbe1c1928b079d17d610885f48dbf084484b85f584ea41642fa82428dbb0e043ec88d28d9b165461984728d7f066c1be85691ad91af62ba92a30e8e17f489046b98c8e49fa2fcc5870ada1d642fc875a8d4f15bc7f3469f8946168a11cc239047a0de230bc6170d4e0142339d21f0d3a1f0c44786dc8cd3125c44c465d8cfa19cc4fb46298e7a14dc29f875920b60982311c035087a015c36f45c38112010c1e242f98b820c8414885c30b720be22fec3a115fa43ac840865100a117e630e90810c7a025226fc6eb09bd095e12b863d0d7a19722f5c06b0839175631e861f00a1174e37590d08b8b22bc42245b38bee1d022d7c63f07d7023423343c587d60f1207bc3eb01ed153e1f591d68a8b0fac35f452387d6305a276c3eb1c7d13561f58bd281e70fac079447187d61ae2230c3eb19890f861f58b9486e30fac68b408387d6020a10cc3eb04310c5e1f58be086130fac60642ed87d60bb2130c3eb04c10c0e1f5882a84af0fac12b42f987d62e0a12fc3eb0ddd080e1f5909083cf0fac849418d87d64a6a0a5c3eb211d046e1f5911e822b0fac366409587d60452028c3eb0ba500ae1f5802a8083429c2e08466801b1624374875480030c0c84e83eb00820c2418181b1001a18ac028800b0e52153c39385450a7a152c0008c990c0a025408d86250ba6175489e887321f60be45cb411b87d6152c2a7800b0a8a14f464c809503621ca439387250a062da438a85f72222174c65281e704bd025600584e309d213ac6548095187d00061f58051001a0c0c02083090362002c394872706c6151439283710a96177408d85f7247e174c16385ff0c4a18b42818875216e00045978b2b037a07ac01e8b1f0dae30da000c3eb001a1774028830306121c9c39481b10082046c2fb85d30bfe18b443b90a910e643ec43a90b70e46002c1b88363247e0b1c36984b90a96151431285030d561c940a5818d22f613a40008b6916ce148c42e81e70ab649245878d3b113d063668782a9184d052e0a58d2282370fac0068051060601040d8862b0e521c9c08d85f30bf2174a08dc051001a177418183090c56046c68d8d551b26181489e82ab10ea21cc85b90fb0e2a06f4412800118aa) (q (ReplayFast.packedGroup 6 0x21f639889168eab23b44b4801900523a044634749861646522e2c567031110361ad8ba31ab60c142068731003200a40da81af217604347388bb50b891cc63b685a48d730c341468fce8cbb1ae483845d1876a23f22e3c7b50777218438f430580c21b4a180c665093e47da167c8e1121a006401482cf027e0c4c070810b06563982167c1b1059e0c0458f88bc86030cb445e42cf836206d416786eb077643bc1968300859f24e448688e116d248c40ec8381077e06bc1828817059e0cb43b98b82860b35a43a5855d07020f341e78d2510c21a242ca42cf8aba205c40d87b5205220ec43e82dd11aa15e42ca8c311199076618282cf077e17440ec4305877e0cdc0ec42cf91c20e041df82cf03b20ce45b48939126a197465642cf859e16143b286e90ea90bfe1cc8304859f24d417f858711c20efc00c8029036a06bc0ec87650b421cc43ac87491b62171c3808845021a0b3c1cc88cf0ad24a2448145c791c200a401082ff0eca161c2d0813d0e9236c41df81d90b9a16fc4fb83990cae171c00c8021005206bc01388450b46043405684a32286423446588d51182104467c474985fe1d942c383bf03b200a401085a1027a1d22398c3bf03b200a401087650b0e168409e87310e930ce40b6473186b60efc0ec87650b0e006401481b5035e27dc3988701059e211408647318eca161c3aa454fa3c64792134c66704d10bfe1df81d905fe0c2c2a785d193ee0e6411442e3836206cc1718d9f04ed153e49c88e105fe24d418583bf03b20e041d585d10a9e197445845d191c20bfc2e889348cbb15a40da81af20521cc48a086ab05920e6449f8b891295174618583bf03b206c40da81af125616042e88301175e47fc48486ab1e3a24ca2e8c30b004200a409e816c8a9f1b543a4858112550c160da81af058f0b2444b82c685ff2e8c1df81d90b8e06c401080290ba206d418286fb064227dc1ad813505fd0c164708db1077e076418288e1070224ac5b48939079a205481384f112210c160d8832112a20c12205c0bd048d08a65d1822904b6006401481af004e102c08581d91176153c7628ed91ce2239c11380ad1c95153e114840b036206bc100854f0cb907fe384870b03fd22ee46e88bb033e2362451ceb91daa3b5c72f82b18bca1a7426282b1188a00ea3ddc7b510f9197612d875303b200a400c810b004206bc3878709100a04cc73091431d76197476f4673835e39dc7af8ecb1e3e054c32ec2b11185153e12d81d90052006408585cd0b8e06c40d782d3065607fc3848703175e0c1449382e30cea25444028e5f1da6138c7658eb91daa3b5c01e86090ce5102e19b91948453096c00c8021005206bc013840b066e07fc2a787090dfe1b148e4865d05c62ebc09988a31dc63b1478782290f75228e8e483c71f5e3aac49f8149118119768e48ed91ec63e3c0af893f1181102e205825b03b224ba205c91d081615cc451865d127a22f418985cd0b7e06c40d78657040206bc31c894112923b2c4a18eba929306bc3878ec51db2250e114852112912506787870f1db924f648e840b0ae6228c32e8941239225e41438ed08cbb096c0ec865c914717342df83a30cb21d0232ec8bd034224ba205c91d04b607640d881af0cba102c100481f966a0d346cb44c7851a365a205c0291e6600642df870f0c72102c26389990342228a263c5bf0032102c0148111098e3bb440f8e70914717342df865716e63f444d8465d80523ccc00c8111123a096c0ec85bf0042009c0ff8639081619744518999034225c44cb89a513620c4c1fa8f9a914717342df81ff0cae18e412d81d90b8e008401481af0e061dcc4938753127a04cc23490a70a12228a49ecf5d1ebe39dc78f82b10305249e0d881b50776353a32ec5cd0b7e07fc32b8639003200a4088825b035e25ac001865d05c63b4472f8ecb1d720aa40c1465d8b7e006420580290222171c0108baf0266429c8a185090cb924768ca870d036206bc10048f78ab630f21e4c2810791236e1c08c951911233e1d38910918b1d843a345c58b8a236c46745c58b8a23dc4b743d98aea0f62451c8a3118e0a1c46048a38a4214644dc4753959e1d4a3ddc94511820c444a1475392ce25dc18988c487ab0e340d642e385c624f4143895685c70a0c142894484b706d40d783d506b6096c19982c9114625d212ad02705b609543a5425b85c6096c1ea83b51206242414186d3067a24bc0ff855b0c5618e448e84a10c9640aa171c3d5126a0ed4484890304b624341d980290042347c09988bd05060ecc488830f03620cf47a881ff1d323d7c17186ff1ec1096e3dd89350ea6249c2ad871b07aa0ed41d983b7074a06c40d78903121a24e44888909071a15f4146820904b6227c399866d0e9622c479e8cab0452340a12dd02705b61d2c681825b19a91d4e3dd83d5076a0edc2e685c70b7e1d4c32b8903127224241418bb693034acc3cb49278da624ba3ddc6ab0eda1d1c1ea9043076a0ecc1db83a5120624e4486871d070a248c4938911121223844ee828d04121eea4bac32f03fd25ce630822918cd24fe325864d13510f562d2912507aa465247ec1b3036a0e4c8f291e306f123ee8cf892e91d70c341468d3091b7236c46148dd91ba06840ce88ec91bb23ec0cd898691b703a445d481d82a605740af8dc48e5f054c0ae81491b7d) (ReplayFast.packedGroup 6 0x1492004cee100f63b246f680331dae01d401d87a51d2201540a692570012177203dc075007648fc78a85d9190232143038ded0066015c08e81e110ea21cc43c90b70cf60c1c42e81bd03be01ec15382af075a08240a682e880eb112c6f6403b80763b5a01ed09d1d9100ee01d8e5100ea00f47798f050282096408a41418fa23c1201ecded007a39bc0188075170e3c1201ec0751e0a00f476186871e2217ec2ec85d71e2a032431e86550e6e3c6208ac44d229900f601d8e5100ea178c0648ded1e0a00f477984370d22016477e9257017a392201ec0c11d923c140a0862704e645b201dcded0bc2109408a8ec301823b2403a8f051cde00f4029900724ae188c3c88e49019242dc2f98bb910ba00ec10f8f1504ae0502311c0750bc71a3478245e1822a3b0c03a8f051bda014c34680c9234a392492b85e10d0e10dc0098f1123623bca2f0c68d21ce0322244c68d0191096630f8140822b01d478290b9022a24747794115815e1a3424480c91e22351411f80be80eb39bc08a8e511dae01d47798ded006248a476480c11d86430c0378e9112da07ec77040759dae39bc12c8efd2432114c72490b91bda01d47614259822a18ca0dcc4891e210456737811500ce01ac0348e911bda3bcc6658ec8822b430c77981151d8637b40fb8ec91cde055c018805721420d6421a8e9109c601ec3c7867b062a436c8c041159cde3b5c08a8efd243248847248ef31bda01d6113803d02ae016456480751e2a1e4485b81b90e1a3b8208ace6f02ea3b242488ed70c3606c401e85ed04b210942278ded018e3bcc0ab805908fe00245648f1101923c5431e8bb9022a195212cced71bda124401e844702ae031c03e91a50f22032485b81ba82eb3b5c060c0c11bd905063438f1081830964775844102823c1412c8eeb0bce00cc02b81751de6178472892211dfa233431180c11e2211ac10f91a90191050612c8eeb02ea3bcc34681410d0e032412790b51e21096602b81751de6096478285e322d645547888e512396247622687d18d223bf22f1c0330fa219ec85b891d24ca06ec21285dd9c92469406442598066015c0ba8ef3089e17742f18e5104b2401c3c8878f216e19ec0dd81df0192169c8d291f91c91178e0ba8ef32396233478845dd888e177477e45e184b217840dd80870192087c0a085e31e09050602b8443028219ec48e45e3a3523c4422088cc8bc31f2c1838441200d17760ba8ef32442486405f417582ea10d46f641759bda177430980650066248c77e81751c9200e42f185e1119a093c06488231e21248e01985dd0c26019423f8f11078218543c8878f216e19ec0dd81df0192093c8b64175806605d43c79007124505d6309867b02ea248a2eec0651e0a17744958ded0d2200e44938efc925710cc78249279c9201946f6891d0cf635e4491c0bd1ca12476019931c919b0f0488688cc9223055c0a68e6f0b863a42486c71300061c62484c3a323f504e600b801302711b7e0bc818d199909ae1dc821104ea07bc39183a10dbe06340bc826a8dbf0e8439183b90422333486786de92071624374875f077a1d62470c58911c11cfe39f92a488c30c8423048fd92e6006a47dc2dd178508e600582388ac70ed437e41858ac606121f6c43507d910ee21d8bba91cf015c92948e1825a37da184c283061106062a0818091bb1bac49348cd80ae45aa30bc1b50c2d22ee1968b1e8ec315c458747498336322218bc367062d1bce0358da289bf1d9426f454d86c63172116c3851e49088e116822283af06ac0eb42df8e3a0b7a230c3b908c10c261c68c0a834b0c841844039807206920c0c54d03011b4e2f48c5a8c230ce482b4375865a358a18bc375062d17e62c486f30eb117463af8d5a8a9f0edc3b3827c83671d842fc4021804206cc45d42dd8742153c16e41b3859e06cc0d788c311f617148f288bd0c8e006c16e45c587321b4a16ec1b3036a103446c42cf87261cc445e4021917606cc0da802107264794323801b11aa184446c40218b8a22ec0d981af0ba24794123901f07420e7c16e890d012623840ec82cf07521d2401042cf83b223840d782ce8ba3171445d85d111ba184446648dd8c8e006c0d981b5119a23663918eb2919b22f41cc890d050a22f41cc81af0366230c0ec88e1059f258c4b088cb059e25522e8c8bb0b9a16fc2e886550482191c00d81b3036a23322e8c647117606cc0d7824307420e7c1cc898911da25a42b4914111521e2c43d8ba3118d171645d85c50ba20b742e685bf036606bc46c82430742195246cc1af0366230c47682dd0c8e006c0da8093048220044c488cd8e46233216ec1af0366230c47691e5048e407c1d0809313120b743de88ab12f917462e888ba91ab0e4c45e45d18362342c2e887251b3d17162e288ba919f300440b45c5836606bc46185c511c1233630883788b8b1d240d981b5035e171439183a123ca090c49186470126159c00d9241031117160d781b31186076449a892f180a15a497b4027877a0de2010c019004200a401381890b8a15744d248cb87022e52461c39f19f922ee12d88ba918315f40d648bd8b9a16fc5df48bb84522512206c7310c22103443ec30511f51036206835b0b9a16fc2ba92670cb207fc3a0461190fa1d24491861111c2499c1144611874a0d6c0d981af0b8a184404982431205)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf060cd88da872f0e0c2b2864925090dc624b8c8e86b30e5c48c431b89464122182c64712110bfe67482f98cc64002175c8c9130640fc47742e98ade1672171c3e307d20f9c2b2880d106649ea16ec0db02dd0b5e2b4856511e90b563249140859f19244d042cb90162c6215ec39d0d8a3092157c29105950aae1f383e90f4d0a9e1dc92e485370e3c629427187062e4c61e426b81da06e2130c6310382407c36982eb042a1aec014425f86fe49f212dc57d157509661bf91fc84af008408581110146441a115c3bd20d908a693387c5254508964ca88a6841f1d94695420390fe220481390290efd039631580e3892e33a433188ac81c3038c07089c101d227c2070c0e101ca28c2071ca1f13ca038c5944075889201f200cc01900e907fe00c826a83cf006436f41e1803217e20efc0190b85076e00c86f883b300642ea41cb803217f20dfc0190d7906ce00c81b2837b006417c41bb803230820dcc0191ab106d600c83c481ef006407b41b1803215120d7c01909d903ce00c80f28357006423041a580320f820c6c01906e105d600c81a48297006413041158032097a04ac0190405021e00c818c80a300640a5402b80320252014c01900a100860158019803223ec0108229122d008647d825a80330064167825a8033021c00c82dd0451006604381ab003205d40da81ff192e08a200cc08703562e8c08a8019005206bc085817503fe1dcc11488dd043e1d4c01086730e0a228a0bac1751db1021e0d58ba3010e06bc16e894511fa1c8c46388ed003200a4206905b073a1d54085896905c603845f5408791da06ac5d185cd0b7e06bc4c481b1131223b410f8021010e1d5208ac115060a06e42e288bc8373262447685cd0b7e06bc0d8c9450cae192c1158800835706ac16e825b10f906ae5e988d504b505d61438020828f192c08e41418746174208ec49b0ab640b208ac30503b103361b485470eb503061c6885b0c9e473a043c33705fd02062ad86ee80eb11c403a407b8092137203ac57303ce40ba01dc1cb0a4500de2f8811320ea4462004c0371e0a0024775843f1dae00dc78286871e22122401b80090076116403a8ec90c4201c48468eeb1bda00d431e90b500c609cc13885891ca21d64803879120fe1f1c4f98f1480eb002477580371e0a176c08e8ded00123bac01b8f0501823b0c0d7805710e621e433d830722aa2f244738e511222392201dc03b1dae21e418388730cf601d477980091dd637b401a80371e0a401c72891cb229a3c4431385ef1d9101d60048eeb1bda00d401b91771e0900ee0048eeb006e3c142ed913d0c5a00ec779403da13a081201dc0371e0a181c01e40398b92196201bcded00ea00e476480091dd600d401d897b00723b240048eeb006a00dc0408828806f01ec76180391d92015c0048eeb006a00dc77980871d2201bc85987c71dfa3c5408a85a70bbe077c06680c8822b002477583fb041e11ac2368e6f0192051c7244087806e3bcc01c8ec900ae0024775803505ae1d442d681db0c1a0fec1278f11104603242358efd24423b5c4b68e50806f00e476480091dd600d401b883101031e644ad403780723b248c082d5062a093c432807b1d861ad401b8087019100de02b80091dd600d40d585df006e0fec040879112b50336127808780723b244118c6b1dad02062bf8e91035e002477583e3190232141fb820f1cde021c0248779010202c41e28e50810f12ac06683f880f700e403d403b80121104775403980123bac6f6844102ea39bc0048eeb03ee3b0c2f38ded006a07e47708ed7036200ec7798059007239240a08791216e06ec04381150192087c77e91a907e105060048eeb006a401c3d48140822b002477581f71d86179c76b8ded00763bcc02c80391c9200d40dd80870192087c8d480bd022900ee0048eeb1bda00d40fc8ee103ee3b0c0dc8791216e487c01d41b982ea39bc0048eeb1bda00d40fc8ee11dae07dc76181b1200e1ea47288e912442170c77e86a51c9105d60048eeb1bda00d40fc8ee103ee3b0c0aa889d0f960c1c14d8e5102ea3bcc9108efd087a08920bac42d063501d603a8ee0822b06e472840758e1e3c6201dcf150e123c62004cded00123c1408a8e9100763bcc03790c2807700ec0048f0500ea3b0c0fd8ee1022a3a440fb8ec9019e05840d7843502ea394403385c31c9200bc03e83590f1e138c33d920882eb01d476180091e0a07dc764843503f63b840b08ed70f9e35e208ac0091e0a01d476181fb1dc2045477987af03ee3b2208ac03b00121eb4782407580ea01ee0ba8ec880eb00ec0048f05009648cc77980dd1e2a01d40fc8ee080eb1794019895905561f32004c03b0012109403d8ec900ea3bcc30280dd1e2a045476181bf112205840a688731dc23a4487d806d05ee23cc884411580f60454764407b80f6002421281bd07823b0a0dec009084a239c724803b037a0af412e80c90d1a3b5a0dec0091dc201ec212923680f7181c004842500f600ea0a0ce910b86394208ac07503ea3b8477986050012109401d816100fa01ee18380dd10f246ec78a40758012113477e86911dad0026004830b0c5600ec91f8714801300ec91f8f150bb23b840048ec3035e475425c81f51dae37b4764844b023a1a1c439887710f23c4433d90a9060e45544738e511c92472c2e189110cfa) (ReplayFast.packedGroup 6 0x19e41608f128b9b15ec1f14147871a051a2e2c389035916d61d38a888b630edc3b38a348533416412185f5053208e22d6c8572082097a2d5cfb110ad169e04c92ec85d70eac1754545876e31b215dc6b1057514963ba86ce89db19b424a8ff487670ecc1918c4a83670e840d944aba276193404c8867069e2fe411a446d8672301a163c39903820a4416343e987560a1480d893287cf205c56943e58422369c20f8661015e253217dc37f22bd080e10182fb0d290f8e14283a921b90d4e33691f6859f126c33191f68597192c1c6849b18a50aae45882530f39065e60c871e81d70e0c1428898801f06e487840058b5a065c165855d02e60fa41f3893b055624b42bc8005102a203438d85b1126d001616582ab125a145448f84ab0a4a065c0028919070216b449d85a7001e244c67f830d121e30bc36581c123c224143af8925173624da007c2cb055624b428a891f0b5a24ec37580eb001d0aae2d6893b0b121ba42d6893b0b4e065c165855d059e198433390d9121503ae0cb800512320e042d6893b0b4e0f8c1f2871b06a624dc1e6875f061635946a3844f0e2d001600289370b8a0b2c2a79043095500162e2854f0009003e2d38197059615740b9857b0555001649681970e3617142a2813f0b4e0b2c2ae81730b6a003c00283e90b560f9c2bc850f08da202c454903b0d560cfc3b387190e26016c15684ed01d517162d6893a8b8715ec0d645458a8a24dc0cb82cb0aba05cc38d857b0b4e0aaa2a2d0430b5a151416545bf874210148c185f70e7516c62d3875f191516b616581970aba169c1f483e726164bda2d3c5a7032e0b2c0ce819f0aba05cc1f483e7123224ec45f833f0e3a15f4985880b116222a4499890b076a4184472890510ae24da2d3c197059606740cf8919117e154e3b388068a470a6456544898dda1c4a236c19702e60fa41f3846c86b31f8c95441dd8ca61d020cbc19703ba24c20ccc39f0152066217fc8cf1a6d0bae7d1825e85c7414435c41dd83ba238a167c49b05c507760ee893706b20bac17f8731059e260c28e88c885ff0bac29192cb20ea151c244826b0eda0cfc94e82fe8a8f41d4965826b02564332155c2ab0936489a291c2cf06b324ec0ee82eb126e0d64255875f001a4a8c30f875f001a18f40df43598ebe0bfe95183e307ca41d45dc8fc085d7077417589370746174482190e1131e191c81f88df034226b42bd835885d712e40ee893720860bfc16782ea86b30f8c1f38559093e1b3217fd04306b2410c167897f092a198c2ac82e283bb077417f85228a8b151428e8517136e153c4d7454591be23442a7850f11ad148e29188bf0a3a24a2291c523117e145c496854f1275148e2918359117d148e49d85250a46148445f4525917e145c49645238f4612e42ad871b0b6a16c427186e900121b6444a884f0a4a15ec4878919202e0fa41f3885f10d220343c683511a6d0b8e171901689db1e0444686b285ff077417f893b1886246217fc2ff12490776492855b0afa12540ee44c9871223020eec64907c60fa41f384731072229c0ee8732895724b4287892889132614287898284e30c34138446b81f6451a1fcc0fb23864af40dc812b02cd0e5e06d8baa86b3068448c42ff893e0e5a171c85f107e0f941f3857b09150b5e42d8281211104a6092812903710b3e24d82fe855f0c8415742cb9262065e235819706b2144448f41978596065c167898f172e260a165c2cf059624ec2c38d9885970b3c4db8769136a1c6c16b88f902e60b2c4d7912d0922268c2bf82e285af0b3c3b886a712750b3e167846b07f20d6448f892911c6065416b446b859624b21fcc2cb059e0fe42bb85811b3226ba1fcc3f9059e0cfc49487710e3a0d64821817307d20f9c48f8937121a15a4355846a87f30b2c1ac892d123e0b5e28c88be85970b2c167c19712310b2e2c282cb0ee21f22165c3e306b20b2c16787711dda11ec86b8f07089637ba167c58505ae12241fc835911e20b3c4cd4489892e0fe2238c83d0f7a219a1fcc77107f111b637185690f650fe6165835907c63bb423d84050ef6268c2fb8e71098a3c5a165c585059615bc2cf87710b0a0b2c2b7859d0922167c0cb897f24e6251c32683f90ed6262a1fcc3e307ce1594941885a8597065c48c85850596153c4d6890107f20b5c4de43f986b20fe44cf42cb8b0a0b2a16bc56d0ede167a165c2d705960d6423642d78aaa0b5c2cf42cb82e60d4416588f488db198c2c1871d07ca0f9c15588410916126423442d7832e0b5c3b788ef0ace25fa16bc2d711fe159c4d5446b901a33420cbc19712491126000855285ff160c1f283e705fd0fde8a8841d0b72004c204439787c60f9c1cb42f985be1f6a165c3e507ce125c2c182f9108d065e1ac83e307ce247c24e8197072e24da0cbc2cb11c6065c9808928832f0b2c47183a30ade0f4c06d819701260d6448f849d07c60fa41f3855f08ea20cc41b9027109233a4264893b0d562312165c35902fa159c1fb8173089224ec1d5871d07d20f9c1654461850a4072165c58305950b3e1f183e7059d0fe632483f888931ddc49b440d87020c4c73a887a87f70ef40d943f987c60f9c24e89a087ef0f8c1f3891f124a238c24e82ce86b30d64251831b1276168c3b58937070624941f8cb8907c33d6444f43c5850a0e0c24b86671131)) (q (ReplayFast.packedGroup 6 0xdfc5f041bb873206ea177c5db05dd0d4e1d483ab14d90c06188890c830b126c0c2427d8aba156450d4185860209f40c286b514c61a9c536430194be09f60c2827d060245fc1a985590aba14ac3aa8a090d86439448443538ab22aca180c27d0d6a0d4c180430587321ed4469874920260c2c18880db0b9e2a3494b86cb15710c06180827d030a1ad41d48ac711da2aca180c27d030a1ad41a98ab3050a15ec370866707c6218c1be8381110629fc50986970d8a0c1213ec27d0ab22a4a13ec6b5030a4c142ca885f204e306c54e41eb8ab20c020c2c1850d6a07ac531827d22fe245c558427d93a21d7c13e835b0ba20f4628e8aaa83d7061435a81eb07a2177453543d1938e1d7c13e835b0ba223220f5c1850d6a12fc0f543cf8752244a0f5c8fb03d60ea42ac82850102405c52b88690f1a243a0f5c285075215642c48081202e21a43c68d3720220f441e78a7d151a0c2c1bd829111160704438875d03d6239c36448fb87522764476c2850103192404044bf830a1ad4476884f0ab212fc2bd86e110d21e3448788fb149112fe2bd84be91db061435a884f0af615642ca84bf0ebe12d413e8661075221a43c68d3710c6220c14290110d2e29bc32381c1090512fe2ca88690f1a218c44189cb054a0a1433383e313921a5c1c08647137e15d49054185830a1ad48bc857b15262a6c1a4c71b08be16544309029106a19245c482d50b8a1b3c94090fd0692281453880930f4e2eb425f8a94830b061452f44b58ebe00320c2c6b5030a2a4c2bd85590b2a218c44188f914950616427818485b7281443d8a70830b2a4c2bd86b50ab2165442f883f0cce23b405786b50af615642ca885f107e117c333848b081e0e842c481850aea02a43748c83096906162bd85590b2a273443087b5140a21ec53885590b2a21843da8835140a02fc04986cf030a191c66d8a9480f742e403d425384a60b6a48bc57b07060f8a489c2810c9e0202488c3990b9d243e1d48281134d24361c08cfe91f70a1480848f98cce223632688f88d6b23ec0d0899d13a2271c35a888d13b11ad60d089d10d6a41d493389db01262714485cc1b04120a04458907d0c9a08d2407c37f101d0b5e1c182d6920b0e3414188989203021c82a48ff949614748ad8a9491f723ec4ce89cd1536297c333851d152a456c52581478506051a47ecc1b071e419247dc6b5133a4c149338a5f15262a7465c8a4a8d6b1c8c3af8589001a26742ba907525964c3493087cd0d6923e614186968d9312cc36480288437119410d48f58e421162479c66318f5173e814926d0b9d228e2ac88a291e3126c09048ef89420482476c57b248519d608d82428c2b18f430a867491cf08545f844b58a12140c8ac84ad0969239619d82048a0b45b428247cb8d0e3bea33bc213012114163e5867683e707cc28248e384923afc32a48df82de037422c413b827637040ac8dde843b16e410e48dd829e373246dcf7911ae3fb43438ff291af1a0c3468fee91ab05e485648d18382233e5ef9054919b156c2ac89f49193147453244e18e0611620f7c5390f064814281413183de04c42704343918e45fc1a148c795662b1c53f88c58af617121a1c57d142a31ec1a18a85035a2a32264ca6d14d6296c2648a62917f4214381861b21ee142245ec44b087e385a456c6ab1f9d01761c7805c9147127c090405d80ba22c2447c571111d22761c785c2912b470c19c86ee91270e0c0d6488d8cce03aa43fc6a506dd21f6256850300de459a439c3ab074e2a3a432c57b08be1254246485d859e284a427c5890ebe1682424c2cf14fd20ee54a8a711a1a2812418c4ad0ae20e843618761099f133c870481b8aba155c51548018a0e140c09591b08fc715f48b147d19fe219fc7fb47cf979a2e9c2158be48f9b05e465d41dd87421b040ee47cb842a0922013c7250422009a3d9c6491e9d1ebe2bd894c8f5b0924123804902351ea604784668f4b206c41d871e8f2302bc331894c8f0b468c84e88ba8f0714e48f94781875634da15cc00b057110ee981843b188e3ed23bfc3ab07622c0a25ac539096a31f2350c025096a1a82051c0a30df11de619a81c125e50a961be82a48df304ac37c40ab814602aa3bac29711b11da65a98b4f0fde2c923aac5570ab22aaa3a9c7010e8d1d463588aaa8e8b04ac9374473913e229c41c845f25c611ca39dc51b08d11cde01084190e0a1bba37cc127004105a609380ed02d11bbe96f80208b17090c12385e90b151bb68328d1c89db0ec427646e78d62036c146830d1f19131e18784c68b6f1e142db417183824154123873717bd00e60b8820b121216f401c46e3803e004c088425da5ea097448446df8cc627ea36cc1e3065236aa369c3a11ab51b36875814a8d7b052c93540ab8156008235dc75f21d6072c57e81a50dce49aa35ac3a3197e174408846b3864247d2353c559059d1a963298651005111861be84608d2b15f41f4467386561b145c0466b8cce253215fc86906fa0afa319c3b9257118b62de91b88c47199410482df113d18861cf90f28c1b29e43588ab48bfb44fc44945f98ab6165483d885a8b9f1ed42e745f78c92192c57545f5a04e179a2f7c727219d179e6748ac0800b00143c141d7800a075a2dbc0050b6d178e1d48a668bc3366c3bd81928bbb0e0c2e145d58cd61d14307848a8583) (q (ReplayFast.packedGroup 6 0xe0c2be85590f6606b444f899d204e02a41cf85910fda064429b86d5001607ba1dac16b076a337c0ac816b076a1a844e285250dfa26fa292c52513b11a866c8816a8a43209424542578cc60b62113c3b92229061640987f682b30614290818504ae05640b588690f1a1a845ea8903092a19bc305857b044d182e1cf80a920b2182c32a46a190d21e3442f90270342156432e831119fe1a841bf8ce914b11a860d088731a6e1a840e0829a8d4333a453f465d859e2a3a305c39f042202a475f429b8422230a113c1a1044e0c445d289ed19fd089e52485f91519061612b815902ee06140b58a810536207c11387250b122f54374866f0a3a2a542edc57315ae21f43508132844f2a7428e815f02a62a54084915b14e2292c3268385051a0ebc24f855908be4abc30588b10fe620d4159822708f10a6e12b8185150205640b5885f10c2409c814829b12062a6c3cb88fe85374abc54e42578536095c290c1a1103d095e0c2816b0a420f44548400b877205dc1cf8211015205d446182990322002c02480b911aa095a14dc16b10be20fc378832b10560a9c057829a81eb041c07a83dd816e02e40104299877205dc1cf821101520a6484b43d18656078c69c437b873e084405490591d7e195431e8da6860b0fd494042db815e07fa0acc185133a056416d881f0ab2218443487b520521e3424f87b3060a27f4508837f050e40448fe8a03109e284a182c7492026219c06d8a510ec2295a16dc5c723a505660c28159133a207a0acc16b030a26742ac885f10c220fc3da883502b24bc45ea875f0cc20dec3d780af017e024c8f486cf0c9228420acc8690f1a217c41f902702d606144ce82db02b221cc69b830507a2284c500857d0e961e4436286611936425a1e8c8690f1a21843da83810e92404c1e680db06221d84543430590d21e344398d3710c240a4486830514062e94508430590d21e34430830511a60c44537415985b605ac1088185133a0ee40ac83a103fe02bc05c891903ce198446c85ef20da0a5c0f881ce82b321a43c68861205216343b9890d02b232342ed81bb14010b6e43087b510be409c0b58185133a156454e837b05b61c8c0dd92af150106ee19081ba877715f438f41598f6a156443d91e92026024c666817514fe0564469437b8f6a2a6c5028c1305b506160b585630a9e06140b5837b158e410c445437b876a0dec66f8a1086f715f41da819d06f61db46af83dd0e3e06742ac885f10c2409c3da887b255e29ba1bdc19d0e3e47ac43087bb14f90b6605787ae853719843d741858a9e1cac0b5858d030a067450986491b22196c02f885b113e05740af902705364abc501429b864e38420c2c54f030a284c2be81ad23d623ea0c2c54f0e562e6c0c28a590afa127c46b829a830b153c39591eb030a15f448982d914fd06161c988a1077505ae0c2854f02d5051e3338146868727440ce8a0884d3127c2bd845f04d105ae0b5837b0686298a1bdc16b15650d0e1a1816b13a10d0e0c2816b068606745048d1d116240a41bd849b0cca499c52783b1050615d42be865c86f72ac43cb8a4f22b60f420b5c16b14da05ac4e38185068605ac0ce89ff06f641d49338093148a19343678833204e4abc6af8a5c86f706140b58343033a27fc535864906f629143cb88a70a3a20e45328c1d25850dee1a1816b033a27fc8ad88c8868b20743a5416b82d6276c0b5849f1a3a199445a8883111a27141bd80a9214613b20b5c16b06f60614398849f158e0d1452c866712090d161ca80a922b6480c3ae833318960d9c82a416b82d60dec0c29267093e347433288b51106223428e904314a105ae2be834306f6061424f8d1d0cca22cc45a87fd1106223428e814902be05ac52b8a51223a04241c48a4682d70ec41ca85910152456c901853702d62ae454381ef223a1b541a2437b86860614398837b13b626fc2be89d9071e44721bdc19d06f614748218a0a86f706742c68a131422127c324857d1a3a199488e890511620dec47d805f2052408c0e0832f21fa0d94354452590b6193c04c85248f0320e4367475d958e2aec53f84c7151d19b64338099194d132626491be868719b41a181850a9e2aca336c34314c606144788755208645fa264d04323b50d0e24a866d06861d740c2854f138e132408488c88cdb0d0c3ae866c8b8f15ec2e3466d94d622744ff4343830a24741ca92030a9e1d742ac878106860424090888a86870d0c33688c6923b06142a7875d0ab240542ac886120520484486491990be20fc3d749178666173a489cac71b0229fa47dc38f11f5243650982d5158d2426036813291f70e2450048f988ae02fa473c6490c9a278246bc6490c9a295a0e7c0870d4a092412382150236073c01441f383e6140a3aec4950eba06143c0904311ae156409088c891af410c3c0888b8a3a2aea431c6630cce278a3c0c78110be207e2bd871e903b198c5364781a04e271c60d89da8ebb153c0c246e586fe0e0c57746e189422a7a36cc49711f1003e00b800e881b066c2064261866e0982161c313103d0ae634788d68277207409d425d85860ae2022c04504b91b363af86cc8d6b0ee436c462987324a82165c57b0595176e0d087808b630ce469f45238dca148a2a5c3910b61107e108841e837b0ee40de41818a960602295c75f0c51088e38d8222897f) (ReplayFast.packedGroup 6 0x1fac4eb40e193ae03841fa84ee869302bc1a4437188be198c1b8452b8afe4ba21fac9cd0a5627441c18b89113e409c1fa8ce913b50fd61c18b89114e20e432485650b0e1d9442289d3092e4a041fa831b08d114ae4e689d913a21ddc2b692730ed61e6c36989bf02e6159c4ed89d513a6117c67485830e3a431a28ec583223911de326847689df27444e684ef01c2275c39588e70cb627142b287b3114e220c41c828709e61244251869b08d210fc94044f3892e3dea277c9d113ae273427789c5050e13ca116c22d102d13ce4e692d7138913be4ed877713b10cbe0e0832f2046120c39691fe892715fc22f84931845132609b8ea289572fb441c88a72281022e3b1808a87f7220c36c43c98ad6136a1bdc1c120aa234444b8d8e86d70dec8a84343895221bc68641a187520c34146836b03410bce2b3864d068503864eb82f301c21dbc2d240e185e603843b583fb0eee0f221fdc9cd13a20fec14389c487f70fec25589c487f726fc3b592b125461b043e286590c7a4ac436086b7062e0e8c1fd93010ed601842b6872325964c343cd8f33226e1b8c46a908d07721bec0048f131d26132477a40e193a20bcc3b580e0899313cc36f43f18d123c0a125d26304950f967e184411c610f6e8a680c486f717ac1bd40e1a4e603821a8c21107721dd2070c35107920bcc108856d0742356c03090810e7a17c42e5869f021e39c477680e107ea274a1e4c67910c63c4a1dac3ef10d90dee30f909d04f10d463bb82f393ae1fac179434988be0dc21a1c86701321ee441c8bec85e70bcc4ec427f84fe07548ae42f393ae274417984df139a15941c18b89115222ac3c5878d15a6271c4e583a719fe4a9489c89c50732070493990bf183e26fa013c177073e009a17fc76525e1083e374820e85e7276c4ec89cd13a20bc61c183f085834acc16a42bd947a192c50b42498a2e04c40828aac83430dfc1d483c881170edc1ed808a82d70e5472741318492068415e8105026209240b582c10a2e06842ac881f10c240a43d98abf05e21d7c3a386b70d8206943d585b5254a294a178c5e31a6e0bc465f8ad5121e2bfa178caf5121e2c5a160c16b0492041417880a920ea0b02178c1a105790b0628b80a9073e06842ac857b0e3e218481482c105e241643238f4f157d0bc63d98b1685830a148658abe855f0a1c522416b82d6092408282ae857b15ec3d242af8342145c1574217893e085c0cb42af8b8e0aba0b5c10502620924160851705e212540d085590af61c7c14283e310d205ac1c0878d057a404451342f1834215ec533871f10be21a441f878d141a06842bd8381189a0f9454442c18492041428b82c085b71b2c49042cd875223b2160c1a10af6224c55f42af941a219c52942498a2e09240828a96849304c4113c7670b49022e1ca83b702ee1c943b192a3259641d481087d7045245b40458ccf06f20bcc83741c98392069210bc64d1e1907a64fe885b1421076e1cc87250ebe1b141b790eb0ca214aa0b5c8610f6a05aa0bac3930ece440a0acc217044d03ce054831f038241546c7821301e607a494c4131820a05d40ac8130837b235408841bb8d8a0aba0cec559033904c6098810502e904c609881050a2e2a5a098c1310a2e04140dd856314cd06ee24f8d1d0cca22d4441888d14a614748ad8ab48357070446887d30599067638e845f0cc6418c423848b09de0d443d34131820a04c40bac517158104c608292310ab204c44ce8a050936165442f8861204e20fc3da8867152e13c45258a811a3a0d243318a5f15360b6c4a641318a2e04140ba813125561db41604131820a05d491885590e3e04c45064175833a28320b5ca0d10f629e2098c8610f6a21ec4338a5307262afc48b8a78820b002c08289d0820f05d41bb81ba820b13240d08343001605ac124813112062f54372866f020a17740838b6b0769041e37485890e4a05dc2ed410592060684082810715622aac1618a74820f1ba45ea8589095a15cc56b818d09b6140c43e84d7020e46c491983ff0e2a0bc40ed413180162acc00584c90492068417d8a4e825f0eac55941058de20ee40bb839b064206f414884b30d6604c44108029025e06ac65b810500420b2410b825c849305ac1a184c90016499c10880a9073e0924323837b0bba2ac40d0855b12be0bfc1889055164117761d38a84876b15ec24d901721ba21a4143878d15de2e9456d4343899205ac00583430bba28242c68d4d0aba2acc4818ab1076a2a144838ba4876b16346a68ab312062ac41da82cb149d0ed62ae858d1a9a2acc39281bb25fa0ed22eec00b141213242c6800b068635342ae82ce89930d0c0058a9286870d0c2b1816a8687132400583428993002c26489d08a4b1db464f44c98016153c559816b0ac61324005849b202e198c4308c7b0f6a2a1423183b5941221ec53a42bf8c9a0a1c15f434f850e44ea0acc55903420b3a005c159076a27340b5800b09360d3c4ce8bd51206198433789d90c160e0c4e2828711310d3e0ac800b076a27340b589030bba276215fc37f22760d3c33641ef8af60afc38f400b82b20ed44e6816b13b6002c24f81ef133a499c96d89c483df05641da89cd0d4e276a005c9cd13b60eac2c689d900162714327885b113e229c455902711061e343f686d50ee6127c12f8287061641e434d400b939a)))) (q (q (ReplayFast.packedGroup 6 0x3862149ce5b029a37020f6ce31086638920f0c15b1d19075e00a919a82e31d6c3ab85410a6e1c0426d402786ce08540f0400d83ae009c09f800d0d8a0cdc490887111a20a4c05480a7021a14b466d86d102e221c404382950d4a07b494c435187020fa20ebc1d7255600340eb9267004e04fc821810f14f6357c54590431022151433c8ac514d20c3c332833d1cf50c06009810a83af2a640eb8027001a107c15683511692103418883f516662cf4510819b0ace0c041e086dd102a2cdc06d90270ec22cea1fac027083e00340eb82ad06a22d241fa440d969210321a8c00d04220e840ff80b70172079c1a880870042070c121440d964628a42898b4487eb2abc2898a0e83af2a640eb8027083e0eac206828508c2066c1fa8a2106fa313a230c28508c23124510440d8a462c4a0ebca99004e00341d081d70ba22adc5578a7b14d2157c14283a9081a499c50741d7804e00345ba8b3d163a0ea4142926703ae290a291ca1d1602144e2b38ae8804f038468f802689df01b40b6441fa4ce003214bc0b7260d036614b80f101b10fd6189819b14410db6196919086930e2c96042f98506403a006c00d0e622a62176c4230e2901de212807685cf170433886bc801b003455742df8412243c5c58ce4801b003452a41d78ace1032006c00d050e193416f400d877e009c00682e705da075a006c3bf004e1d7c1d191271ab6003455e8513156d0bb63af87ab224e283a173c19b057d0b7e96a8ac483af0efc4018bc103ad0ace3a68843092501161b2836d052a2222013caaf1532009c02282f1158503be19a80ee841b0e7c31080a9032202fc07683dc81df0834077862884cf0284132c6f902d901160228a9884c30eac85741c5825241d2022c02701c201141328261037e0e8493383ab06820bb40e28a8b141e29ec55e8381051a0c3436b84f11a6222c445981170fe61ff40b282e701b6075415981b703f907161a0816d02de04ac0938087217e07140e1811284cb009c96c8a5484c3099453482df0cca0d041d58a8b04c205b40b780cf0256021c1a480be84c31994142834103621d0c1338abd0d8a098458286d710e2194430a86171f250b7e1a086732322099e53d8abd24ce283c3328285074230d445a87e911060b7c057826703aa34e410284690c56127434c42df986a22c43da8581018a02fc248809308aa213432390e1156d099616f8265143229a452a8a0f15160a1433282f884cb28641d58a6914aa283c14286650c9a082404c83f50fba1f6c2c087e7157a09940ea88ba85f3082417c83f58c9a169a16fd075025241d404992cf07ea0eac5348a5514f60a14332837f04120c3416f881509dd0fd656e890b1611011601380e107ea01149338a0f0ace06fc5459267141e0bb453d830d072e1b72022c3ab008a075a1fac02714d21d0c1428c38869f19e463f4129868204a40b642ed8d8a1de410682ed12410ca68e1820c85db009407f41d794aa0d3c50741cd8cca0a147ca41c5817e02dc0d741b18c6e07141034027804e2a62041c3a10422091482c83bd0e4a2ffc0e682ed0ce219bc041853f036106163af81d6804f03840c285230652009a130c33904c10ca63248ac2804f009c56241bf83c614d420f832907e9009e0df821103920d040138ac31516283c1c185651712229c41c8bed012602fc82a80b9016e29ec0d7830d051a342455b4027873e121c305802701521724105819084c309845824523958a03840c2852316e6196c56185651e9e229c41c8a55050e0d040e48f5d15160c3453d8bed0126026495e8a0e83930cb437591171e86078c29a81fd0d6a0a9c05b81c90041148e0c281be89df097c1e58285159906fe53483c5158506160c281bf15890fd605c80b7115e00821acc339207106fe0df82ad877a1d7c277420d84220ab20f8c3bd04220e840ff80b903ce0d442f781cf03e219c411541bfa4ce03840df8a69177a1d7c07082851516125c15a8a7b061a083455e86e906b10766284878303b242021acc3411eb61c5c1abc63909490ad60ed86c5067208d61b28870841b1d7c24b845f141e159c3698ab7050a4324074830d051a0fd41a08cdd196614ac25287f1115a2f420dfc75f07421bac3d591452102208c2e9418581c206140df817d046a352c10642358702159c0b9849708be193404c8479107a1ef40c580db158a0a1c326849708be11e441e87e5046a0d5c4198903157a15fc295923b156e129c2b888e8837f06140df8a43008b15d483a92cb207a09ac02292fa837f0ef43af81d7141e05dc2ba92cb207a0e8c1148747037e03b42c14185892e117c0c28b1d15f60dfc32682b51486159c04c835908f10ad63269075207e024c5bd92a90abe2c1a0c2c18514aa0e042b380990c9a2fb441e8a690fca4aa20c2ca5506fe19343af8185141e15d483a92cb207a148c3a3809301b629ec54586ab25da0c3414687de830b28742ba9075259640f481f85230e8e024c06d8b01162a2c247d686ab0abe0a3415a818517d9160e351882081ff03bc07f80208a4708a4951916d0f5513be35d853725a21d6433786cc855b1de4480420d857e29520ebc5a10dd61eac19685410a6e19c4337852300521b04388873881bf0e3c38d828d01be1ab415686af0f3a0b9410681d6891312cc3628339091221fa1fac381061a35c455b40e181c2) (ReplayFast.packedGroup 6 0x1cc42a583590407143c55d8ab906620a0c325866507620e3410143ed853a0564098810706b20dbe2878a5084f71b141f6875f0e3218e45a5882716bd08be4878b8b045d05660838359020e11ac0ac41bb8bee2bd20acc1bb02b2147452c41598376476c13d810702b22924527849f11e506ee8ed827b0a5a06ec502837f050e0dbc5098a09093e47f2296c27b06de14b415f82fb156514b613d836f03764c14290c197152506ee13d8cf3020d056619c839d0e4605640dd451d84f60dbe1de81070ebe0ce43628c8306de14dc615875a84f7290413d8a5114ae27f480b8861071e1ed48148c57030d09ee08382cb15724aec19c850f0a362a6c55f8aa704f60bec563427b89661ba413d8bd485834abc52c427b8c6a06920acc29110a603fc0bd815884b309ec13a866f03ee052c38a424ba4c61162083c259053a0b04083824b0a5a0924466849b0af61482125c259053a0b042968249055a14743d181f383e6092a28ec24b076e27444ed89cd0a3a272a296c29d23d60b02290c59510c240a44e6851793a21ecc4ec43ef87de276c63989ca8987275428a89ce87ab274c28789d484b309641258579049227444ec83d5138912264e889bf032e271212cc29d058233dc2448cbf049227444e689c513b6156424f828704b1122614e82c119ee09244e889cd137e0afc4e243ef93a2276442d89c484970414125407383ca01ca1f6c39d0ba10ede2ae855913850ed61da83ef07da2ea21b7c75f06dd0e4685291aa87170e2c2ae8186866708441cc931a847704c408482c1072209242a589db066630d44589029047626fc4e882d513b21db41ef4391849208ec4ce42c182120b041c8854b13b6228c4e843918a2e04c2198c79714a10cbe31c82068583042409882490476273420f89be84771e8c0f9c50f13a504c6005808102122ab4098823b03e6294c243905d141a0edc5608d1d116240a416a8d1f157d07ce198849f0c9a0b04506809903e6163c55f8ae30fae2b02160d2cf257a0b0455f423b955a228c2a58ac080170204084832f00160cc424483df072208ec94c88bf16091226398800b066212242a784bd0a42130c1d290228a43295c47e8a588987026423081f3158d12f64fe8a1307621182244c0fb257a027c05286f902c90cbe04081090a9e2acc68e88b120521cc48bf8ab10f2e0cbc527447d8f0e1e5a1bdcac711de2a9a131c26313f90d460a38a588593077c0b642c1812607ca131c147142107ce10482830bfa1e5a098c13113a9076e84281f28243067c50640818242042454b8aad07520a142ac824b03b62afc32480810f66067c4538a0d0fc2121c95e8bef14a5076e19c849f0ab20a141d492cf141a067c32f828114a6076c918424b84922752090c1090496041409083f904c6067c8c583c51421098e14283a906a1048624d81050672470c14283a90b1a1b1444782630eaa15ec1bd82c1050204845098a0908c24b541b88d4b0c8e02bc28d848917fa482c234873704ce14ec33b4121850a0ea40908281142509f64fe87971421092e084847d04962a6c38d855b020a2a4c1fc8649140a45040b9889f1152409c41f8d1d153a1ba42c4849f0af6199c22f85211015092e13e899d06720b2454083ad0b1a35343628263153a11845258bfd04ce347445888350e3a127c4478a95140a15740b9839d0af6199c22f86790f4e12f425d889525023f4c10986470495098e3af826288fb0dec502847d15360e3c0828a93093e19240d6852f13420fcc5c284c3152911f61bd8a050aba04145498339093e197c0908a4b03b62a721bdc3f902090d4620f8a09010228421a2c3810d290b6e5058abb04b60d42160c41f141509f69678104846b0a141418a4a8213296c081c53500ba042408182350a9629b46c68a5d090e27fc1608a62846b040c0848359148a29943cb889f204e0dec2a58a6d067246440d5d2af14b9042653587310207297c0cf89ff08fa0fe41bd8a6480bb14d402e810314da15f40d5810907220ce42438d8d13fe29742e783af11620d120d5cd1f14d504260848a4514da0e342be81ad14c504265358a4514da30542be89ff032e298a081c54b00bb09f429a81090356297c53681030672121c4ff805d0a1e146c3f68a6714c21b548e1823484fb14d408481ab04fa040e532810305b509f613e837b8a1e299a13ec33923860fe437489ff0a36298411ac419010e0dea0d5c52d021314d40848a6b090e06aa0edc6c503b506ae13e86c5067227fc53182b514da15f438f81ab10c1076e11a81da8213042429f42c98d8a0e7419c82910de222ec16481f70e2914fe52f89ff148a0afc5314295859e29b2084c535259e29aa04ec6cb06722fdc14a8bad021202741cd8b850ba2336c8d287c50c7248f229ac249138d14b61658a4483571ed40d540cb8942032a230c28308c1148e22f930b09ca122a28ec6d7093e1f8a134c20904d111862be86650c9a1e7a140c19f241d08be1bf8281045d107e1c0819f0aba0fa62bd831789360f8a17cc37f07d10a9e02180be8547078c19586eb0dea0a9c0d28637040900662c48bd50dd219c443e8018853f0cec47281fd0c6e43a213bc31704ed08c62b4928884470824325871b04620a7c11182f884631c6c81882a3199208c2206c3890a390fd600b801302790f961fa88bd07c90fd621c8445088e)) (q (ReplayFast.packedGroup 6 0xf1452e420984fa09a402e800303d205a4096812b024e06e41bf8a8d074e0c345d5834100a2036c32d823514d60864326825f0412346468a822c842f04b41178a8682d329f41a0816902da04ac0dc8051042d0be696580ed261a106439b875284fb09a4001805d03d209f4173c0fd110a4684023809f05c71be40b3427d956229d48bf8aab068246440b786e7150909a6001854703d10866171835083d3000c0f4818581fa2eaa01cc5750ebe0e8c39e86c10d6e1c940bb8185077a0b9c10c8039259507a63aa8269000601740f4827d05f229e41aa8abf0c1a0f3c1388a6703922a2217cc2f9092a15e42fc921284fb100455641e98b2601740f4800304d21d5453c8355157e09f4455878d114e220c41c91d1157e017453c8aad0e860dfc32d828708fa1a5c1a8860115121bac06486db10aa4a0443b90ec86ab2ab42ba83a325961d7c83a873d01b64a8c04986ab092a117c3238479106e20f43fa87e50d724bb4544818514cd07a613482f906fe01742878a7715720a1c13e88ab0f1a0d4454381c903d10d461d3927085f3000c965907501261d7c95186470aea0e8c39e86c10d56036c392817700ba449c32c87ab0c8200e41bc83bd046a143c53b8a87061a0d52165c64b16ed0b161d5873e84ff045c0b3427d90b623dc3a88a7484d3000c2c68269207e1dcc32d827d050e192c7c7427d858a2ac2134c49b04d22aac96d8aba84d3126c2878aad25b62b020a3c14714bd098e1ee80be842f051c08441e9828e2992092c667103902761a88a6c8007000c2bd809d024a1484525409d800602720acc16d025f033c0894125940a000e001819f00ba0fb40928217000601740cf83ed04c604960cf855d025d036609280d880070abc02e8a0104fa28244fe8287055e01745008003015e05640f489ff075209a20f4c64d050e02bc165827f03d10b2e24f8815102e206441f883511062194940869b081e0fcc214862b1a4109fe1d382ca83d3097c18682ca82b3127c4fe92db02b106862878a0a832f2e6c5534005800a20a2001c003140a292c2ae81a1152611c40cb41a180060276502855d14960174538918b0c9a02645f6918b01320e1c2ae883d0f7a0e5c0c54003800602740f481a1042e0684131c2bf083e298a0d0c05d07da0df415789fd141227fc24f84bd07c614c42998579034228344708a02842f107c52241e9800601741f682af03d204be0978a4f042e231452b4217a02e0b3c4348a590f1a0a940c28a48825f0afc1318217025d098e1438907134d07a6157805d04fa0fb207dca730a2a29e2001c09d0b1a352c0cf918b000627fc25e82f90b1a352c143837f033e01741ec90ff061a09ec37588e101f614542348b670d86098a001c58d1a9619341438593033e01741ec809d0776000c40a88171032409c814888303d21a6c13f835f0fda06140ac435f8c561b5419686c30e2909fe2c982870006206444186970cc220543fc902704f60a3418683fb077a1d7c2e8926b06be1b5413f43fb908e05621ddc3ab074e0564165c1c904f5000e12f830d04f60f4498b846900063d0a157c55d049715645044217859617740c28ab0832f292c5498099042d027604e819700ba206c97e883a832f065c125805d07b216346a5918b013219344ee87810f71065e502809da3b6027402e83ed07f60abc1dd825b14a2065c55543bb9a1a1ed440b886108d6293c1dd8a5888d70afc09792a487f701741f691db04f90fb65238a75057e2802157c3ed202d09f64fe901705f609f45094235846a0aba04ed1db0496462c287859301f6067c2c68d4b07f627fc0cf84bd00ba0f642c68d4b04c61b644278887013a09ea1fdc64d050e4b6c1fd815911022e345ea43fb906a19345f683ef812602fa1f6c86110d21ed43c68d0d054a2a1c528890f0392299213ec9fd10c221a4814878d04fa0a944878a03030a27fa1ecca71033e28021eac42309c10e762bc852285f30fec40c42ed833e0a9216fc33f17d20a7a16dc37d05b502763c6809c85b70c34130422f861a0e9c12f409d861a203a02ec22f020a092404e805d0b1a20143d183d4845f11ac11742c5953619341438f8e8517127c558427b9502067c501422f80ba02741ac822e82b3056454e422f849608bc39d424b9416067c54a422f867205b40b78639040e0b14176824a840715f49828159833e284a090c4a5018903ee0908a96818309241f7409d853a02748f5823a813b0d6414e92bb0262040c04e814706dd02762a592bb0e62040c52b8ac707621184558405d8182155402e8c8322fd017606085570aba155414e8159026215e402e810722fe1494101827b01f60f642d8809d012606dc1178a9484f7281417c8a12840727f404e8a5081830a740ac813100ba0fb428e82030a1e09ec14e81590262080c28e805d07da08242bc8107185e06dc11a80c107520dfc86e82df045e11bc9448ab081832a6c0608a9284f72ae454a83a92511080e101851d07da0a74083833902b204c402e839d0ba232fc287851504f6282a101c29d02b204c402e83ed0a3a0a2c28a81070672163411a877304061b2c38991e10daa2a44296837a85170a740ac81310a1e041c967851d07da0ce42bc805d046a0b6c6178cdb0aa206dc323828b05be2a746738a0485b70b6c54a452da0322aa228ec3ed053a0564098805d020e) (q (ReplayFast.packedGroup 6 0xa7404085530346284450988fb0dd9068e0b889fe8343000c0408393067e0f5c1b281711402002c30881a082e3000c6808080823b347c040c00301020474243926702e229c454d88c5152505c608e8081000602a41cf819101b616442aa909524ce0834243817106fa06ac24f85cd000642540f44171821229f41668a74823b28141258081023a05c41be83e913fd05c6157800306fa068c0b88a10834728241678a1303e207bc501411d8102280408e805d0af2068c5088383035a28220d1c11d0206000c50488a3056a284a08ec11d14220e0c0b8c5c3141104760018083055e2172040c0030102499c0548487041a42542c88555073e06440b88a7101b604fc54d8a9314be068c54a83890c92360424f87bf0d62143c45288a7216e2a5c3fa883906da2a0414682b70cce047436782e1250105c6040800324ce02a4243820d212a0e7c0c880db0b2214dc29c8171035607a4104821706da0f1455f42178b1e0a1424f845f078a199c90a8a8d02fe2054813883f19d2122c94f8ac68413138c1e2921483d3299453587ef0d62143c4528a670fea0db435c8a5c83572ac45318aab0a1e0a148458aad06da2a120b8ca7514fa0f140844081940a06ac0b88a0d0dd207a44ff828523160204001857b078a28441d084b50ebe213c8ba90eb04f607640bf812702562054043883f214619aa0f4d18b035605c450680030af6117c24f890317aa28443308b99113e20fc24780af03d10206506800314020ca4040420387064a3a0b8d18b0356138c001817113fe0f1450883a10ba206820b8c57909c6127c2ac8211077a0ab450886491732227c4538515034220fc41c8a070d9e4a0404983f3017e02bc05b80b9072225340d7809508b21984387817081071c941de814717fe020c1ee86470ca6011400d9044835706ac50241e9817e0d040dcc0a704cd06ae50983ab2316127c10185590b1a117c674866306e222c445a80af106a1e24245840f018a02fc252809308ea0fcc4b241698c5e05a20cbc72f0525061e2b0929082ff0df41a84073817201ca0a3c0a7066504c601c83b681970e5488d400b89c6002a04ec1091601025e14e823a80bb0a740984039827e0922001c00300ba032c01c80970cb6295c52786490ece3c3a02ec05d0196000c04e81950072025c52389fd14ae293c52c83871181025e01c8197084a032c001809d032a061c25c805d148e27f452b8a4f070e05cc38d82d511ae125422f857b113e229445389a1101a409c41f87f51072220c5f6817f012e06ac0a38a588357198c8318847255e175434984e7069a253c19282b6832f00e423480030196163424d84a5032e196c52788d70ece3fda0cbc0cb0af600e4001809d032a017452389fd14ae293c52c83871712235c22f8663113e268441f84290915061e2ae8559142d06168df8a1125fa061a065c0cb028f154c00140cb80060174065833b02da05bc403829f065e1c841ea81828197000c19d8147013a065402e858d20860a7c8668bab237e01b406d810101e2065c10386310356061484d879706da22a4918878b01960e2c50341ab87ba04820cbcbab219a0a7c19d872103ee060c40487cf153e065c503418586f629aa0a3c0030aa6000c01c805d028e0cec14f90cd17560b7c0368183065e081c234862b0c62128484d836d2462061428a8a6719a62afa0c2ca6d158e0a0c23e418383ee25720a3c14706b60274001805d0b1a0cec93b81af002a02dc98380c503060cbc2524183a0d2074a0a3c003013a017482f88070676480c14f90cd175601b408080f1027a426c45f85b918e1027604e8a51013a000c02e8a470e62295c3f7850f113e294c813836d0a9e0b04524412d859205ba04ec003025a310c04e825b067e00e41ca911b030502762878003025a310c1ca833f223600e40a38797113e409c04e8d1d14ce0db40d5418383060e1412d814715562aec88e8a64830701740c18b311672042424f8ae2825b06e40018039025a2ae4198889f204e153c1b68abb255e2a1a096c003037200e40c2851b025a0cfc0b7805d24de049c0898049065d06e60018553030a00e490a8797113e409c0dc8ab51576145461a84f1025a29941e88a86837348540d0850f0e6a2ab20d0c1a114190616001805d14ee143c53c854f06da29fc3988a6f130229f20a3cab1158e15f4563828b197229aa096ca07154e2a842348d7c80731cc4001c12d1496000c0c2812d007243345d5812b028e09ac0284039807204b454d4185800606140968a97025a48420b4c41708b100e60019075012605a42ac812d00ba29c41c28129150219345f68833107a409c3f292af25522a7401c8a5e82d32a4c096c003025a0174523837d149e05a40dc8a5303d2295c2e18a4e83d340fc965930d20ea294404f826b0a361be452682f902d906e602e8a4706fa15e40dc81ad14ad06e681f836e82d304b40b48a570006293c46b805d148e0df45c488a710720f143678a45012601420b4c003025a40fc965930d20ea2944076809f04d6146c234850f14a60be4377412da19a017400181e904fa09a40b48127025606e4977812d1572216c455878d042d04b60f4812b0006049c0dc812d00ba09f4134816906fe0824358822d05ae2eac02880db046a086452e422d80ba000c0f4827d04d205a4104812b024e06e4096830d00a2) (ReplayFast.packedGroup 6 0xe408289d50af2001408389c913a2002c4e38027114617144ed808b13b1009e0018039020a27542bc89d1000a041c4e4800b137e1c7c2e2886113b21ed4686904313a5002e0018005020e041401c802713a227544e689c90af2002c4e385c50e3e2764434878d054a272c93389c5058a0a8c4ed400b800600140838039139227341be810513aa15e44e885590015009e0018005020e041401c813113a227544e689c90af2009c4e384890b8a1c7c4ec88690f1a0a944e581f1059e276a013c003000a041c01c89c906fa04144ea857913a204c4005c49f07c50016001803903e60014013803f22b60e540b58767000600e4082800a807f000c01c8005004e27444df803f0a8a27641c786491712229c3b3883924d21b3c04c89c4807f000c0028027007226fc08289d513a2276c82189d9071e2e24261889f204e13c41e889ca804f000c08280390b1a27444ea8805139a15642bc915b0f4627144e4864d050e009c4ed814113b2145c32d88ab19e21e340bf89cb08be1bac92784e70191009e8ad92d9138900160018105007200144e889d5138e15e4013904313b2360445387e1007e0e2488e89bf21ea276a01fc387223a276c3b38d5306922712013c0030072271c4e880050b1a20144e6915b07520df411a89c50c9a11844ed81410cb62764678822305ad002e4ea904324060302002c0971391000e00285531a3e15ec040855d02e600fc24d8003158e2aec559871b05aa19242394003800a000c1c9833f07ae154c68f905f0102049401f8be301b615ec1d2855d0e96009c458829d00ba002c90a403f800a000c2a983931a3e417c04081250af60cfc1eb83a506ca4a4c2ae8173007e2f8c24d80db004e29b45638a8f14fe2acc38d838f00ba0a3416a88991082227c129866a804f001400185530726417c092857b067e0f5c1d280810aba1d2c458802700bb40a43da838f2282062c32380932399009e00180050726126c040855d0aa615ec19f83d7074a347c82f81250e9622d43c488b10f6a2ac40b88a7d073a02bc1c38abf004e02fa022ca6b1732298a01fc3990c210016002803f0af6126c040855d02e62a4c22f804515361c6c32482d5113e229c41f880d10721b3c04980bf015e253424686610cc6139454e8bd5152d011601f8003000a2a4c2bd849b010215741568a9d0cc601142ca8c7b10be2a0441f82d903fd011601f8003000a0ab454e871d1526117c2bd80810aba05cc0228a9500ba20d43d384a9152e0db454083af06e202bc05f80930976216202ec8b110824abc0d14045807e000c00282ad153a0e8454990e10c8e006c0588a81075e4abc1b888b1015e20d460e80be807f02040028045007e0e040cf855d0af6405c430891b035a2aaa01fc19f0aba00fc97b872b033e000c108858d0f6a40a44508c05202640ec11e80db0d5613742a483ff068218e48f087150ee6052c3a78644807f067c2ae92f7033e000c3da9029180a00fc809404581020e040cf800302fa011402e8ab9030a03a40778a7c80bb000c1568081033e157480b805d10c21ed468680ef109101160408381033e000c2ae817d0166405c167818510c221a456380db0f6a1e3439283bd23d2024c0618a7d0732051c308846d23e22ffc1ee80448187020400182ed037e2a32059c00307424384323857103ba1b0c1568081033e08442ae901710c221a43da88350f1a47a4809809301b6090c26e84db009a0fcc25884af07ba22240ff80c306ca1974248861105da4a0453a405d859e2aea01fd03b21722e3a013c093014e0284059818a800b001401f857b14be0204549802715360b54324889f114e20fc41c82190cd5009e002803f0936000c2c683a10ebe17448758a9500ba143c54b86e9096a009c20c91750b9607640b48127039d017654a8a93094a2a442df90bc807f15ec0408381033e157400183170aba042424d8a630b2a17144308a6b0f6a0e8468685d114c90016040800500ba040c333811d09362a4c0d08a9c800b02042bd80fb007e04745498a5f153a199c1d884ed114602bc3a580bf116222d404987b5106a1e2442680048343085c61a411d8aba067c20f8294807f020407d83870cf205cc2c684a5093600fc3c2811d1526297c54e82091502199c38e84ed18360a341558f7c823b15ec0408003035620c408e40fb83d2042201fc49b0af602042ae800303de03ec0cf81eb007e16542b886c3074221a40d087410f1a12bc17686a52226197210cc6cf015e0fba10bc8b1116a1e241ce42098efe2c341d68b40835702040cf857b007e04240d58a7e83d715ec0f5811c83df2a4428a8a96807f067c2ae81eb06a6165442f803f204e29ac60d8ac683d71254370411d86a60e040cf855d02e61654140885f10c221a43da878d202634341e68a6515760a8408e40ff804a03fa059c0db05c502c610883b903fe236405b80b9012a35ca01fc38710c22e44434400581020e1c212855d02fa067c8c5891514be19ac05780b3016202fc049885903162fb401f85df000a0ff20f4c17d14e20f641a28a7e835707ac53a41a3800602040be819f23162a0412b81fe834315c426784da82e329ac55884ed158d03fe19a80ff0c5104761d8871d04a9020608e8081000616340b881a10152031c25280a9017e4a4c19f91cd02da0874033909b1a710686504811d0342))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc0cb8157028a372a150c64909550a7e8589225003e004c0b681670672044a14ec56d00c21f0c0114299954e0f1454f4251a01240143458ffa8427198c3338b0c8123084c050809108ca238a02dc05b0e31062e3b58d5a813b0a14128818b0d7e0272121c29903460a1412141cd83b20a1411e41719f2a0a641218171039a068a14cc283050e062214ad2af04450a4e7f2868d1fc10a2e9638441086a3d92140cf47086a112c7b8427f9f261a3c7fc41ad801a06b213ec5b9198109ee32682ca84c7235c527864b156100ee1cc837909aa00ec0538262809f029c02742718572236c34486911ffd09a6060811505aa05a2133c6490331098e1ae8c6484bf000c1c1928c8007000c5fa425b8006355a006c0030019038600180e084b3000c18c41198006046212bc003226909560018b7284a7000c5e0425180062ef2125c00313ad092600189de8487000c566423d80062c6a11dc0030a4d08d600185288467000c5bc422f800628a2116c0031645088e0018b3e8437000c55b4219800627e210bc003168d08260018b5683ff000c57941f380062af20f8c00316b107be0018b7c83d7000c5bf41e980062a2a0eec00313dd07660018b5a839f000c5a841cb8006279a0e4c003164d069e00181a6837f000c4f441b180062b720d6c00315f106ae0018aec8347000c56f41a1800628b20cfc003144106760018a3e8333000c589418b800628720c4c003161506160018b5c82e7000c58e417180062bea0b5c337160905a60018aae8297000c070819b092e2a4a0a0ca9b03362842097c6f71851047624c843a80531c9c394802880b7016c6948c3c81cf0ef490e40df80062a64011c00300460034561803f8006008c53d8023022a000c02e803f004604bc69a8003010a2a2c1468d09156e08442b483bd068206c48668bab07ea036c0789279027a0f74355825925f502160018bc11a6a000c2d68a54807f000c0118a0f0006008c08e812f21920504001856917820e0c38d8a6915162b4c186828d119609c440a8817031206dc3fc8d95010a00fc06d80e704fe037a0a0c00314d20f146a6412f80ba0724097413180062952097c023024b02cc00183c5155d04760018a0f00062fd42b4811d2512295208ec00317ea0e0c8648d4b025e29a202ec0030046003402e8ac281f7000c55e8ac5186a29a202ec0030046017407d8a7a822b000c50740fb80062af45628a8b11d6045c866405d800629ec001800d0ee6011402e8a0f000644d46b480e38006211c562405d800601745218ce9116240a45cc8a3a80bb000c5628ce9116240a442b81bf1a9501160018d570cf23e541428a6880731c1c7974023800a48042b584df0071001600280230ada1dac2d1859f0922128c2a080fb008a0174071846914fe2acc23b8aba81c70bcc5b88b6d0a222d8202ec5a309464b6454f8aab0a222ab2022ca13008a4b6451c4045a5b228bc2888a36804700140118045158e215c325856914fe04c45594045800a008c08e83ab0b55008e50992d91411001602e8005158201142b6876b0b46167c2a084a301f6036407184690046294a071c0450ada1dac2d1859f0a82128c07d80e315aa2bc46748ca31a19038e2b6876b0b46167c2a084a301f603640118aa2808b2afc2f38aad174222c2002c05d008a15b43b585a30b3e128c2a0857701f6036400280e314b2008e2df802281c705cc597846916c22d946458342800b15b43b585a30b3e150425180fb0aee001452885111499036620d841d19f6059a002c491074216fc840864708aa00141b58023153e11a40718eed1dea09446f740058e3a0d3c2348a63000a2992022c05d008a03645638ab30afe15a438d81731732192424b845f113e229c4d0924f0a5620e41f984a715762fb42b5809309b20404078826281b32b1c53683c51565011602e83ab008a295c0a08a4e808b0eac0a5804507c2036486681bf022e23ac54240d98b022e646748663092e117c45a87890926122c553840f0946142a022c3ab029601142c083ab024a1d2c45888b72052036455887ef155503662c0871d02e6159c5cc92eb157101161c083ab0b02052c09f84b90cf204943a588b1117240a43c68045050a0b6c1e5830b01b22ac45429141175606c481991130c8e0254846821b1eea045420984110efa3e4a06cc3ab17322a341b880d9206602bc04380be829729d453e81419f620b5207dc6c309a234f2002c1730ace001201ccbab0072433202eca0d13fa284c50482f1142215b43b583a101f607742d190810b82124425186470cc6281c1598ce90cc622d43c488830d2618ac02e8a250926288a098c8a90f16229c3f0828706fe0264119818b055212fa097c235044616b2093c06b2381047655892d9158d046e3268a928213000c55240ab873e046c0558242814718841cf83d30322028c3c14107874e0aea082cd810ed1040e46b8a9281f71dac0e540f580062b12061c00314f503060018ac28167000c53440b180062a6204bd20306ba2f6a045c39f20b102060cc80f50531017619681150e2d00fe3db925080730fd40974027883a002e03580be800b117c29588330609000e001810500720014083800b13a227544e48579004e17144ec803f13b6022c1568488807f000c01c89d1000a04144ea85790e3e218442f883f204e127c0ce40278006) (ReplayFast.packedGroup 6 0x8bc16e818680a30ad404280a303d1006615a812517aa19bc097854f034a0064083809f014a014204fc12f024a06942a78bd50cde0ad400c81070682099404f8050820f00340c2860b0312041c0618253037e06c415d8216837f131c10d41078312072c1248219020e06fa0c4c18903d906160c281dc80332f5433785890dd20b9c8b3887d206a00620d2c2a3024b0ad409281a4814704bc061830d051a1ba410d81871a12036c051811484bb0c34061412f866e04ba107c285016504be097820f01e20ada11cc8570261083e07881a58a9e02c2097c589025e2f5433786c90966069437486370e2907d612581e9062202c20ecc2a5057103c610787650dd21e6c078831b209a1e0a0e9c51f019103c62c281d8809b013484e844d0189034613888db04f20b62038d12b22910136931804d213a11341538071059206d2038c2a7009a143484e844d03ea17ec0fb807104e609bc136825d03a60f7407880e101a208e416082a505c20b7a038c071213a113405dc0bb0593022406342a783ea05ba13cc8db0d0a1a2c7c5418b83be04ea0acc3a1001a062c0ac425187ba09e20acc251001a49cc1d0816f054e01840ac827e82df05bc09d80e084a30034128928681a7034c06b82c484a300341d0818b04a10a9e02482d5054d094616b800d0592128c1d0825124e60bcc2c280c900c21c341da841d083603640a2cce102890bde3b5800c85e7003416b87b0858b059c0a2408f8b5e119c04780be856305740a48dd682130ac4162810885db021c33a42e18d1e1a240a78eb085bf058446e42a582c20a9216ac0a7217e075a167c12d018d0b361f2845d01910b26966800c858f127406442c58d221f2a15fc2bf1da23be43488f00857f0afc345868d1d990afe767868f1ded0ac676783f11ded0a960a78dd0853b04dc08c8e9a853304dc08c8e9c8483134c8d58274845b10440644221864249320f6c1bf061a072a0edc45b03da032208ec11d019107461da80c8836704c4077813101420adc058413382620e342b180b305060ecc11381e902d203d42b282cc82133b343428ed2819303243f5810881ab12b48c440c995220354554813305320322099c7770211032653080d5155203242348133140e0afc54f41338fb20422064c0d5155204240649273149903261de8109019206cc52640c98266205c5538a4d08d2042401d80c909be2a0c5d282a513c9032601d8109077e0322099ca0708d21ed40998ae700762cb46868b63172e0422099d02917322a7a094c31f058d035654f80d502fa042467488b120520b540e88aa681ab0424503927301aa414c234901d05f633a457388b1205204ca06ac1090ada1dac0ed80e10f361d0c3b5846921a608b40be92a30e8e49cc3e286b720ea04a454186fb00121b5c5a6822101a908b60e890d3152107462658a07077e074414e80e083a30eac0e8851306260f045af4221850e08820edc1db03a10886234876b1db1076e1d5837d08d20c4c7d183cc83a301845394145828a03820c7c5430b3d04ce5cc828715c1045e48883e681ab28cc9398ae481930bfc0114029868207e408b845d03a2032401484030be60d8c29e82f700da4264099802507a615348c740c981aa0b140fc811708b613f417482f700da04cc012909922b2140422e81f5018e452c06290c1015a48ac0a1818f0592032446d82df05620b8a0c7c0e104e20b3a06ac2f703f2045c22d80d522b2143206ac2c503f2045c22d84fd03a20bdc036909b03b6003411680d50266031c062814304de09b41bc818f072a1f342d78220845b031c0fc811703a20bdc036909b03b62f1c00681f905ee01b406a8133004a02b410880c5028609bc1bc8393048208863b9822c822f07e408b909d03d9045e84e82ed05ee01b416281d5022e0b8436a84ff02122a0c18582210ff61ed423489cf0b3a15b42b58aa70b522a82176c2f700da0b1417084ff0212281c2b787050b35074616281f905ee01b40e886270c4a07b4170c13301ae140c2c2810885b7057471941db86820b1417b8589018a050c6588bd501ae076a162c2f7068204da133c0b3183603d2050c33f0726446c949814711ca421405082670949028606380c501424662133c8df246a05b20a3c639094a0b6c063409184ce08f2041c4a3058900ee0a38725077a2ffc1ee821104ea020c1cc809103ca079c01d41a387060e340d1419f85c207241c0819e85c30df41c381a084ef0ef40d2827684ff0b8407040c9819209fc34186811efd0af632682bc85c73cac79342e1821e04ea16fcf870d0a3e42162c2c505b704b40624097812e0c8c1ef40978646078c04b870304090b667c186811f090b5e2b6800c812f0c9c1dc8096859f370c0ae8e5e84a310148c185b2845b09443e886810d0a400a0ecd0ab0b3d06261888313045906160e481d90412131c111417382e606241d8818482e70eac1d48172859b192c311873282e31dcc12d867902e10b2e2b282a0844b08948a042c9881609c2162c4a3018d0b067cf82c11f561a2c7d442c19f3e0b043428fa685831a047cf42b99d4e053470741ed83da111c222842f1c4d07b60f6844b086a3f6215bc125056b003406042b38566199c4ff42b38336199c52f42af9412066c549414b8296125c50442ad9bd2053474742ab8c922a4a154c53923cd065e34e85b6828b)) (q (ReplayFast.packedGroup 6 0x330c7ed40e79a56039c5f3419fa3fe408a097c1bb025e067c70d41bb9f72073c71440e58fd62a5c2b7859104e21244251827901ca2bac14392e103da2dbc323876b2545039613c8271092215bc2c880e5260206ea072c27904e212442b7859101ca06ee11481bb236508a61438a5281cb09c425185e104f21dac11492a322a2191c07281d084f31f6456042718fb215bc2c885a30ed62ab4138865b15ee09ec14384f284e3168c3b5856f0b2209c496c8af484e31f645cc85f5113d09be54b819b1419046e157864d13fa066c08d41ed83da46ca136c1d121ce0932029cc6f0192014a12ccfbb034a38720ddc64d0375093612681a1024a38a2126ce37034a3f7a0b2c70f059903e61fa80f902c908ee11d8e1b041238da11dc0c9024a3f2208dc11b149508be1178e29034238da11ac22f1c52061470d422f819206947dc4223857a27f2029c0531bcd04a618e8115100a3b640e681290485088608a856915d2030a10dc2550cb6090c7c7420b81620a8c15b41c9900a3b62026c1db009a0b320c4c18900b207720e2c17d037b07a400681bd01ea4abc458902904d106f609f801902310636054858a82c7310448441578b92082c60841239ede3ddc0c68e08822f08441dc9047037903fe0d281851bfd037611d8077841208d203ad1e106821c5c0b6842311bd01660c48223061e072202bc341040d015671d82091c45014e1048de0807336d40c28db6806b378c0c28de0806300c40e580851bfd00c670180c91ecd00a601882071be200a474a8055029a00e479791ad04b23c8c029822f089e21447908799006a01da029cdf100523a540a680391e5e09647918031213a07f201cc7031e6100c66f880291d2a05341a080e0805337c4018816100523c7a018cdf100a63c8c01880e0805337c40298f2300b2037479080c900523c9c0fc8f1b0c2600e410c882d00ea086a01cc0531e4600a479384e90071014e6f881c51be2037479080c900523c9c22880c701ba3c840148f2701fe37c401a80c900ee014c02b8e531e36077c0fc816e81ff37c406e8f21019200a4793845100de1e54854822f09c60d1a06ec0291e4e37c406e8df100523c9c2278f23006201d412c807d1e5e1e3c3ca867b2152045c843822e81bb06949128f2280eb07146f8402980523c8403a824d1ce618ac10381631be101d63158df1024a116430184231e5d00a66f881250c56088406e8e7302ae03840188f23089a048c0148f1b01fe01d2014cdf1024a088406e8e7302ae03840188f23089a18ac014820681ff175c07f8f2922fa3cc2110c62b1e5a1764110820680eb37c4092860718b221e41838074844309b47918df1024a11340148f1b0c0e316443c830710d639cc0b1c163044109b66f8803104430714070421ba15208ba0e2c15d1d7100c60d280311d2a13ac13640318436048c018816309020b3c729403180b204fc739803100ee1e5485481c51e5a131411041c5838a103c37f81da822f0b4c17e81168437086c7908453040e0164793826d09d63a540e2813f02c639cc0188077060e21e444887011e5909b60e2821b1e42016409f826f08a609b2137cf31081e1c0c0ed426d9e4e181411791c70431071609f81c4843704fc0e2840f07e6116409f86ff1e5a13043e3884b0441071612c8f2e822f460478d404f8bd6031200fc39903820cd400f808323ba013c17640eb8b0a15ac2cf92ad0e1605ba01fcddf029a3a1a002c005152a1fac10d400581d6045c53b821b04da00fc1868313150e274c58881c5000900fe01f8a5101d60bac55d426d81d609b455d40eb8436006455a826f152a0c6c55582c701d62994969866108be15fc116848b108240a45cc827081d7199c1378a9504360c6c55582c701d609c63bb8ab884df086c3b285a4807f045c53b821b24e605645058ab90ad209bc6348a9509be0064543803f074e2ba44e9426f9576086c0ac826d04dd045e10d811704df1fac54a411780c22ae410d811714a2192c143826f15761d9432d8f8e822f0cdc0308ab9043649cc505826d1576137c01d8a65050a045c0cd831b13a631e4842809e84df0184136cab905e22aaa132c64b0261026642d864f0132361212ecad9026109261248eef030a3b9a124c1a104123b92120c56b0d8d063e29d818e84773da40c28f70846b06847b24079884a01e2117c4250475088621282348433109420a407d884a01f2064c4410191085e22180c8841310fc06441ed893203220e7c43d0191072e22380c8837f146406441b1886e03220d2c4350191068621980c8833f10c4064419d885e03220c6c42d0191061e21580c8830b10a4064412f884e0322092c44b0191041e8528240820b0a4411040ff9e9a0b8a078c2b1055900fe1df803e81d305643054023877e008a052c0a7018d02062b98080811702a4045401f803e03fa007c013001d0186030800c8147007c180409f81920a2c86b8280803303c400c408588720322028c0c3010a030200cc1250546153c0978019056a014405880c304a6021612586bf022901460928bd50b121ba4028818d095a200431c83410e29014615a801917ae153c097819f024a2f54330824f001a01440e48223039e08240d08105051a125c22f86690c921ac407489a105422294144925a80a304bc028825d03d101461a082b5003204bc0618051033a) (q (ReplayFast.packedGroup 6 0x134c7b940378052000c006820d090e0e7c054915b00b618842528191017e03b41a0816d00ce02ac3d69263043a00dc102807507aa2d9c84d40318052000c0068031041a0e7c054915b0a0a016c25282ad0c3e1162018c00d0cb60954330800f000600ec76883411eba081c1028031036e01342488697110241f40258a9b035a08f41e18c088097003412a8697110241f40d1889903560c240cc403b801e090c1a0803180064c5c014820503ca050c05f826b1755003e014800d072a038400781950142095432d8031005203841ca833f2236154c00680a10cb609541df817d0cf2096c7848e3d034e1f043c9807c8063000c203823a8053000c0068029049600c40fa820b06ea00ec98b81708077037c019c00302d500c608a836d001a03040508553012e00cc07d40298052038408a80030682081c0db80310076028415a825d016500ee01883410006081c0db80df02d60ad408a8283012500c60018341040e06dc08a803b056a02c4119813100620a1c04c8d4c807707a42a982b5014200ec0ff92b503d500ee2a982b5014203d42788033916240a411c4029849600a4002c019008a0cfc050800317c61d148668005040e01240c1912f0a024aec47a826c80530ad400c804501420992002c8e50007001412580330052000c0fb81f9000a186c006803b072a032c0c683df213622fc12a865b00da01a201dc115006600ec014800303aa0034061822703d2071407a830f051a0ebc13487ff05c900ce0148045000a00ec0c4800303f218e400c8421023204dc0198ea4807700ec01480db008a000c0fb81f9000a0034025839b02c6038412a865b0052001400c806982320242025c029008a000c0fc8005100a00640708119026e05846e5403b8052036c02280030c3600ec84d80690095036e00181f703f20f7c384819e80bf06a42f28197243d00ce0d28dce805300a423180290006078c002800d03ea04a401980f3048500ce014800303ee00140e4839b0c72041415340298006078c169805f01b6090c096800303ee00a40fc8ed91d963774384803323da3b52096c243000607e4002828101c1036e00181f703f6017c00181f703f2001408a880503ea0ad456880c280bf0034096805f01b6030202fc3b30006078c0fc80050502363402f40db825a0ecc08a800303f200346c6813b01b6095444d412d800a092a090c1bd1d250016002832d028d03fe0bf80ff1ec9012e31c8120800b04bc19f8639000a04b40904005800604bc19f861b04061c24866806d1756426c0fb819f0c7202fc8a680b7036a06bc0258279056a030c35880048407201c097c003040607940978215027a033c5d54215800607e40b64203800607e430d84ef213507ee006839f031907d6006820b0ee5078600687730452083c05841b3801a05c2049c0450032037c08a82b5006206ca048ceb51baa1c3c0f08ea8806302c41298230800708fc0498031001a1c3c10d82b50062024c18580030c8e024408a80b10ad2083c12f40918bd207ec10a4003800602a40fd824680071c3c18580b1000602446a680b303bb0a1410140919e1e3b641428090812700c4006822b03f60774123848304220a6c649809304ea04541c980bd0e1e07d406082cb1a99077600681dd018108fe19e803083bb04c4018822b0c9608fc7c78e411e1e0a1c1a0833d02ba077211fc70f006108ae2f4800d047e09848d7822a84c3003413e862d04ed08fe2f4800d04c2443c32b8641259208fa130c261067a0112130d04f1b4d08fe3198044806307f40188261047e0d5c063426184c200c2141cd4b15b202ca130c00d0cb508560068655042a230a018c03103f907d676c8f0f0d1e3bfa097c019008900c631c90b90c7218c41ab80c5229a04bc018868f04e107ce0228189037a006466b417f81fe03247004091801a0242077d15b13d5038e14782008117030c161800480b702a40634045816200343b9804503e60ad4058808b050607a402d80f501c622e43c6817f01860fe40d992b50229016e058828703d200343b9808b05060ad40718131116208340779029022a030c2b4903b061a1aac1a0805a83e707a40fa81f284670834077802283eb0ad40588383046607d4142828701ea13c4458902917120664058808b04c2008c077813084c308340d5423381ea02c4186808b0dae08cc1428287018604c407780b2846700343b98f97238a44ca0fac38304c203d2045c0b1056a0e0c0fa8285050e03d40598295116222e4814878d02620b04045864704650b0608a88051142234c1cc818883eb0b0416381f51ec50b1e006877285830c2c0588283056a0e0c1e5881501ea409c14a42bd82321322101c56504050aee0928f7085730c4c061429599d20a520a7cdcb029e00fa15bc1fd040a012496e416182ba058401f42ada4c6091c2f991ae845319e411442a79ede032470442a1824a03247e6419d839606740428e148523011c063428b9eee061c7b7428384ae02c2119c7330aaa16420e9c1d3037e08ca0ddc0c717720b32097c12f03750a060af815d1bf9017e02f8283016500d601a80c9034a3b9213dc27b034a03247e0427b9c5e0614711427984f2387c0c28e2c84f306940648fbc84e309c470b81a51f6909c606481851c4906ee0dd8fc48453096c7ca41ed8b0a13d40e787c911f1073e2cc84488377) (ReplayFast.packedGroup 6 0x1c3c0b7802f05ee034c02f906b00a6038402e81b904c5017602980e1096e0d6407e805d01d1017e07c818504b10086006805f004a01cc04980350e1e48940b6802101c1017e006802500e6495401a405384c6023c15786490281003602980e1007e006c01280730476008c007800d083646dc021c68301e100360398025001e034c11d80e1095a13dc1628043021a0444047805f001901b60af800480bf2d54131405380e600f2023c0eb030e06c4711403f80e6000402c401b80e600e400d864700e600e41b9817706d2009405e80590052011c0078053213a09d433c805f08ae00fa02fc0bd06d20dcc039909d04ea00bc0bb81e700de4334082404780b201cc01c837702f205dc0bd80250e1e1c240b784d70086047c1a580ac807f02d4007909d040100e60738058804b48640398d9b007e46742dd83eb0b72011c01c826d0d1a01cc90c803f1b3646742dd83eb005a038402f8e271bce2ec45d981bf02a605246e38dd305ea033c03e804b026e04d406f8025063a028a02fc1a502ba3bba01fd19d0b760fac2dc91a52172366c85383f700fa024425680e702ee0d841b9824508ad00e603c803f19de33b470281a500723dc201fc079024a2e7c5ce81a11c0200e685383f700de01f427d9166805b01cc02b4025845a09ba011c03f1ed20324702401f89d23bba000c2f70c8e0004052804d01b2041c00f80230e1e015c6bf826c80470bdc24280a50c8e006c025803701ce041c012801f096e000402680d900d22f64248865b011e00bc0b784cd0302003c315802d03ee01ec0e082510046042a016c00f0c5605bc04781fd00da021c05f88d1005a3e841ee802380462a6c1098225140900b60808d7e803f0294323801b009600dc0738107004a000417b804d01b201a45ec865b011e035427c9183013e00d400785e90e1e1c2432a816f04f218ec053812b0372007c05f811303ae00b40e1824f01ae03e401c80c91f7e3e6479b860900bd00e601c8e151c1a37d41e3828881af06940c28e211be6382c307805e814f05bc047810d04fe029c0e388ce804b012c01280d725fe039a083c00105ee029402680d90096191c00d865b011e121401b80e701a6041c25b82c5022a13342f4800e822b0b14916802f006a003c387816d01c206fc137410780020bdc052804d01b2191c00d80d50a12460c381800e81b3191c00d865b011e08748a890a7006e0354009806f09f605140b6816706720362082c0e1056603c2052c2f7043a0f6c08280a50239041614890e6814b0bdc32d85e9014a102407dc19d04e103e612c80c91c5503d614986870d063f7a06ac07d00f20352079c70f00b500f602b83410079036606c811300fa034c2834057801e42e402b40c387ea04f420380d3018503be126868d0d063f840d28e3881db08bc3468fe301d706147e640e985562a6a001c1ed0005039e0e7800281cb039c00140df81ca000a06dd04b0005032e075800281870904001401f803e000a060c3c9000502ce0c780028163132c00140838106000a055d295000502a65cb800281430ba4001407180e2000a04ec2a90005026e82480028133137c0014097a292000a049c79b0005024623d8002811f49cc001408b8326000a040d14b000501f62c2800280f315ac00140758b0e000a039c4a3000501a63b2800280b7168c00140598b3e000a028c59d000501362cc80028097165c00140458ade000a01fc125041237fa01dc7c502b2087201bc63f011d00ce3f580028063049c062402f8ee2000a014d201000500860b0814e801f11640e8400d82c200140af814e800b00fc0b09308800700140018d91001d000e059800d0182000c01080f5018610340b440058006008400282b5005205cc058816901660ae40ee4029801e001409f8029100a0e7c05481910b2214f40bb915b0006011414d8049022d00a6058800303c2000c12b8045056a00840078005027e0034045808100a1000e007800302ea082a005c61f000f002c8534003801e481c0078003042200641de8107000a04fc0108137001a01cc0f38007100a00a40f987050cfa07bc0f885b50441001e1de800f00420e7c05480e902ae0642001c0190006083c003800f000a04fc0774007801a07340108005013a02c2001c005027e008402c81370232000c15e829d1d321c2c3828e9f1d4217643018007100a3a12003c00f000a001c8ad81d2800f003c0548e4502fa087c62c8dcd10ea21e401787a1060e026c00380788053048400240218066003e00780b1006e00a4002813f001a025c01087670032046409b865b1d6900860988021022a003406081e9256a03d2010c021006100de00682548063003c0584029801e02c4098800d004204540608857113e409c11382668043003409980c0801f00a4010800502620dfc15a800f03d202cc18890ff0062205a007c3bf0416003a018c37f20522e240b44029801e0a8c0108005027e00a4098800d0182192c32d829880530064007c00f00430a1c098400f877e00343b982b501ea44cc132800e800b0014070400f801a1dcc83490731f1d00161a080290006081c00787a324c60012007c003040e00dc390800580060814018800d006e196c12a8029001e00ec98b81e5008a00141de80f9052e00840768baa8077000c102800f048606cc7ae8f6b1c0e3b447c1801905de)))) (q (q (ReplayFast.packedGroup 5 0x9409a82c48017000c0398019001618dc5d5816f0036485a005c00b001a02fc039801d0016003405f807317ce003c0eb84088033002c039801900462f9c916800e8047002c00c800d017e01cc00ec273040242e400740198016003405f800300e648bc31b801d015202c40198035046a19e405b80b900a602540704003801a01cc00184050046006486683411756002c06780bf04f600b403481fd0cf201241ee40198056008c005800d01b6022c04780730032000c20280bf005a00a415b402d828609cc04c867880570384039802300060074006802b021e33844c98061236201cc0118003003a101411a80730066000c20281030446066c01a402b8046002c0398019000610140b780298e1e09ea011c0230076001c03980010006101413d40238032008c0398003080a00840398003080a03fa011c00d244202fa00cc07300061014011802b005200640398003080a002c11d86831f96032471c402b805201cc0018405001a08bc02b824901c200cc029815920ea046a014c03b000e01cc0018405000200a200cc0730006101400c800100760074003828b0d0e00aa00ed1af02b201fa00cc073003208ec3468073001601da00cc073003219fc34682091ed90066039823a8007000c83480190c6e00742dc8073005a400c8c18007005100b60019069003218dc00e85b900e600b43438f8f2306001c145402d800641a400c8637003a16e403990092306001c015cfd5030e3fa200ec01d0cfe1a347ca401da00a1a0c7c44019800641a42dc80730002001c0168637045e0374341868d01ea06147e540038b7616e403a801900d203943ad835b00060b5c0154003803201a407280cd001a01d43ad836706b63afc00180730c6e196c01b40038b7616e4039914d2016429c00e8002806f00b40768122805b435c077809e8033002c00c8637001d006603a800d00e6435c3bd8407002a004c32180112362006407380e5005a0b44162401980e6101c00b85bd003212da005c00d00e6002a017c02f034a0aea017ce0103423812003c00d00e6001a012c07d00f212b401c401b880a48b420482c502de032c1958138801b01cc012800d00fa012c00d925504f5006e006804b00350036006804d00f201140128073005e09ec8589225053e0512017c04d0037009403982a100a9003600d800c8053011c7f18fc1042e38ba00dd261006e0094039801b01fe008611a868300bd006e05983eb0b82498401b808d004a01cc020915100de08dc381823b0046010c01e80e0801b01cc006802100b21c3c00d922502da01b4070401b803600fc006802100b200a4012807301fe08d43418073004a) (ReplayFast.packedGroup 4 0x38a00ec01700360004063800303b60b345e384d30be601c200dc019001e0004070805b0e1e058200cc0170023000406280c703be016c008808102de2ee40b240118002027402d80c5018e019c0ef8003068e2ee4008816e802f000400682be80170004062818b018d001e003800b0032005a005c001001500660008e0f02be3792003c001000e002e00581da800f003c07080190002006c0ad80071d15006e00080191d4e001e00080c5018e077c0034019829a005e00780e0802b046c0ac8052802719540558658801f0d0400740118e160302007c0830005003631c8002800f001c73c815b1cc9001e0a881551db5000e00380010522031c0068003232e076a006c0791b35001e000805b001e1c3c000805b002203840068007018e062c0ec4011801e0004003870f059d0036007800d000202140e580fb243636ea007c00105990036057800680170004079400780020312001c00100a201f40274001801a01cc05f800b001e000c07f827b00020082001c003001a01cc00380270de617043d48024801f002c039800f0b7217b42f980070021003e005800300e648b420480150026003c02092ff01661524384801181de00ba007c00d00e610240098011245a000c012816f058a003c19680c2801f01cc9168003001a10240098011002e)) (q (ReplayFast.packedGroup 3 0x3c070800b0009000e0198001018e0024001800f01c2004403e808101420b345e3814b002a430465e4011800203140ed91ab0b72170406880130035002600480210022006400080c51bca37a46f3861912a50026000809b000600440118021003a093c00b904f20d241ac84f8eef060617fc30e8ec700120c5403287d5105e007c10c4021803200040108de48047000401840218d2200646ee401d8032005c00080c51bca00740358de308fe37a441181da803b000405d80c4803700040dd4011802e0044000805b002e025c3c18bcf0e06042200cc01b003a006400080c7018a022400b800303b60b340358bb901ee) (q (ReplayFast.packedGroup 1 0x25c011800d03b50016000809b0066000c004800f0002052c00a800700c60b6a001c009001e000400180e100b61c3c140800b0562001434482a4800b) (ReplayFast.packedGroup 0 0xf01c2000c0008005008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33760 : (runProg 6 (evenMask 217) (s33760,get4 s33760 0) p33760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h68 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,Z7835,(R u1 Z3 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R Z5060 u15 15) u79 79),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1753,Z6130,Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R Z6820 u68 68) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1203,(R (R Z5247 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u39 Z1984 39),(R Z6341 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2843 56),Z7285,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z500,Z4187,Z500,Z500⟩,⟨Z1408,Z5516,Z1408,Z1408⟩,⟨Z2235,(R Z6488 u88 88),Z2235,Z2235⟩,⟨(R u124 Z3082 124),(R Z7474 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z685,Z4526,Z685,Z685⟩,⟨(R u29 Z1503 29),Z5899,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6662,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,(R (R Z7666 u64 64) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,Z5122,Z1096,Z1096⟩,⟨Z1815,Z6194,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z6846 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3874,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1310,(R (R Z5270 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u56 Z2047 56),Z6384,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2927 113),(R Z7341 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R (R Z4216 u15 15) u79 79),Z536,Z536⟩,⟨(R u124 Z1443 124),(R Z5589 u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2260 44),Z6526,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7502 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z796,Z4588,Z796,Z796⟩,⟨(R u93 Z1535 93),(R Z5986 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),Z6692,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3373,Z7707,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,Z5176,Z1141,Z1141⟩,⟨(R u44 Z1833 44),Z6242,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2714 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4062,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1349,(R (R Z5302 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u44 Z2150 44),Z6426,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2983 124),(R Z7406 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z567,Z4318,Z567,Z567⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5662,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2318 109),Z6562,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7540,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z920 84),Z4911,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1617,(R Z6022 u68 68),Z1617,Z1617⟩,⟨(R u113 Z2511 113),(R (R Z6749 u68 68) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3471,(R Z7740 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,(R (R Z5225 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6294 u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2787,(R Z7191 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z471,(R (R Z4122 u15 15) u79 79),Z471,Z471⟩,⟨Z1377,(R Z5464 u102 102),Z1377,Z1377⟩,⟨(R Z2188 u108 108),(R Z6454 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3026 124),(R Z7442 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u44 Z585 44),Z4402,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1487 93),(R Z5760 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z6596,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3293,(R Z7641 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R Z960 u20 20),Z4964,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6070,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z6783 u68 68) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z7783,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7845 u64 64),(R u1 Z9 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5064 u15 15) u79 79) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1761 u102 102),Z6146,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2586 49),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5252 u15 15) u79 79),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1996 39),(R (R Z6346 u64 64) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2850 56),(R Z7298 u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z504,(R (R Z4198 u15 15) u79 79),Z504,Z504⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R Z2239 u108 108),Z6494,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7479 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z695,Z4546,Z695,Z695⟩,⟨(R u29 Z1507 29),Z5939,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R Z6670 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R (R Z7677 u64 64) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5133,Z1108,Z1108⟩,⟨(R u44 Z1820 44),Z6202,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2626,(R Z6851 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z287 72),Z3878,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1321,(R (R Z5276 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6396,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z7348,Z2942,Z2942⟩⟩,⟨⟨Z546,(R (R Z4227 u15 15) u79 79),Z546,Z546⟩,⟨(R u84 Z1447 84),Z5610,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6534,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7507 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4614 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5994 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R Z6700 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,Z7719,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1837,Z6254,Z1837,Z1837⟩,⟨(R u56 Z2748 56),(R Z6944 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,⟨Z1355,Z5419,Z1355,Z1355⟩,⟨Z2161,Z6434,Z2161,Z2161⟩,⟨(R u124 Z2987 124),(R Z7421 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u44 Z572 44),Z4330,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1471 29),Z5701,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R Z6568 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),Z7544,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4924 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1627,(R (R Z6027 u64 64) u68 68),Z1627,Z1627⟩,⟨(R u113 Z2515 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,Z7754,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,(R (R Z5230 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1931,(R (R Z6304 u80 80) u88 88),Z1931,Z1931⟩,⟨(R u39 Z2801 39),(R Z7197 u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,⟨Z1383,(R Z5474 u102 102),Z1383,Z1383⟩,⟨(R u44 Z2197 44),(R Z6462 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3031 124),(R Z7450 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4426,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5778,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6606,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3300,(R Z7646 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u84 Z970 84),Z4997,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6086,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6789 u68 68) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,(R Z7793 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R (R Z5071 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1770 39),Z6162,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),(R Z6834 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R u93 Z1281 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R Z6354 u88 88),Z2030,Z2030⟩,⟨(R u56 Z2859 56),(R Z7305 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z509,(R (R Z4206 u15 15) u79 79),Z509,Z509⟩,⟨Z1419,Z5550,Z1419,Z1419⟩,⟨(R u44 Z2244 44),Z6510,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3100 124),(R Z7484 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4562,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5966 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2450,Z6678,Z2450,Z2450⟩,⟨Z3352,(R Z7682 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1117,Z5150,Z1117,Z1117⟩,⟨Z1825,Z6218,Z1825,Z1825⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6857 u68 68),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u39 Z316 39),Z3882,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1327,(R (R (R Z5283 u15 15) u79 79) u102 102),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R Z6402 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z7388,Z2965,Z2965⟩⟩,⟨⟨Z558,(R (R Z4235 u15 15) u79 79),Z558,Z558⟩,⟨Z1451,(R Z5618 u102 102),Z1451,Z1451⟩,⟨(R u45 Z2304 45),Z6546,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3181 u64 64),(R (R Z7511 u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4654,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R Z6006 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),(R Z6710 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3430,(R Z7729 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,⟨Z1149,(R (R Z5215 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1850,Z6272,Z1850,Z1850⟩,⟨Z2769,(R Z7080 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,(R Z5434 u102 102),Z1359,Z1359⟩,⟨Z2179,Z6442,Z2179,Z2179⟩,⟨Z2991,(R (R Z7429 u80 80) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z576,Z4362,Z576,Z576⟩,⟨(R u29 Z1475 29),(R Z5720 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z6580,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3245,(R Z7567 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z929,(R (R (R Z4928 u15 15) u79 79) u102 102),Z929,Z929⟩,⟨(R Z1631 u64 64),Z6038,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2519 113),(R Z6771 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z7762 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R (R Z5236 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1943,(R Z6312 u80 80),Z1943,Z1943⟩,⟨Z2831,(R (R Z7201 u64 64) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z489,Z4151,Z489,Z489⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨Z2204,(R Z6473 u88 88),Z2204,Z2204⟩,⟨(R u124 Z3035 124),(R Z7456 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨(R u93 Z1495 93),(R Z5806 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6614,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3309 124),(R Z7654 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z980,Z5014,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3563,(R Z7807 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5097,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z6184,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z6842 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R u93 Z1293 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6368,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7332 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4211 u15 15) u79 79),Z522,Z522⟩,⟨(R (R Z1438 u20 20) u60 60),Z5576,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2251 44),Z6515,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7488 u64 64) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z722,Z4582,Z722,Z722⟩,⟨(R u93 Z1531 93),(R Z5978 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2475,Z6683,Z2475,Z2475⟩,⟨Z3359,Z7688,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z5159 u102 102),Z1128,Z1128⟩,⟨(R u44 Z1829 44),(R Z6230 u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6870 u68 68),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u72 Z332 72),Z3886,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1341,(R (R Z5296 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨(R u124 Z2975 124),(R (R Z7399 u80 80) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z562,(R (R Z4250 u15 15) u79 79),Z562,Z562⟩,⟨(R u124 Z1455 124),Z5637,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z7523,Z3205,Z3205⟩⟩,⟨⟨(R Z904 u20 20),Z4674,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),(R Z6014 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R (R Z6730 u64 64) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z7736,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z5221 u15 15) u79 79),Z1154,Z1154⟩,⟨(R (R Z1868 u68 68) u108 108),Z6282,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7165,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,⟨Z1369,Z5443,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R Z6448 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3020 u60 60),(R (R (R Z7433 u64 64) u80 80) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4380,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1483 29),Z5738,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z6588,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3260,Z7625,Z3260,Z3260⟩⟩,⟨⟨Z954,(R (R Z4935 u15 15) u79 79),Z954,Z954⟩,⟨(R Z1654 u88 88),(R Z6054 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z6778 u64 64) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,Z7770,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3799,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z5241 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,(R Z6326 u80 80),Z1948,Z1948⟩,⟨(R (R Z2837 u103 103) u120 120),Z7240,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z496,Z4163,Z496,Z496⟩,⟨Z1395,Z5501,Z1395,Z1395⟩,⟨Z2231,(R Z6480 u88 88),Z2231,Z2231⟩,⟨Z3044,(R Z7463 u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4474,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5838,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z6654,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,(R Z7661 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1024 84),Z5037,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1734,Z6114,Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7813,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R Z7836 u64 64),(R u1 Z5 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5061 u15 15) u79 79),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1754,Z6132,Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R (R Z6821 u68 68) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1205 56),(R (R Z5248 u15 15) u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1987 39),(R Z6342 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2844 56),(R Z7291 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z501,(R (R Z4194 u15 15) u79 79),Z501,Z501⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨(R Z2236 u108 108),(R (R Z6489 u64 64) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7475 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z686,Z4527,Z686,Z686⟩,⟨(R u29 Z1504 29),Z5915,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6664,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3327,(R Z7673 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z5128,Z1101,Z1101⟩,⟨(R Z1817 u103 103),Z6196,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1311,(R (R Z5271 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u72 Z2074 72),Z6386,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2928 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z537 u15 15),(R (R (R Z4218 u15 15) u79 79) u102 102),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u84 Z1444 84),Z5593,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6528,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7503 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R Z4595 u102 102),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R u93 Z1536 93),(R Z5988 u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6694,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3375,Z7708,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5186,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1834,Z6244,Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R (R Z6882 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z4070,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨Z1350,(R (R Z5305 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u44 Z2151 44),Z6428,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2984 124),(R Z7409 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z568,Z4322,Z568,Z568⟩,⟨(R u29 Z1468 29),Z5666,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z921 84),(R Z4912 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1618,(R Z6024 u68 68),Z1618,Z1618⟩,⟨(R u113 Z2512 113),(R (R Z6752 u68 68) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z7742,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R (R (R Z5226 u15 15) u79 79) u102 102),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6296 u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7192 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z472,(R (R Z4123 u15 15) u79 79),Z472,Z472⟩,⟨Z1380,Z5466,Z1380,Z1380⟩,⟨Z2189,(R Z6456 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R (R Z7443 u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z594,Z4414,Z594,Z594⟩,⟨(R u93 Z1488 93),Z5772,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z6598 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3294,(R (R Z7642 u64 64) u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u84 Z967 84),Z4978,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6078,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6784 u68 68) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3533,(R Z7786 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,Z7846,(R u1 Z11 1)⟩,⟨(R u29 Z1056 29),(R (R Z5066 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1762,Z6150,Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z6829 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5253 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u39 Z1998 39),(R (R Z6347 u64 64) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2852 56),(R Z7299 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z506,(R (R Z4199 u15 15) u79 79),Z506,Z506⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3091 124),(R Z7480 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z696,Z4547,Z696,Z696⟩,⟨(R u29 Z1508 29),(R Z5954 u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6672 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3337,(R Z7678 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,Z5141,Z1111,Z1111⟩,⟨Z1821,Z6210,Z1821,Z1821⟩,⟨Z2628,(R Z6852 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨Z1322,(R (R (R Z5278 u15 15) u79 79) u102 102),Z1322,Z1322⟩,⟨(R u45 Z2090 45),(R Z6397 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2946,(R Z7352 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z547,(R (R Z4230 u15 15) u79 79),Z547,Z547⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5611,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,(R Z7508 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4615 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5996 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),Z6702,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3418,Z7723,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R (R Z5211 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u44 Z1838 44),Z6256,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2749 56),(R (R Z6945 u64 64) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4082,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5424,Z1356,Z1356⟩,⟨Z2170,Z6436,Z2170,Z2170⟩,⟨(R u124 Z2988 124),(R (R Z7423 u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z573,(R Z4334 u102 102),Z573,Z573⟩,⟨(R u29 Z1472 29),Z5710,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),Z6570,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R Z7545 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4925 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1628 u64 64),(R (R Z6028 u64 64) u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6764 u68 68) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,Z7755,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,(R (R Z5233 u15 15) u79 79),Z1173,Z1173⟩,⟨Z1936,(R Z6306 u80 80),Z1936,Z1936⟩,⟨(R u39 Z2804 39),(R Z7198 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z483,Z4138,Z483,Z483⟩,⟨Z1384,(R Z5475 u102 102),Z1384,Z1384⟩,⟨(R u44 Z2198 44),(R Z6464 u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3032 124),(R Z7451 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4430,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1492 93),(R Z5800 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6608,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3302 124),(R Z7647 u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u84 Z971 84),Z5005,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6790 u68 68) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3543,(R Z7795 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1783 39),Z6170,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2591 49),(R (R Z6838 u64 64) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R (R Z5259 u15 15) u79 79) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2031 39),Z6358,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7306 u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z510,(R (R Z4207 u15 15) u79 79),Z510,Z510⟩,⟨Z1425,(R Z5554 u102 102),Z1425,Z1425⟩,⟨(R u44 Z2246 44),Z6512,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7485 u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4564,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5970 u68 68) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 Z2453 44),Z6680,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3353,(R Z7683 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z5151,Z1118,Z1118⟩,⟨(R u44 Z1826 44),Z6222,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2664 84),(R Z6858 u68 68),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u39 Z319 39),Z3883,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1328,(R (R (R Z5284 u15 15) u79 79) u102 102),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R Z6404 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),Z7390,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4236 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u124 Z1452 124),(R Z5620 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2305 45),Z6548,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3182 u64 64),Z7514,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4666,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R Z6008 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2499 49),(R Z6712 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3451,(R Z7731 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1151,(R (R Z5216 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1856,Z6274,Z1856,Z1856⟩,⟨Z2778,(R Z7083 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z4096,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5436,Z1360,Z1360⟩,⟨Z2180,Z6444,Z2180,Z2180⟩,⟨Z2997,(R (R Z7430 u80 80) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u44 Z578 44),Z4364,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1476 29),(R Z5723 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6582,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3246,(R Z7587 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z934,(R (R Z4930 u15 15) u79 79),Z934,Z934⟩,⟨(R Z1632 u64 64),(R Z6042 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2521 113),(R Z6773 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,Z7763,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3793,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1193,(R (R Z5237 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1945,(R Z6314 u80 80),Z1945,Z1945⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7203 u88 88),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨Z2209,(R Z6474 u88 88),Z2209,Z2209⟩,⟨Z3037,(R Z7459 u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4462,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5809 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6616,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3314 u120 120),(R Z7655 u88 88),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z988,Z5015,Z988,Z988⟩,⟨Z1712,(R Z6100 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6796 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,Z7808,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R Z5106 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),(R Z6186 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6843 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3866,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1304,(R (R Z5266 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6378,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7337 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z528,(R (R Z4212 u15 15) u79 79),Z528,Z528⟩,⟨(R (R Z1439 u20 20) u60 60),Z5579,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2253 44),Z6516,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7489 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z789,Z4583,Z789,Z789⟩,⟨(R u93 Z1532 93),(R Z5980 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u108 108),Z6684,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3366,(R Z7696 u64 64),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,(R Z5160 u102 102),Z1131,Z1131⟩,⟨Z1830,(R Z6232 u64 64),Z1830,Z1830⟩,⟨Z2681,(R (R Z6873 u64 64) u68 68),Z2681,Z2681⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4050,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1343,(R (R Z5297 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u44 Z2138 44),Z6414,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2976 124),(R Z7400 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4251 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u84 Z1456 84),Z5638,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),Z6556,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,(R Z7530 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z906 u20 20),Z4730,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),(R Z6016 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),(R Z6738 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,Z7737,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,(R (R Z5222 u15 15) u79 79),Z1155,Z1155⟩,⟨(R (R Z1869 u68 68) u108 108),Z6286,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7173 u80 80),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,⟨Z1370,(R Z5445 u102 102),Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R Z6450 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3022 u60 60),(R Z7436 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z582,Z4382,Z582,Z582⟩,⟨(R u93 Z1484 93),Z5745,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z6590,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3261,(R Z7635 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4936 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1655 u80 80),Z6058,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z6779 u68 68) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3527,Z7771,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3800,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1198 u88 88),(R (R Z5242 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1950,(R Z6328 u80 80),Z1950,Z1950⟩,⟨(R (R Z2838 u103 103) u120 120),Z7244,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z497,Z4170,Z497,Z497⟩,⟨Z1396,Z5502,Z1396,Z1396⟩,⟨Z2232,(R Z6482 u88 88),Z2232,Z2232⟩,⟨Z3051,(R Z7464 u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4476,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5846,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6656,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3320,(R Z7662 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1030 84),Z5046,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1735,Z6118,Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,(R Z7814 u64 64),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,(R Z7839 u64 64),(R u1 Z7 1)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z5062 u15 15) u79 79),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R Z1759 u102 102),Z6134,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2578 49),(R (R Z6823 u68 68) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1210 56),(R (R (R Z5249 u15 15) u79 79) u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1989 39),(R Z6343 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2846 56),(R (R Z7295 u80 80) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z502,(R (R Z4195 u15 15) u79 79),Z502,Z502⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R Z2237 u108 108),(R (R Z6490 u64 64) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7477 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z693,Z4531,Z693,Z693⟩,⟨(R u29 Z1505 29),Z5923,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6666,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,(R Z7674 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,(R Z5129 u102 102),Z1106,Z1106⟩,⟨Z1818,Z6198,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z6848 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3876,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1315,(R (R Z5272 u15 15) u79 79),Z1315,Z1315⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6388,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z7344,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,(R (R (R Z4219 u15 15) u79 79) u102 102),Z541,Z541⟩,⟨Z1445,(R Z5599 u102 102),Z1445,Z1445⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6530 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7504 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R Z4602 u102 102),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨Z1553,(R Z5990 u68 68),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),Z6696,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3382,(R Z7711 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z1835 44),(R Z6246 u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,(R Z6920 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z4074,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1353,(R (R Z5306 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u44 Z2152 44),Z6430,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2985 124),(R (R Z7410 u64 64) u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4326,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1469 29),(R Z5675 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),(R Z6566 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),Z7542,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4922 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1620,(R (R Z6025 u64 64) u68 68),Z1620,Z1620⟩,⟨(R u113 Z2513 113),(R Z6753 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,Z7743,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1170,(R (R Z5228 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u109 Z1917 109),(R Z6298 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2796 56),(R Z7194 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z475,(R (R Z4124 u15 15) u79 79),Z475,Z475⟩,⟨Z1381,Z5467,Z1381,Z1381⟩,⟨(R u44 Z2191 44),(R Z6458 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3029 124),(R Z7444 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4420,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1489 93),Z5773,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R Z6599 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3296 124),(R Z7643 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4981,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6785 u68 68) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3534,Z7787,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z7847 u64 64),(R u1 Z12 1)⟩,⟨(R u29 Z1057 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1763 u102 102),Z6154,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6830 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z5256 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),(R (R Z6348 u64 64) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2853 56),(R Z7302 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z507,(R (R Z4202 u15 15) u79 79),Z507,Z507⟩,⟨Z1414,Z5541,Z1414,Z1414⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨(R u124 Z3093 124),(R Z7481 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z715,Z4550,Z715,Z715⟩,⟨(R u29 Z1509 29),(R Z5958 u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6674,Z2435,Z2435⟩,⟨Z3339,(R Z7680 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z1114,Z5143,Z1114,Z1114⟩,⟨Z1822,Z6212,Z1822,Z1822⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6853 u68 68),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1323,(R (R (R Z5279 u15 15) u79 79) u102 102),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R Z6398 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,(R Z7361 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z548,(R (R Z4231 u15 15) u79 79),Z548,Z548⟩,⟨(R u124 Z1449 124),Z5615,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2299 45),Z6538,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3179 u64 64),(R Z7509 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4619 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5998 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),(R Z6706 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3422,Z7725,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),(R (R Z5212 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1845,Z6258,Z1845,Z1845⟩,⟨(R u56 Z2750 56),(R Z6991 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z429,(R Z4086 u102 102),Z429,Z429⟩,⟨Z1357,Z5426,Z1357,Z1357⟩,⟨Z2171,Z6438,Z2171,Z2171⟩,⟨Z2989,(R (R Z7426 u80 80) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u44 Z574 44),(R Z4336 u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1473 29),Z5711,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6572,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z7553,Z3237,Z3237⟩⟩,⟨⟨Z927,(R (R Z4926 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1629 u64 64),Z6030,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6767 u68 68) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z7758 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z5234 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1937,(R Z6308 u80 80),Z1937,Z1937⟩,⟨(R u39 Z2807 39),(R Z7199 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z486,Z4146,Z486,Z486⟩,⟨Z1385,(R Z5476 u102 102),Z1385,Z1385⟩,⟨(R u44 Z2199 44),(R Z6470 u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3033 124),(R (R Z7452 u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4432,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R Z5801 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6610,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3303 124),(R Z7648 u88 88),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u84 Z972 84),Z5006,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6092,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6791 u68 68) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3546,Z7803,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5089,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z6178,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6839 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,Z3856,Z256,Z256⟩,⟨(R u93 Z1287 93),(R (R Z5261 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2032 39),Z6362,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7308 u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z511,(R (R Z4209 u15 15) u79 79),Z511,Z511⟩,⟨(R Z1434 u20 20),Z5567,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u44 Z2247 44),Z6513,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7486 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4568,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5974 u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2459 u64 64),Z6681,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3355,(R (R Z7684 u64 64) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5155,Z1119,Z1119⟩,⟨(R u44 Z1827 44),Z6226,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 Z2668 124),(R (R Z6862 u64 64) u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3884,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1330,(R (R Z5292 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6408,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2971,(R Z7391 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4246 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u84 Z1453 84),(R Z5623 u102 102),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,(R Z7521 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4667,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6010 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),(R Z6721 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3452,Z7733,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1152,(R (R Z5217 u15 15) u79 79),Z1152,Z1152⟩,⟨(R (R Z1866 u68 68) u108 108),Z6276,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7127 u64 64),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5437,Z1362,Z1362⟩,⟨Z2182,(R Z6445 u64 64),Z2182,Z2182⟩,⟨Z2999,(R (R Z7431 u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z579,Z4374,Z579,Z579⟩,⟨(R u29 Z1477 29),Z5732,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨Z3258,(R Z7596 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z936,(R (R Z4931 u15 15) u79 79),Z936,Z936⟩,⟨Z1645,Z6046,Z1645,Z1645⟩,⟨Z2522,(R Z6774 u68 68),Z2522,Z2522⟩,⟨Z3505,(R Z7765 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3794,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),(R (R (R Z5238 u15 15) u79 79) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,(R Z6316 u80 80),Z1946,Z1946⟩,⟨(R Z2835 u120 120),Z7207,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z492,(R Z4155 u102 102),Z492,Z492⟩,⟨Z1393,Z5497,Z1393,Z1393⟩,⟨Z2229,(R Z6476 u88 88),Z2229,Z2229⟩,⟨Z3038,(R (R Z7460 u64 64) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4466,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5810 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z6618,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3317,(R Z7656 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5027 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1723,Z6102,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z6797 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,Z7810,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,Z5110,Z1091,Z1091⟩,⟨(R Z1813 u103 103),(R Z6188 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6844 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R (R Z5267 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u56 Z2042 56),Z6380,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2895 49),(R Z7338 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4214 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1440,Z5580,Z1440,Z1440⟩,⟨(R u44 Z2255 44),Z6518,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7493,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z790,Z4584,Z790,Z790⟩,⟨(R u93 Z1533 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6688 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3368,(R Z7704 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,(R Z5163 u102 102),Z1139,Z1139⟩,⟨Z1831,Z6238,Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6874 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4054 u15 15) u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1347,(R (R Z5298 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u44 Z2139 44),Z6416,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2978,(R Z7402 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z564 u79 79),Z4314,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5646,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2316 109),Z6558,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7531,Z3207,Z3207⟩⟩,⟨⟨(R Z907 u20 20),Z4731,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),(R Z6018 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R (R Z6747 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z7738,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R (R Z5223 u15 15) u79 79),Z1158,Z1158⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6290 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2785 u102 102),(R Z7188 u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨(R Z2186 u108 108),(R Z6451 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7439 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 Z583 44),Z4384,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1485 93),Z5746,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6592,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,(R Z7638 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z958 u20 20),(R Z4957 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6062,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R (R Z6781 u68 68) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R Z7775 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3823,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z5245 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1982 39),(R Z6330 u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2839 u103 103),(R Z7247 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z498,Z4182,Z498,Z498⟩,⟨Z1406,Z5514,Z1406,Z1406⟩,⟨Z2233,(R Z6484 u88 88),Z2233,Z2233⟩,⟨(R u124 Z3079 124),(R Z7466 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z671,(R Z4518 u102 102),Z671,Z671⟩,⟨(R u29 Z1501 29),Z5855,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6658,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3324,(R Z7663 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5058 u15 15) u79 79),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1736,(R Z6122 u88 88),Z1736,Z1736⟩,⟨Z2574,(R (R Z6818 u68 68) u88 88),Z2574,Z2574⟩,⟨Z3575,(R Z7816 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,Z7844,(R u1 Z8 1)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z5063 u15 15) u79 79),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R Z1760 u102 102),Z6138,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z6824 u68 68) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z3832,Z218,Z218⟩,⟨(R u56 Z1216 56),(R (R Z5251 u15 15) u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1994 39),(R Z6344 u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 Z2847 56),(R Z7296 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z503,(R (R Z4196 u15 15) u79 79),Z503,Z503⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨(R Z2238 u108 108),(R (R Z6492 u64 64) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z7478 u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z694,Z4534,Z694,Z694⟩,⟨(R u29 Z1506 29),Z5935,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6668,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3331,(R Z7675 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,Z5132,Z1107,Z1107⟩,⟨Z1819,Z6200,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R Z6850 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3877,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1316,(R (R Z5275 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z7345,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z542,(R (R Z4226 u15 15) u79 79),Z542,Z542⟩,⟨(R u124 Z1446 124),Z5603,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6532 u64 64),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7506 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4604 u102 102),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1554 29),(R Z5992 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z6698 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3410,Z7718,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),(R (R Z5209 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z1836 44),(R Z6248 u88 88),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,(R Z6937 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z4078,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1354,(R (R Z5312 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨(R u124 Z2986 124),(R Z7417 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z570,Z4327,Z570,Z570⟩,⟨(R u29 Z1470 29),Z5688,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R Z6567 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3233 u64 64),Z7543,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4923 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1623,(R (R Z6026 u64 64) u68 68),Z1623,Z1623⟩,⟨(R u113 Z2514 113),(R Z6758 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R Z7747 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1171,(R (R Z5229 u15 15) u79 79),Z1171,Z1171⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6302 u80 80) u88 88),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7196 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z476,Z4130,Z476,Z476⟩,⟨Z1382,Z5471,Z1382,Z1382⟩,⟨(R u44 Z2192 44),(R Z6460 u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3030 124),(R Z7447 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4422,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5777,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z6600 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3297 124),(R Z7644 u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u84 Z969 84),Z4986,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6082,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6787 u68 68) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,Z7789,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R Z7848 u64 64),(R u1 Z16 1)⟩,⟨Z1065,(R (R Z5068 u15 15) u79 79),Z1065,Z1065⟩,⟨Z1765,Z6156,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6831 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1266 29),(R (R Z5257 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2001 39),Z6350,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2856 56),(R Z7303 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z508,(R (R Z4203 u15 15) u79 79),Z508,Z508⟩,⟨Z1416,Z5545,Z1416,Z1416⟩,⟨(R u44 Z2243 44),Z6500,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3096 124),(R (R Z7482 u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z717,Z4551,Z717,Z717⟩,⟨(R u29 Z1510 29),(R Z5962 u68 68),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u44 Z2442 44),Z6676,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3351,(R (R Z7681 u64 64) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,(R Z5148 u102 102),Z1116,Z1116⟩,⟨(R u44 Z1823 44),Z6214,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2662 124),(R (R Z6855 u64 64) u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1325,(R (R (R Z5280 u15 15) u79 79) u102 102),Z1325,Z1325⟩,⟨(R u109 Z2115 109),(R Z6400 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2964,(R Z7376 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z554,(R (R Z4234 u15 15) u79 79),Z554,Z554⟩,⟨(R u84 Z1450 84),Z5616,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z6540,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),(R Z7510 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4651,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z6000 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),(R Z6708 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3427,(R Z7726 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3730,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1148,(R (R (R Z5213 u15 15) u79 79) u102 102),Z1148,Z1148⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨Z2754,Z7029,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2172,Z6440,Z2172,Z2172⟩,⟨Z2990,(R (R Z7428 u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u44 Z575 44),Z4346,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1474 29),(R Z5718 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6578,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,Z7559,Z3242,Z3242⟩⟩,⟨⟨Z928,(R (R Z4927 u15 15) u79 79),Z928,Z928⟩,⟨(R Z1630 u64 64),Z6034,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2518 113),(R Z6768 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7761,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,(R (R Z5235 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1940,(R Z6310 u80 80),Z1940,Z1940⟩,⟨Z2828,(R Z7200 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z488,Z4147,Z488,Z488⟩,⟨Z1386,(R Z5479 u102 102),Z1386,Z1386⟩,⟨Z2203,(R Z6472 u88 88),Z2203,Z2203⟩,⟨(R u124 Z3034 124),(R Z7455 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4442,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1494 93),(R Z5805 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6612,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3306,(R (R Z7651 u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z979,Z5007,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3547,Z7804,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z5093 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z6840 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z265,Z3857,Z265,Z265⟩,⟨(R u93 Z1292 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6366,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7312,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4210 u15 15) u79 79),Z512,Z512⟩,⟨(R (R Z1437 u20 20) u60 60),Z5575,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2249 44),Z6514,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7487 u64 64) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4570,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5976 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2469,Z6682,Z2469,Z2469⟩,⟨Z3357,(R (R Z7687 u64 64) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R Z5158 u102 102),Z1121,Z1121⟩,⟨Z1828,Z6228,Z1828,Z1828⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6869 u68 68),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u72 Z329 72),Z3885,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1332,(R (R Z5293 u15 15) u79 79),Z1332,Z1332⟩,⟨Z2133,Z6410,Z2133,Z2133⟩,⟨(R u124 Z2973 124),(R Z7394 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4247 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5633,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7522,Z3195,Z3195⟩⟩,⟨⟨Z883,Z4671,Z883,Z883⟩,⟨(R u93 Z1583 93),(R Z6012 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),(R Z6722 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,Z7735,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,(R (R Z5220 u15 15) u79 79),Z1153,Z1153⟩,⟨(R Z1867 u68 68),Z6278,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2782 u120 120),(R Z7136 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z5441,Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R Z6446 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R (R Z7432 u80 80) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z580 44),Z4378,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1481 29),Z5733,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2330 45),Z6586,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3259,(R Z7611 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z953,(R (R Z4932 u15 15) u79 79),Z953,Z953⟩,⟨(R (R Z1653 u80 80) u88 88),Z6050,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z6775 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,(R Z7767 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3797,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1196 u88 88),(R (R Z5240 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,(R Z6318 u80 80),Z1947,Z1947⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7227 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z495,Z4162,Z495,Z495⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨Z2230,(R Z6478 u88 88),Z2230,Z2230⟩,⟨Z3042,(R Z7462 u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4470,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5816 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z6620,Z2382,Z2382⟩,⟨Z3318,(R (R Z7659 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1019 84),Z5036,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1729,Z6106,Z1729,Z1729⟩,⟨(R u113 Z2556 113),(R Z6798 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3569,(R Z7811 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5117,Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z6190,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6845 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3873,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1309,(R (R (R Z5268 u15 15) u79 79) u102 102),Z1309,Z1309⟩,⟨(R u56 Z2044 56),Z6382,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2921 113),(R Z7340 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4215 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u84 Z1441 84),Z5588,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2257 44),Z6520,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7501 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z793,Z4587,Z793,Z793⟩,⟨(R u93 Z1534 93),(R (R Z5984 u68 68) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6690,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3370,Z7706,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5173,Z1140,Z1140⟩,⟨(R u44 Z1832 44),Z6240,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2713 113),(R Z6876 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R Z4055 u15 15) u79 79),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1348,(R (R Z5301 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2144,Z6418,Z2144,Z2144⟩,⟨Z2979,(R Z7403 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z565,Z4316,Z565,Z565⟩,⟨(R u124 Z1458 124),Z5658,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z6560,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,(R Z7538 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z908,(R (R Z4904 u15 15) u79 79),Z908,Z908⟩,⟨Z1606,(R Z6020 u68 68),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6748 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3470,Z7739,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R Z5224 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6292 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z7190 u80 80) u88 88),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z465,Z4119,Z465,Z465⟩,⟨Z1375,Z5459,Z1375,Z1375⟩,⟨Z2187,(R Z6452 u88 88),Z2187,Z2187⟩,⟨(R Z3024 u60 60),(R Z7441 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4388 u102 102),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1486 93),(R Z5754 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6594,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3291 124),(R Z7640 u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4961,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6066,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z6782 u68 68) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3530,Z7782,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3826,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1200,(R (R Z5246 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u39 Z1983 39),(R Z6334 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2841 56),(R Z7264 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z499,Z4183,Z499,Z499⟩,⟨Z1407,Z5515,Z1407,Z1407⟩,⟨Z2234,(R Z6486 u88 88),Z2234,Z2234⟩,⟨(R u124 Z3080 124),(R (R Z7467 u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z682,(R Z4519 u102 102),Z682,Z682⟩,⟨(R u29 Z1502 29),Z5856,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6660,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3325,(R Z7665 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5059 u15 15) u79 79),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1752,Z6126,Z1752,Z1752⟩,⟨Z2575,(R (R Z6819 u68 68) u88 88),Z2575,Z2575⟩,⟨Z3579,Z7833,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33760 ok33760)
