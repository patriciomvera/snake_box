import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s43196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 891787497707978760) (lf 57349)) (node (lf 10604478608) (lf 900827139401121836) (lf 10604478608) (lf 10604478608)) (node (lf 97926681115943860034904130) (lf 136353804124246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1130481580922486792) (lf 7047258181) (lf 7047258181))) (node (node (lf 1188989885118226438) (lf 3522881) (lf 972858889278619668) (lf 1188989885118226438)) (node (lf 59926403915789) (lf 139651063988320) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153092) (lf 6715398556030482104350) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389501029) (lf 1130504671069667342) (lf 8389501029) (lf 8389501029))) (node (node (lf 43432789811215) (lf 3342711) (lf 1071975465952673860) (lf 43432789811215)) (node (lf 103916265447573) (lf 1116971880747565072) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 109962437705800) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205973) (lf 114360216150052) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136348821) (lf 13691805772) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 11677581358) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 9371846805035894243374) (lf 1728715) (lf 1728715)) (node (lf 16712130777) (lf 1130522267014070342) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597575) (lf 3277077) (lf 8707754990291166740488) (lf 1597575)) (node (lf 10773348923200854310916) (lf 954870335063883822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044231) (lf 711654511353249820) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 138002669043720) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3457357) (lf 972891879727890468) (lf 1006739467)) (node (lf 7449468943) (lf 9664462864) (lf 7449468943) (lf 7449468943)) (node (lf 61028197556239) (lf 864777995108745246) (lf 61028197556239) (lf 61028197556239)) (node (lf 8523735143) (lf 1130485979774369812) (lf 8523735143) (lf 8523735143))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 1071975472529522776) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 139648446742556) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 1117009267095699540) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260759) (lf 108862053597222) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777044238822162438) (lf 1597564) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 12080611380) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1116991671688233012) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 138004548681836) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 936830095748923404) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745161) (lf 7379481341585722294300) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365787996358) (lf 1130481581190922252) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 42333143965709) (lf 3391835) (lf 130855843250214) (lf 42333143965709)) (node (lf 4362444817) (lf 711647914283483152) (lf 4362444817) (lf 4362444817)) (node (lf 14430150867) (lf 810742502201393196) (lf 14430150867) (lf 14430150867)) (node (lf 7449976937) (lf 1130534358286712852) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697059465) (lf 783715955024183312) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 11544100908) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 7822320301741961707564) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421687) (lf 138001057873976) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269787) (lf 107212853706780) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1144024264971239496) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 1130533264412213352) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 936838891976294414) (lf 4764852231)) (node (lf 1044936279962452104) (lf 1144026468625399884) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874766045320) (lf 963856087936253980) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1117020815994978472) (lf 1130522263121756172) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 95118293082253) (lf 3178857) (lf 9003074058645175894072) (lf 95118293082253)) (node (lf 29140480991253) (lf 7895990169053459496976) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 95668786921518) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1044920335768289302) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 100067101294636) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354006204616) (lf 810743598760230958) (lf 136354006204616) (lf 136354006204616)) (node (lf 66528440295513) (lf 16846028868) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 103914386137229) (lf 98967322124340) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 13690994764) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1117009264142909524) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1130537662861443182) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 7305739390291907379208) (lf 155655)) (node (lf 12886179984) (lf 107213927071788) (lf 12886179984) (lf 12886179984)) (node (lf 97926681115943859833552900) (lf 1015904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1130485978969063432) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3227973) (lf 9076861015148939018260) (lf 110512261111943)) (node (lf 130304812884133) (lf 86871082516496) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 7895990176750040891422) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1130512367651176462) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789794823) (lf 3219847) (lf 972891882009591878) (lf 43432789794823)) (node (lf 103915996881045) (lf 94568469331996) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 1117002670025932872) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117027414004498644) (lf 1130531060825522212) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954862087519248530) (lf 14228414548) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564827) (lf 136351119769646) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 7896161322331974303790) (lf 1663131) (lf 1663131)) (node (lf 136905775325369) (lf 1130533262130511942) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1335443) (lf 3277079) (lf 1062963870396416008) (lf 1335443)) (node (lf 95119098552453) (lf 1144021519413788718) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 810740302372831260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130522262853320712) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3457359) (lf 1098992669294493732) (lf 11476770955)) (node (lf 104465350082702) (lf 6346382602065745772560) (lf 104465350082702) (lf 104465350082702)) (node (lf 12322848423038629232654) (lf 963857187447881758) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449731119) (lf 85222083821588) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206245908614) (lf 117660831105059) (lf 1071984268622545000) (lf 783713206245908614)) (node (lf 65425170161703) (lf 98966650126366) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 117659019477078) (lf 122609976533143) (lf 122609976533143)) (node (lf 113039213253971786519593014) (lf 118757658394662) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 118208171532435) (lf 92369916755996) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 112162400469046) (lf 8389107757) (lf 8389107757)) (node (lf 121510263619740) (lf 7527172402059630149686) (lf 121510263619740) (lf 121510263619740)) (node (lf 1007723) (lf 135253890130038) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 936849886958518284) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 918844288233209928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 7084369465202851627036) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 738675560435449868) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 3375457) (lf 1108015258624950310) (lf 42334217805837)) (node (lf 1369129474180087824) (lf 954855489643642896) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 14430134419) (lf 94569274916908) (lf 14430134419) (lf 14430134419)) (node (lf 202317522370664) (lf 1130493676490096662) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14026940557) (lf 107212048023568) (lf 14026940557) (lf 14026940557)) (node (lf 66524816023605) (lf 12886278208) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 918828890305691692) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310192311) (lf 138002669436984) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 878307491057238046) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 139650862661696) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 954875279510765644) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114783967) (lf 1130537662458789992) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 972855590743736334) (lf 9597689991)) (node (lf 11745468587) (lf 13087014990) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 9371900838335818137628) (lf 5167996939) (lf 5167996939)) (node (lf 109412288176133265261412394) (lf 1130533258238197772) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093893) (lf 3342697) (lf 1044943972181000260) (lf 112710479093893)) (node (lf 64325255864341) (lf 7822230214356251344912) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 954862088324022324) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415253) (lf 1130534358420930582) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801122323) (lf 13087653934) (lf 46732801122323) (lf 46732801122323)) (node (lf 1116998273120780468) (lf 11543363628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778323) (lf 7896026214343152943150) (lf 778323) (lf 778323)) (node (lf 66528306077753) (lf 138004279394372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 109964250382408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581245) (lf 14227767374) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 85221547401228) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 1130538762775740532) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 891787497708224520) (lf 1106053)) (node (lf 417827) (lf 107213927448620) (lf 417827) (lf 417827)) (node (lf 56630687948871) (lf 17046683772) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304034852) (lf 137997836402696) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 110512261177481) (lf 3162439) (lf 114359275929622) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 98965710602256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472298815690) (lf 7896017198347805163550) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307833233580) (lf 1044920335231418382) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81605370723245044590043142) (lf 3441021) (lf 1098992671576195142) (lf 81605370723245044590043142)) (node (lf 9002857885867424759972) (lf 105563585773596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 112161461108812) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 1130534359360454692) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 786499) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 105565196386356) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 9372062977818008420398) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238745) (lf 1130537660177088582) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 872488965) (lf 3440925) (lf 8560262102494514708488) (lf 872488965)) (node (lf 125905424130181) (lf 107214464319540) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259987013) (lf 1116985077034582044) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1130533257969762312) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 108856349327398) (lf 7453250302387237781643)) (node (lf 130854635823246) (lf 702640715028725776) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027423944) (lf 9150539910550412492830) (lf 14027423944) (lf 14027423944)) (node (lf 140203773485231) (lf 114359612375060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140973581) (lf 9664225296) (lf 1099008065410072684) (lf 1140973581)) (node (lf 135801968418967) (lf 112160789856286) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 7084333445201925619756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538359) (lf 129752774836262) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782210711) (lf 878297595318222876) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 12214599734) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 9371846809433940754486) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 1062968269717995608) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 738671712145571973) (lf 3211559) (lf 1062963870664851468) (lf 738671712145571973)) (node (lf 128105521160357) (lf 1144024269602144328) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311039013001) (lf 864776898684125212) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835899561) (lf 828747552983023628) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321394720907) (lf 3490145) (lf 936857586492817464) (lf 86321394720907)) (node (lf 12148170899) (lf 6715389541134645952528) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 810743601713020974) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 85222218039318) (lf 7986896979) (lf 7986896979))) (node (node (lf 1543675923) (lf 107212048400400) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058732695606) (lf 14228455508) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 119311441764553) (lf 9371900847131911159852) (lf 119311441764553) (lf 119311441764553)) (node (lf 9372063017957968232630) (lf 1062950677531951160) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 51129237020685) (lf 89620801650718) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575583) (lf 117661166649416) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 117654187327566) (lf 843877) (lf 843877)) (node (lf 17114800321) (lf 1130534364192292972) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 13355835527) (lf 3309881) (lf 972891878251495438) (lf 13355835527)) (node (lf 15772016811) (lf 963886881576763476) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 783718704742776862) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1130537656284774412) (lf 16040943819) (lf 16040943819))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 1107994367903711300) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 7822284257551779889168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 900819992307105846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306044981) (lf 90170355662884) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10182981059645553156114) (lf 12214255651) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 516157) (lf 136350985551916) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9371765740242601426990) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 138004682096708) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14966579351) (lf 11275624544) (lf 14966579351) (lf 14966579351)) (node (lf 581699) (lf 1015886) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 129752774959212) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 936826796945555464) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1062924286098440200) (lf 1597573)) (node (lf 1351717) (lf 900815587818102830) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 6715326497336932417564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 137997836648456) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3293511) (lf 114360215453732) (lf 900812293645844612)) (node (lf 1433647) (lf 112159850332176) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 7527091324072197799966) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307430383788) (lf 1071941932995690510) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 96216999387271) (lf 3359103) (lf 9076770970644182138950) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 117658213859356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 11275075662) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511255) (lf 1130538757407031332) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650327047) (lf 16644595832) (lf 30238650327047) (lf 30238650327047)) (node (lf 9224227824150015983770) (lf 116560312827956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 900818887963639860) (lf 8389369941) (lf 8389369941)) (node (lf 16712016057) (lf 138003206504536) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 9076770936559321677832) (lf 1409392645)) (node (lf 125906229436549) (lf 1116999922186387510) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 7527046286976412385308) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1130537656016338952) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 3178841) (lf 972886377069330470) (lf 24740957888523)) (node (lf 385069) (lf 7379409277394614468624) (lf 385069) (lf 385069)) (node (lf 14027391120) (lf 963857189998084126) (lf 14027391120) (lf 14027391120)) (node (lf 131407344877742) (lf 1130531059751780372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724190736521) (lf 92369916657680) (lf 9076861052532334362712) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 10603986974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 7379517379178834346028) (lf 1777753) (lf 1777753)) (node (lf 136905775440087) (lf 138005084799014) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 963870386419851410) (lf 918841536836894748) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 109964048269376) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 954868679756595264) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 1130537661385048152) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 9076861010750892507148) (lf 2617319431)) (node (lf 127555698237604) (lf 112161125564492) (lf 127555698237604) (lf 127555698237604)) (node (lf 972891882211819656) (lf 9150503880653881835548) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117020816129425576) (lf 1130512367516958732) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112710479093899) (lf 3195235) (lf 1062963873617641528) (lf 112710479093899)) (node (lf 16308920467) (lf 7084333429808762830864) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 95668786544686) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 114359612391446) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 10603749406) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719529) (lf 1376380) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311374647496) (lf 1144008871808827436) (lf 119311374647496) (lf 119311374647496)) (node (lf 2039929) (lf 1130538758749208632) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 94569275613228) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 139646433460302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2080960) (lf 1108015261108060268) (lf 2080960) (lf 2080960)))) (node (node (node (lf 1188959098322862084) (lf 3350935) (lf 1098992667818098702) (lf 1188959098322862084)) (node (lf 4094009381) (lf 117660831187030) (lf 4094009381) (lf 4094009381)) (node (lf 59928551710789) (lf 92369580949534) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501035) (lf 1130485979371716622) (lf 8389501035) (lf 8389501035))) (node (node (lf 7527046286980976582788) (lf 3211639) (lf 130855843250244) (lf 7527046286980976582788)) (node (lf 99517816152213) (lf 900799098633388048) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 100066833432630) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 137999715696676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558540946620442) (lf 100067235512366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 900815588220796974) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 138005219033156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12953313437) (lf 13087604860) (lf 12953313437) (lf 12953313437)) (node (lf 1663171) (lf 136353669906516) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 135250333098102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 675614713446580232) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 114358336405512) (lf 90117)) (node (lf 12886196380) (lf 918828892922937388) (lf 12886196380) (lf 12886196380)) (node (lf 97926090784102505085681668) (lf 14362312790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 698139315229851656) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188989885118226436) (lf 3547567) (lf 7969885233938512265236) (lf 1188989885118226436)) (node (lf 95119232770189) (lf 136352529088632) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052438445024641036) (lf 7379481342685233922078) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389501005) (lf 85221681168398) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863553039) (lf 3424633) (lf 1098997064119550020) (lf 43433863553039)) (node (lf 101716973625493) (lf 1143993478646038544) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 954873083440300104) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205941) (lf 972867689868099620) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136283269) (lf 639011) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 116559910174766) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 918829989817319470) (lf 2056403) (lf 2056403)) (node (lf 16712130745) (lf 1044943975603830854) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1204363) (lf 3326229) (lf 9002902895471056437256) (lf 1204363)) (node (lf 10773348927598900822020) (lf 107214061436974) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575462789314) (lf 9371657643955939688476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 972852292208517128) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3490125) (lf 1044949473765949476) (lf 5033287691)) (node (lf 61026049777679) (lf 136349106503696) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 7896125284738862252062) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 1130493676355878932) (lf 7449927759) (lf 7449927759))) (node (node (lf 711647915559436422) (lf 3539327) (lf 1098997070293794904) (lf 711647915559436422)) (node (lf 30239992635415) (lf 11275583518) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 116559507849300) (lf 135804250415255) (lf 135804250415255)) (node (lf 65428660084791) (lf 138001997414438) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10256777044239291965446) (lf 17046683683) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 139650057355316) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 98964368785460) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 130855843618926) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 936831195260567564) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 963877535526600768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013063) (lf 6715425576528734748700) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 698139315498287116) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 3440987) (lf 134154378182694) (lf 42334217707533)) (node (lf 532525) (lf 774711504548495376) (lf 532525) (lf 532525)) (node (lf 16309199059) (lf 819749701456150572) (lf 16309199059) (lf 16309199059)) (node (lf 909421) (lf 1098963531162615828) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 878297594512916496) (lf 14026940559) (lf 14026940559)) (node (lf 35737953558581) (lf 11678318638) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 7822338316140471222316) (lf 66526963769431) (lf 66526963769431)) (node (lf 135805995245751) (lf 891813891691561016) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 237595) (lf 774708756708950046) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 12885688384) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 7896161336625625464904) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544365527102) (lf 1071984265065775208) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617434119) (lf 3522869) (lf 114358739058702) (lf 2617434119)) (node (lf 1400875) (lf 116561319460942) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 85770229104668) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1044920335097200652) (lf 1925227) (lf 1925227))) (node (node (lf 112710479126669) (lf 3211625) (lf 9076861034940148318264) (lf 112710479126669)) (node (lf 64324987412501) (lf 783705508321542160) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 1144009974139043886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867123) (lf 1130531059885998102) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 136901614280873) (lf 105564659515436) (lf 136901614280873) (lf 136901614280873)) (node (lf 778333) (lf 7379517380278345973806) (lf 778333) (lf 778333)) (node (lf 66528440295481) (lf 118757658394692) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8117414155484147122316) (lf 100066833752118) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 136353133035596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1144030862041382996) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 1108016360619688046) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 936849886690082824) (lf 548871)) (node (lf 303139) (lf 954870334929666092) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 17046683744) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 738675560167014408) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454789) (lf 3260741) (lf 936838892513165334) (lf 92918464454789)) (node (lf 130303739076749) (lf 11275468816) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 783713204902936606) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 114359612325902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863667727) (lf 3375485) (lf 1044949476047650886) (lf 43433863667727)) (node (lf 134702859460773) (lf 95667980976156) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 109962438082632) (lf 52232641372183) (lf 52232641372183)) (node (lf 1117027414004498612) (lf 1062939682415673380) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 954862087049461892) (lf 14228676692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 11677958190) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 954858786836348974) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712114409) (lf 1071965573368102982) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1597587) (lf 3326231) (lf 1071971069651173384) (lf 1597587)) (node (lf 125905692598437) (lf 878307492533633076) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 900812294920405020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1044920334828765192) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3293523) (lf 1107999868549251108) (lf 13624254603)) (node (lf 130854635823274) (lf 6641530507245635469328) (lf 130854635823274) (lf 130854635823274)) (node (lf 12322920488879339945998) (lf 1116979577060179998) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438324303) (lf 137998641954836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783713206178758790) (lf 139651063988259) (lf 1099005866386817128) (lf 783713206178758790)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 11275305056) (lf 135804116066455) (lf 135804116066455)) (node (lf 113038991888536552793096246) (lf 138003205521446) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145171) (lf 107213659275292) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107741) (lf 12214452278) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 900819986267308086) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 138005219770486) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 114358605086732) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 954873085252239432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125705) (lf 7379517370382741323804) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915945) (lf 1130493675819008012) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 891813885987291192) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 92368641196048) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 954857690277511212) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 85222217793558) (lf 1990771) (lf 1990771))) (node (node (lf 14026940553) (lf 954870333050617872) (lf 14026940553) (lf 14026940553)) (node (lf 1405158271937331252) (lf 13423149128) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526426865737) (lf 963864884029276204) (lf 66526426865737) (lf 66526426865737)) (node (lf 135805189939383) (lf 972878684984377400) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 89620801503262) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 112163608428616) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818524) (lf 112158508318796) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114718431) (lf 1108013062084804712) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 1071934784022282254) (lf 10134560903)) (node (lf 11611234443) (lf 136352529055822) (lf 11611234443) (lf 11611234443)) (node (lf 5302214667) (lf 963856090486456348) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 1071941932861472780) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3391851) (lf 1062958370958917700) (lf 112711552835717)) (node (lf 64324987297813) (lf 810727106085814288) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 98967321575476) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415221) (lf 1130537656955863062) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465157) (lf 12080021539) (lf 29139004465157) (lf 29139004465157)) (node (lf 1116994424628740264) (lf 116559775957036) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778315) (lf 819750796135940142) (lf 778315) (lf 778315)) (node (lf 66528305946681) (lf 129752774836292) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10551960982613777399822) (lf 112163273637964) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581241) (lf 14362001486) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 137998775836694) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 630578719186059272) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 114358336651272) (lf 1138821)) (node (lf 1351843) (lf 878300895061114926) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 6346391615862070296604) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 828747552714588168) (lf 15906709733) (lf 15906709733))) (node (node (lf 756683911430455428) (lf 3211591) (lf 972859988790247446) (lf 756683911430455428)) (node (lf 1062952877763674252) (lf 100065222246416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990906280989769868) (lf 9150395795362336374814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1067481769849749676) (lf 1130531059349127182) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87420906365067) (lf 3473789) (lf 1107999870830952518) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 112160655638556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1117004869049188428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027413064843444) (lf 1098968479434702884) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 30238650327059) (lf 1597536) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 109963242962996) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 7379517383576880857140) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 1107994370387132486) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 8707836055084459556872) (lf 1409359877)) (node (lf 99517413499013) (lf 900827140072210486) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 92369446731804) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1071941932593037320) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3539285) (lf 13959200806) (lf 1155085)) (node (lf 1071961176664260750) (lf 6346391609265000529936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912656949392) (lf 954849990743326750) (lf 114912656949392) (lf 114912656949392)) (node (lf 140203773452463) (lf 138002669142036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140973577) (lf 13087408144) (lf 1108015264664830060) (lf 1140973577)) (node (lf 135802505322647) (lf 10603839518) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 7527082324569524437036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672231) (lf 138004547862566) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782145159) (lf 878300893853155356) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 136351656640566) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 100063880265782) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675347516) (lf 1130533263338471512) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1105927) (lf 3227943) (lf 1071971069919608844) (lf 1105927)) (node (lf 128104447385737) (lf 112163272900684) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 7822320292945868685340) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 85221546950668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743115) (lf 3514795) (lf 7969885253729721565240) (lf 95117487743115)) (node (lf 16308936883) (lf 7084324422609508073488) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 819750800967778350) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 137998776172566) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 10940022812) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719541) (lf 14362673238) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762043093) (lf 1116987273641721900) (lf 136903762043093) (lf 136903762043093)) (node (lf 9150697582724241866934) (lf 1071957876786708536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164980977407000588) (lf 89620801880094) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 13422559304) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 117656066375758) (lf 942181) (lf 942181)) (node (lf 2081016) (lf 1099008061853302892) (lf 2081016) (lf 2081016)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 1044949472289554446) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 116561319559252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 900812295054622750) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1107970729880502284) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 3277173) (lf 118761215164484) (lf 7527046280383705464964)) (node (lf 93091568025196665124454420) (lf 864770301614358544) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070630109332) (lf 954863187835650102) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528305913909) (lf 137999715450916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 12215148598) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499739) (lf 11543740460) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 7822284274044454305838) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 134150821412932) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014031999119) (lf 13087604832) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 17046683726) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 130852286586990) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 7969633025762309292040) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 936857583271591944) (lf 1138823)) (node (lf 55528894275589) (lf 900827139535339566) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 711654508266242076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 891797947497889800) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294115631238) (lf 3342663) (lf 936849888569131044) (lf 900812294115631238)) (node (lf 3154468903) (lf 9664315408) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472298815628) (lf 7896026205547059920926) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 1130534357884059662) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 3383707) (lf 9076861042636729712710) (lf 96217938927759)) (node (lf 1499191) (lf 10469769244) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 136350717116494) (lf 122610110881991) (lf 122610110881991)) (node (lf 69827109511223) (lf 138001057775654) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836371463) (lf 1015843) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575925) (lf 117659824472116) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 918833288352202804) (lf 6241820701) (lf 6241820701)) (node (lf 16711884985) (lf 127557308735592) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 9076861008551869251592) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 107214598537270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 7895981168451274506268) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1107970729612066824) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 3211609) (lf 1044943972181000230) (lf 42333143932939)) (node (lf 4362461201) (lf 711647911196475408) (lf 4362461201) (lf 4362461201)) (node (lf 114912656949392) (lf 1116979577328959518) (lf 114912656949392) (lf 114912656949392)) (node (lf 139654017663150) (lf 1062934734143586324) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9731956877) (lf 107213659176976) (lf 9076861061328427384936) (lf 9731956877)) (node (lf 1107986675685277846) (lf 136350046027806) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332287348821) (lf 819749698503360556) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775440055) (lf 135250333057062) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870385950048390) (lf 107212853329948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 112163071557696) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 954868682440998976) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 1108004265991782488) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 936830095883141134) (lf 4764803079)) (node (lf 127554691563656) (lf 112163273048140) (lf 127554691563656) (lf 127554691563656)) (node (lf 1044949476249747592) (lf 918820094212669468) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1049465172316979368) (lf 114359612309516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 3309923) (lf 1071971072872398904) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 7379481334988652527632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 954858789789138990) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 138002669158422) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 17047027838) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006221012) (lf 6715425586424339398702) (lf 136354006221012) (lf 136354006221012)) (node (lf 66528440393833) (lf 108862053597252) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312397) (lf 95668787241006) (lf 10537312397) (lf 10537312397)) (node (lf 12819226783) (lf 13690847308) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 9150548947436481200212) (lf 1892581) (lf 1892581)) (node (lf 17047683264) (lf 1108015258960576620) (lf 17047683264) (lf 17047683264)))) (node (node (node (lf 9740205138888510980100) (lf 3375425) (lf 1107999867072856078) (lf 9740205138888510980100)) (node (lf 3020201997) (lf 117660831416406) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 6715389548831227346974) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 738675560569667598) (lf 7315742797) (lf 7315742797))) (node (node (lf 1171471) (lf 3252619) (lf 134154378182724) (lf 1171471)) (node (lf 134702322573477) (lf 918813497142902800) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 1144014372185554998) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320661) (lf 891802896575283236) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 105564793733166) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 7822320302841473335342) (lf 1827019) (lf 1827019)) (node (lf 136905775554777) (lf 114362498113606) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12953313425) (lf 139649252352126) (lf 12953313425) (lf 12953313425)) (node (lf 1728707) (lf 14228095060) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 698134917183275016) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 7305586267904576503816) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 972852292208607240) (lf 155653)) (node (lf 105563720745104) (lf 918841537910636588) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926681079912863791333380) (lf 139652339056726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1130484879457419272) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454791) (lf 3178821) (lf 972891878654148628) (lf 92918464454791)) (node (lf 130303739125925) (lf 139651063988348) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 783713201815928862) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389500973) (lf 137998239301646) (lf 8389500973) (lf 8389500973))) (node (node (lf 25840603750411) (lf 3449251) (lf 1108004263508508740) (lf 25840603750411)) (node (lf 134702591025317) (lf 86871887822876) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 963880282695057480) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641074869) (lf 1130522264732368932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 810733704834072708) (lf 639043) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 117659421818926) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 963865983540903982) (lf 1728667) (lf 1728667)) (node (lf 136905775456473) (lf 1130531063107223622) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335435) (lf 3162391) (lf 972891877848842248) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 1116999921649516590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 774711505353801756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 972862740790706184) (lf 7986815079) (lf 7986815079))) (node (node (lf 80396297311661228071944203) (lf 3359055) (lf 1062963872275464228) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 9664692240) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 918821193724297246) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735119) (lf 137998641709076) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 13086867491) (lf 1108004269548552280) (lf 783705509597364358)) (node (lf 65424633258007) (lf 94568603549726) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1144030864859971668) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 13959913510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546408279781031942) (lf 17047249022) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8389107765) (lf 105565330604086) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 1144013269855338548) (lf 14832803997) (lf 14832803997)) (node (lf 1040507) (lf 138004682899566) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 7969669056758351577100) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 107215269625920) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035271) (lf 810733701276532764) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 1130484879725854732) (lf 8121032777) (lf 8121032777))) (node (node (lf 24740957888517) (lf 3473755) (lf 135253889826854) (lf 24740957888517)) (node (lf 368657) (lf 783718703803252752) (lf 368657) (lf 368657)) (node (lf 14295916691) (lf 900814494748966956) (lf 14295916691) (lf 14295916691)) (node (lf 909417) (lf 1130537656821645332) (lf 909417) (lf 909417))) (node (node (lf 9731940489) (lf 900827137522073616) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 12080971828) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 918828888426643500) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310323415) (lf 1130512370469748792) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 878296495940796446) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 136352327729216) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 954873078608461896) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 1130534363923857512) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 936849887092736014) (lf 4764917767)) (node (lf 3154485291) (lf 117653516173347) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 954848889352650780) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1130531059214909452) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3260777) (lf 114362497417284) (lf 112711552868493)) (node (lf 31339638464533) (lf 6715425569931664982032) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 819754099502661684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 1062934734277804054) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 29139004465171) (lf 11677319203) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184553) (lf 109962706092076) (lf 136902151184553) (lf 136902151184553)) (node (lf 761939) (lf 819750794927980590) (lf 761939) (lf 761939)) (node (lf 66528440164409) (lf 138003205521476) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1302559) (lf 107214598897718) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 13691224140) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 136347764326496) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1130538762373087342) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3457291) (lf 7969822176946659196936) (lf 155659)) (node (lf 319523) (lf 1116999921515298860) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 16644014200) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 1130493675550572552) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499205) (lf 3293509) (lf 9076536757075279380502) (lf 110510650499205)) (node (lf 846771849111306380) (lf 94567664025616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 7527082316872943042590) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 138002669092878) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 1062963874557165638) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 98966515908636) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1144024267790205000) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117027414004367540) (lf 1130533259848810532) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 139649654702126) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 9150548926545760272430) (lf 1810525) (lf 1810525)) (node (lf 16712114393) (lf 1130534361642156102) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 1098992667415445512) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 954870335466537012) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 92369446354972) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1130531058946473992) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3342675) (lf 9076861023945032040484) (lf 11476787339)) (node (lf 130853629149326) (lf 702640711941718032) (lf 130853629149326) (lf 130853629149326)) (node (lf 12322920488879339913230) (lf 86869740732446) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 61030076637231) (lf 891797948303196180) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1187857) (lf 9663963152) (lf 1108013065641574504) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 105563719991326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 136350717149304) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672243) (lf 127553751547942) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100615985488007) (lf 774708756574732316) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 116560447045686) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 7822320307239519846454) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 1044953871208480856) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 972854491232108556) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 963880284506996808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 819740899323330588) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 85221546704908) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 114361557876792) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 92368641425424) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 94569275293740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 137998775926806) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 107212048171024) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511308769138242404404) (lf 13691584588) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526963769417) (lf 94566322126892) (lf 66526963769417) (lf 66526963769417)) (node (lf 9372063017957968363734) (lf 1130522266074546232) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269899) (lf 107212987547678) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 13422411848) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818520) (lf 116556554731598) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114718399) (lf 1130538761970434152) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 936857583674245134) (lf 13355786375)) (node (lf 15772000427) (lf 13087244366) (lf 15772000427) (lf 15772000427)) (node (lf 99740291179273090748661770) (lf 1116978477817331740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1130534357749841932) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 3285391) (lf 1071965570347876420) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 7822239221555506102288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854716114) (lf 98967321804852) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727597867093) (lf 1107970730551590934) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780456) (lf 117659287601196) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 104576584825608356753915930) (lf 9150404811357684154414) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66527500640313) (lf 138004547862596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86441664369572064459407374) (lf 116561320149076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 786510) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 90170356359204) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 936825697433911304) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 972852292208853000) (lf 1204357)) (node (lf 1400995) (lf 900815587817930787) (lf 1400995) (lf 1400995)) (node (lf 56630151012359) (lf 6420178592157042720796) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443580645) (lf 1130504670667014152) (lf 16443580645) (lf 16443580645))) (node (node (lf 900799099506311300) (lf 3227975) (lf 972891878788366358) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 105562780467216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 810734802667208734) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307833036972) (lf 1062934733740933134) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 96216999387275) (lf 3506557) (lf 8560262136579375169606) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 10469621788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 112161461338188) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1130537657895387172) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371475) (lf 16643981347) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 7896026217641687826484) (lf 6510321693) (lf 6510321693)) (node (lf 136905641107641) (lf 1130538759688732742) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 8781623031379431981064) (lf 2483101701)) (node (lf 125906229502117) (lf 963877534855512118) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 1144006674798854172) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1130534357481406472) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559947) (lf 3359063) (lf 118753161936934) (lf 15944059559947)) (node (lf 4362461229) (lf 6420178585559972954128) (lf 4362461229) (lf 4362461229)) (node (lf 114912656949392) (lf 963857188119035934) (lf 114912656949392) (lf 114912656949392)) (node (lf 139654017663206) (lf 1130522263658627092) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1140957193) (lf 878287698908119056) (lf 1108016364176457838) (lf 1140957193)) (node (lf 855785096552530070) (lf 116558836432926) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9076798002144061472918) (lf 7822230229749414133804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672215) (lf 130852286480422) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 819742003734659206) (lf 878307490923020316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058205) (lf 12214829110) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 954863184882860086) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050675216444) (lf 1071975468972752984) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 1098992667683880972) (lf 1006706695)) (node (lf 128105521160329) (lf 954875284275494988) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 900805693824106524) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 137998105083916) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112709673787531) (lf 3539297) (lf 972891881070067768) (lf 112709673787531)) (node (lf 12282388627) (lf 774698309066784784) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 900815594260594734) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 891797948437413910) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974313) (lf 1376352) (lf 101717107974313) (lf 101717107974313)) (node (lf 136903762043081) (lf 94566322274348) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372063017957162926262) (lf 1130534360702631992) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020038606868) (lf 107212987924510) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 136352864600136) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 1144031961552699470) (lf 827427) (lf 827427)) (node (lf 17047683264) (lf 1130537662727225452) (lf 17047683264) (lf 17047683264)))) (node (node (node (lf 891795199122014343) (lf 3391803) (lf 1062963870799069198) (lf 891795199122014343)) (node (lf 1417261) (lf 116561319788628) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 92369580572702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1130538755796418572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980976582794) (lf 3309941) (lf 127557308317764) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 7527172381168909221904) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 100066833203254) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329300565) (lf 1130504672546062372) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10182981059645553156100) (lf 13087719478) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516147) (lf 139649520484396) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 864786794288775214) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 138005084799044) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140077751713934) (lf 136350717468792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 117661971955796) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 138005084799003) (lf 1990819) (lf 1990819)) (node (lf 3416479) (lf 936830095480487944) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 7969885227341442498568) (lf 1204359)) (node (lf 10773132750418740527108) (lf 918841538044854318) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023060679) (lf 711654509474201628) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1130512367248523272) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812294115631236) (lf 3293515) (lf 114360215699492) (lf 900812294115631236)) (node (lf 3154436111) (lf 116557896908816) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556295) (lf 819742000042917918) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523735147) (lf 1130537656418992142) (lf 8523735147) (lf 8523735147))) (node (node (lf 96217938911371) (lf 3408255) (lf 1044953874765250648) (lf 96217938911371)) (node (lf 31339772698647) (lf 136349911810076) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 11275305038) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440279095) (lf 10402431014) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 47832447049751) (lf 1335420) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 12080382004) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 954862083492184116) (lf 8389369933) (lf 8389369933)) (node (lf 136904835801273) (lf 138004280246376) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 936826797213990924) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1144021519950659638) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 774704906136551452) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1130538755527983112) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674763) (lf 3277145) (lf 118761215164454) (lf 42334217674763)) (node (lf 532527) (lf 7822131135164449013776) (lf 532527) (lf 532527)) (node (lf 5839167571) (lf 1144001175227432990) (lf 5839167571) (lf 5839167571)) (node (lf 139654017630382) (lf 1130533258775068692) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 114908697059469) (lf 774708755769425936) (lf 9076870070726705397868) (lf 114908697059469)) (node (lf 1107989974287310998) (lf 10604216350) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106603593) (lf 7822284272944942678060) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775308983) (lf 138005219033126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419851398) (lf 954870333855924252) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592287) (lf 12885540928) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 1144019866925105216) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544902529118) (lf 1130538760896692312) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 936831195394785294) (lf 1543626759)) (node (lf 1044936279962452104) (lf 1117004870861127756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296258696) (lf 9371864809538799108124) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150634525732254580904) (lf 138002669076492) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743109) (lf 3342691) (lf 1098992670636671032) (lf 95117487743109)) (node (lf 1482805) (lf 7527055287578597376016) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 963865989043896366) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 972862741730230294) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1376419) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 95669054717996) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117012018962530504) (lf 7527082325669036064814) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 66528440393817) (lf 138001997414468) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14832345237) (lf 107214062026798) (lf 14832345237) (lf 14832345237)) (node (lf 17114325167) (lf 116561923440716) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1117009263874277460) (lf 1925349) (lf 1925349)) (node (lf 2031808) (lf 1130538762238869612) (lf 2031808) (lf 2031808)))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 9076861011850404134926) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 1144031966183538774) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 774706002561171486) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 85221680922638) (lf 7315742765) (lf 7315742765))) (node (node (lf 43431850270727) (lf 3277175) (lf 135253889826884) (lf 43431850270727)) (node (lf 134702322573461) (lf 79173159338000) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232775721031) (lf 900825489865244736) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905641320629) (lf 1130512369127571492) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 109962840309806) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 900815589428756526) (lf 2056415) (lf 2056415)) (node (lf 136905775554745) (lf 138002669551686) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12953297041) (lf 783720904101576748) (lf 12953297041) (lf 12953297041)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1130480481410842632) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 7969669054559328321544) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 828737102790721544) (lf 90119)) (node (lf 12886196368) (lf 94568939372588) (lf 12886196368) (lf 12886196368)) (node (lf 97926681115941660810297348) (lf 16643981408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 698140414741495816) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499207) (lf 3195205) (lf 1098992668220751892) (lf 110510650499207)) (node (lf 130303739125901) (lf 85771570872336) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 7822203200455068467230) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 891797947900542990) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789794827) (lf 3187075) (lf 1108015258624950340) (lf 43432789794827)) (node (lf 134702591025301) (lf 11275567132) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 109962437853256) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705544077493) (lf 1044925283906158628) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954848892909928580) (lf 1597518) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564843) (lf 11677728814) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 95665833754670) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 1062958374113345606) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597579) (lf 3211543) (lf 1044949471886901256) (lf 1597579)) (node (lf 99517413531813) (lf 107214061666350) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 783718704608559132) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 972852294557827080) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3408207) (lf 1071971071530221604) (lf 9597722763)) (node (lf 131404458745999) (lf 139647641436176) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879339946054) (lf 9371864810638310735902) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523735087) (lf 1130504671472320532) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206245908618) (lf 116561319460899) (lf 1062977069367787624) (lf 783713206245908618)) (node (lf 34638307581975) (lf 95668115193886) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 1117010366607327318) (lf 135804116164759) (lf 135804116164759)) (node (lf 113039213253971786519593046) (lf 16846028838) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 100615985488019) (lf 878288799225069596) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 109963377180726) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 864791190456238134) (lf 14832738461) (lf 14832738461)) (node (lf 1007731) (lf 138005085552756) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 936838891842076684) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 1144021520621748288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912455614601) (lf 810733703155580956) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 698140415009931276) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42333143932933) (lf 3318163) (lf 1071975465952673830) (lf 42333143932933)) (node (lf 532497) (lf 900812294115098640) (lf 532497) (lf 532497)) (node (lf 16309215443) (lf 918828893258481708) (lf 16309215443) (lf 16309215443)) (node (lf 893033) (lf 1130538756333289492) (lf 893033) (lf 893033))) (node (node (lf 114908697043081) (lf 918841536031588368) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023607) (lf 12215189558) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332425) (lf 9150503889449974857772) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 114361558589496) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 878297595452440606) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 12885917760) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 109959485063240) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114783983) (lf 1099005862830047336) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 114358739304462) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 117660831105102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181279307) (lf 954848891231698972) (lf 7181279307) (lf 7181279307)) (node (lf 7315742795) (lf 1062934733606715404) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 3309929) (lf 972886377069330500) (lf 95118293049477)) (node (lf 64325255864357) (lf 7084360451406527102992) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 900818892795478068) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306159669) (lf 1071941933532561430) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46731190509587) (lf 11678277678) (lf 46731190509587) (lf 46731190509587)) (node (lf 864792845495992488) (lf 112161729380396) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761931) (lf 7822239238048180518958) (lf 761931) (lf 761931)) (node (lf 66528306077785) (lf 127553751547972) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10551960965571011592206) (lf 107215269986368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559225) (lf 139651667968076) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 85221278965768) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1108019659154571380) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 8560117987306438590472) (lf 77978150488493595035746308)) (node (lf 352291) (lf 94568939749420) (lf 352291) (lf 352291)) (node (lf 56630151028807) (lf 139654620758136) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 85221278269448) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 3342661) (lf 891795194289373206) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 95667175669776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629901) (lf 7822230222052832739358) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 1130522263255973902) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 1071971073811923014) (lf 81605370723237347941498886)) (node (lf 6936804533563976614036) (lf 100066027552796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 954875282463555660) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150688575524852891828) (lf 1071946881670430756) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087519248516) (lf 786467) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466523) (lf 100067638165556) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 963865986091106350) (lf 6510321749) (lf 6510321749)) (node (lf 16712114361) (lf 1098987171132375110) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1107999866670202888) (lf 1089541)) (node (lf 125906229469349) (lf 107214464090164) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964805) (lf 92369446502428) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 1062934733338279944) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3375445) (lf 114361557778470) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7822122127965194256400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724066449) (lf 1144001175227056158) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438094895) (lf 1130512368053829652) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9346855575561) (lf 10939924496) (lf 1071986467645800556) (lf 9346855575561)) (node (lf 135802102669463) (lf 109961766567966) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1144050656069271672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775538391) (lf 138004279394342) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118208171532423) (lf 878296495806578716) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 117659958689846) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 900819989354315830) (lf 6510338127) (lf 6510338127)) (node (lf 2056427) (lf 1130531064315183192) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 972891878117277708) (lf 11074183301)) (node (lf 101716168319113) (lf 109964250021960) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668971721) (lf 819740902410338332) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 137998104838156) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 972878680487919672) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 6420241635954756255760) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1144008874627416108) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 1130504671606538262) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 1116999919636250640) (lf 1204243) (lf 1204243)) (node (lf 1405189058262908980) (lf 1376334) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691900403601495457864) (lf 954857687324721196) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9372063017957968363702) (lf 1130531062167699512) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1286173) (lf 954870333990141982) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 116561655005256) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802136) (lf 1144030862041055310) (lf 193520556802136) (lf 193520556802136)) (node (lf 9408965512754617893054) (lf 1071986464089030764) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 7969885230639977381902) (lf 10134610055)) (node (lf 11745452171) (lf 139651063988302) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 774711505488019486) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1098963530625744908) (lf 15906726059) (lf 15906726059))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 1098987168514752580) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 819734305340571664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990910679573217428) (lf 1144013272673927220) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727597867061) (lf 1130538756467507222) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981046450943836164) (lf 13087703092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120764072) (lf 11543511084) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827037) (lf 819750798014988334) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 130852286480452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546511) (lf 117660831776854) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 16643981390) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 138003205521435) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 7969624018563054534664) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1044909887320522760) (lf 1335429)) (node (lf 1466531) (lf 900815593925050414) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 6641539521041959993372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 85221278515208) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454313395251101828) (lf 3260743) (lf 9076861016248450646038) (lf 7379454313395251101828)) (node (lf 1062952877763625100) (lf 109960827043856) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 9371756724247253647390) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1130533258372415502) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87420906365063) (lf 3539325) (lf 9002983994349209714758) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 116558702215196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 117659019165774) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440377431) (lf 1107975678689460260) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 47832446984211) (lf 16644333688) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056347) (lf 12080234548) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 864790090944610356) (lf 6241820749) (lf 6241820749)) (node (lf 16712016089) (lf 118761215713368) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 9002983960264349253640) (lf 4630585349)) (node (lf 125905692565637) (lf 1116992771199623222) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 6715389547731715719196) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1098963530357309448) (lf 16577798375) (lf 16577798375))) (node (node (lf 42332338626571) (lf 3424599) (lf 114362497417254) (lf 42332338626571)) (node (lf 3154485265) (lf 6641539514444890226704) (lf 3154485265) (lf 3154485265)) (node (lf 14027423888) (lf 9150548917749667250206) (lf 14027423888) (lf 14027423888)) (node (lf 1144045712696983726) (lf 1044920335634071572) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1224988445433233416) (lf 878288798419763216) (lf 1108019662711341172) (lf 1224988445433233416)) (node (lf 1107989974287311026) (lf 117658348077086) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9076798001593970114710) (lf 810742499248603180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672183) (lf 138004682096678) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963857191810515078) (lf 900827138327379996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 139650191573046) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1144014369366966326) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 1130534362850115672) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 1107999866938638348) (lf 1543577607)) (node (lf 101166412497032) (lf 963882483530252364) (lf 101166412497032) (lf 101166412497032)) (node (lf 1044953874766045382) (lf 7822338307344378200092) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020816129425608) (lf 891797947766325260) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293049483) (lf 3162467) (lf 1044949475108126776) (lf 95118293049483)) (node (lf 16308953267) (lf 6715398548333900709904) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 918829992770109486) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 1130512368188047382) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 16644374648) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 1116987273910353964) (lf 136903762026697) (lf 136903762026697)) (node (lf 9372058511608756486326) (lf 1130537659237564472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606860) (lf 1144021518340046878) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 13422788680) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 136347764326478) (lf 843843) (lf 843843)) (node (lf 17047683264) (lf 1108015258624950299) (lf 17047683264) (lf 17047683264)))) (node (node (node (lf 1122313) (lf 3473723) (lf 1071971070053826574) (lf 1122313)) (node (lf 3020251173) (lf 1144030866671910996) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 92369580720158) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 698139315632504846) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 3162487) (lf 129756331606084) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 900799095546380304) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854716052) (lf 1116992774421282870) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727329169461) (lf 90170355908644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 12886237248) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 98967723868206) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 9371810776238875213870) (lf 1810587) (lf 1810587)) (node (lf 16712130805) (lf 135250333057092) (lf 16712130805) (lf 16712130805))) (node (node (lf 10671595665) (lf 11275624572) (lf 10671595665) (lf 10671595665)) (node (lf 1630403) (lf 14227865684) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 138005219033115) (lf 1597603) (lf 1597603)) (node (lf 3449251) (lf 7969660047360073564168) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 8560181037701221892104) (lf 1335431)) (node (lf 10773348927599370608674) (lf 107214061289518) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 118210990497927) (lf 9150296715071022415900) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099008067021611172) (lf 114359612276744) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1138699) (lf 3391821) (lf 936857585150640164) (lf 1138699)) (node (lf 7449468967) (lf 117657408552976) (lf 7449468967) (lf 7449468967)) (node (lf 43435743043599) (lf 819742001921966110) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960527) (lf 1130538755930636302) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938911367) (lf 3473791) (lf 1062968273274765400) (lf 96217938911367)) (node (lf 65424767508519) (lf 10469998620) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 963886879764824148) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440148023) (lf 16844881958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777031044682629126) (lf 1015875) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 136351522422836) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 9150539922645040398388) (lf 6241755165) (lf 6241755165)) (node (lf 9187586568371679461560) (lf 129756331991148) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 7969633027961332547596) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 107215269249088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 6715398554930970476572) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 698136016963354636) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3359067) (lf 129756331606054) (lf 24740957921293)) (node (lf 385041) (lf 9150296708473952649232) (lf 385041) (lf 385041)) (node (lf 102158438002440724053245970) (lf 783720904437121068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144045712696983726) (lf 1071941933398343700) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9731956873) (lf 878296495001272336) (lf 9076897092324469669996) (lf 9731956873)) (node (lf 1107989974220161174) (lf 139648580960286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882133) (lf 864785694777147436) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310421719) (lf 101165472186424) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026205551422750854) (lf 1116999920441557020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 918844281589432392) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 1062977065811017832) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 7969669057857863204878) (lf 2617368583)) (node (lf 127555698237576) (lf 112163273277516) (lf 127555698237576) (lf 127555698237576)) (node (lf 8560262142083443769480) (lf 954848888547295260) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129196200) (lf 972862741059141644) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112709673787525) (lf 3457381) (lf 1107999869891428408) (lf 112709673787525)) (node (lf 64325255864371) (lf 783705505234534416) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 95668786692142) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 1130522263792844822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 1597608) (lf 14161436819) (lf 14161436819)) (node (lf 106115288703145) (lf 98967589650476) (lf 106115288703145) (lf 106115288703145)) (node (lf 136354006221000) (lf 9150395804158429397038) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440393785) (lf 13959913540) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14832345229) (lf 98967321215011) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 117661435084876) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 116556554829908) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1099009161364930670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989884648439812) (lf 3506497) (lf 936838892378947604) (lf 1188989884648439812)) (node (lf 7315234829) (lf 13087244384) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 774706005648179230) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 137998239055886) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603766799) (lf 3309943) (lf 1044953867785797700) (lf 25840603766799)) (node (lf 103916265447589) (lf 954842294161932304) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 918844286421270600) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 114360215437339) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670533) (lf 13690830883) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 112161863598126) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 9150485876150976970798) (lf 1826971) (lf 1826971)) (node (lf 16712130793) (lf 972886381565771846) (lf 16712130793) (lf 16712130793))) (node (node (lf 105563720745104) (lf 878297596391964716) (lf 105563720745104) (lf 105563720745104)) (node (lf 55530505150469) (lf 14362083414) (lf 55530505150469) (lf 55530505150469)) (node (lf 7852597349) (lf 698136016694919176) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 936838891573641224) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p43196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4abe314806304954ab6369877d0ea54aae1fb8422a55308340a8831d04964a9e0d08855254b23b441452a384aa115404d52a180e2109a18cc22d03060c5618c837d06294a7e0e287a50b620f2c3e0914703d14a762e1853091f3147c21141bd8bb21c9c46c890911f106e60de801d03711c4e109804d04751c360aa81848d331c4c2ef870c8d2b1a642ee8694a537189c3235299909e2244124810324c94a5e05380eea52b1b4c385529381864142947c3d5066944ae944928f22564472948c155036d4a3e94490d6a2571dac895528d82064a2e3549076850321e44744221841600ec1408220a5134a24891876921a94a263b6876721b94a1e0aa818aa50b41d43639072a50706041895281814e048293fc0a701e549f63d587d68eab1b4c38747518ea2179c3aa527b879e4702433c90510cd49e631d87c70e9d49de197852ea4eb029c0785273839a071c078527189861b7a937c0a7024549b610a826b005949ae9288080a4ab016c92a5269863e092a933c01f0bf14996319926387e2105a479c3f100ce1062424c84911da23ca930c2cf0731497e1c08393051942ee02c805b2175497635e880095d3497457586ed15d1497637786f315fd496e03e8845908a4966484880290bb23ec42e52578d7a238292ac3f1082e494e03e92519122241c400520b803a482a927c269055149367ab82e51d891b662fc87ad0db2162a486c6350cb11fd648687f52497232c2e44903873a0f8a3b8c9110ee21fde3fb8902a493164c3d8524787de1012922c9071121490e18f8cf0a483082c11047b38f461eca91fc06b012948f615486b8a4772a7c549819d151148e631a8656a4671eb491952378d7248d61348398a4671b542c5523185ca180c01f8222a45f180421d8646a45b0d3c427890710d503e60aa818681eb03d400980f8a457168c2495229838a0f1c08581eaa44f1e9438c87bca44b0ea434487b6a4472344469887ea443163c2a385c6a35f144c8d7883c831f070c2e484db03a906260c48015031d027610980490c3a0c14127824081370274008809a8fcb003c3f287e2a43f19c423a45278a4e162a90dc073243548762e587c323472464464400b801600048d1521b87ee14ac31f842aa4330f743e752178c0608828f3c3f723cd4856275855aa4271ae433582948fd7147c21447e190d621bc3f087eb11ee2394908c72b0ba6191a907c1ef241b06dc905c0230245478e005800123c5482616b8398a40f0fdc2228639085148161678336a25b07bc9018120a1bf44b486a90d70ec2437a896d205223a1d9489652058eda1d8c892486da3de21b2901c023036d480648388e0a3ff1fac45e854ea363071c8d851fd82aa06ea3e7c7ab0f9d47ee476886e884b0fdc21251f98982162a8fbc2fb06160e62431c26905190026004800110c523d6484881e8fdf1fbc47a51f59d363a642c551f3918e22328f8c1ef036a008c090486382e6218c2a751ef921221128f6c1ef024d10962908443084947ae22291e98c7247628f3c521088610a28f2c157073145660aa804f061a062a426c1ef22b11fce3f9884c90471fcc41140b1839a02c28f1c60123c3191c8d08406a347153c8d18406a3bf23b445e51dd815e048a6cfc2e91b3d46c62c5838303c520e68d88838a3b70fdc21251d987ee109a8ebc63d0555475617d861d0dae1c428e9c2290059474601181bea38b471441c51cf8d360aba8e6c4a923971fe441f47ff8ffe20e23d8c7a30f6145660918023036922a68ac88a8a393056c0da51c782aa06d28e2c91b1191470e0bf81790059470613482aea37f168c27751bd87ee10aa8ddd1b30b9522ee26084f491132224409c8fb1025229648d88a4911705cc445882191da2082431c8bb103d1ff63fe8862a373242444348b5923622d28dbc82f11951fe63fc88a88fff1ffc8dac8c90b9546ce8a788caa363246c48551af8fee22da8d6cb3f179207e459051ab911a231c42551a9875e45e28d3c65508c146962a791a3910e22ee48488baa343221c48488e2a33f07240e68122a33b1dd418f876ea3371bbc1d287b4a33319ac348519790c2241448851958c761ad28c9c2690555464631b86568cc3185438585e70cad197e32f85db0cc1463e2f385ed0d6946362ed85dd0d69462e3fd8914a31302cc8c3c67722f1461631d874ea307060c27b48ef8ff223ba8b4c3a722d1460648c890aa2ff453c8ba517d8f4a16ec35287bca2eb0e8c8ba517b842a085c1cc517984d20a4a8bbc84f120e22128aec7a322b945d63d185a10dde1ed2417c90f105d45ce11383b30519217e487885ea2e30fe41fd858aa2df14fc25e84e4a2db058c37084f0a2d701cc21351698b421a143db5167859e459613483b30731458e0e185a103a945868a7887c95732bdc0858ab8a2bf0b34196515d8b421ed28adc8430d7b241c42746bb8d76179435e412982024522093c127003604a2440c7fd1101235e3f088d70bb14566478891ea2af0f741e787d4a2ab05540165153898213c28a8c22d04b9453e487890ca2931e948a4514d90f6452e48d8838a29316f40e286a507961f0c0f591479242210646988409233246c48c514581660a4a655c3b3051d20d62d785b319551fee3fd8834a0a741443619052a28716bc2e55141838616541ce81d48b9f07142d983bd03d117362e785630b99) (q (ReplayFast.packedGroup 6 0x21e444d8418a61b04d4823813320c2029c3198059041a18dc096932f213a4d4c986935984924d5e14c8124a61b04d482383f110a221644848879110e226c2028407083211dc27c92df255a4c329aac4e121514d4e02c831b25624cca9a8d09f0fd6428484e8037269e221c484880300fe015c90d908aa69f00dc1f78135208e1014203847709b24b7c83f47eb87ee18dc22487eaa5bf012c096813325be418299ac1db009603c2356d0a3266a1ab29a6c72d0bf14d1e02d9314a66b17542e89349266a426402c9346a66b17542e8909f00b64cd431a9099214e4cbc03e8809118e215c9785335a13e016c9a4932f00fa4cd484c434b85ba0d2a99ac5d50ba22024463885704920a6499a534b8c1642729a4d0a50c0e427247fc879120123de48488d90bb121c646388fe8fdf1fbc4464825920e23da356d0a3104a1ab498d90a110e2020c4018909110e427401b83ef080e135c3c590a890e321c48559099041a0164318934781022024463885704924cfe14c8639266b0a7c99590a6a5d3083402c92698c6249a2935c66b0d25020e0408001010521c698d90a121320164040880310122424463888710ae21c4935909b0eab1d5484e526ba69249ac02c820d069e092c16e85d7269549ae309876b21524c64267909d0e470fbc01b84068d5b2094851909f07e2016c84c820d0c661ab4391926b0c6e1e1c84d931f21160204405880910f2231c44d885708324ccc12484f906360a6499592e9214d4cae33586b88e47016c99787850f3a01f4855909b10120c7c463885726651ab684f932f0c66083402d83f100fa4954401880b1012242443c88c711b2226c42b84192666092414c933521561c8c2ec86630d5a4caa99ac633041a092414c83f126694cf627c831b03754cd631b93230bda1b2c2ec86ad26694bb6976868ea673148c8fe53198da61c22412d0a3214a4c6498d90a121320164412909b01021e644018909110e4ce484e83ef006e101c20292eb09b21d54267847f215241fc8559047060e0cac025928721151d561f78754a6730164106880310122424463888710ae092c2eb8631215642743aac037080e4bac26c875521520c1c83f482580b24c6c85080811006202448488c7110e215c4129339063e4cfc8555339841a092c3188a378efe42aa412d34d2636428402c8081100624244438809118e215c9a38871104a422c51b831f215614ac99e4a3780b208341258a37069e18c416e934b2155209698d90a100b202044018909110e20244638857268e2004483882510e20c741a782dd26714d3698d90a100b202044018909110e20244638857268e21c4106831b04960d3c2eb863105ba42ac99f934b8eaa42729a3c0590eb21d94855934726930c6c18e933d0a56422a9a3c20d049609143168299214e4d163e386baa68709c41cc533d8c721d4c369933ca4b34964443534183c2063299fc779267b42a484e933b806e4baa99cc057214242741f78037080e10143aa84cf09b211fc855907f208e140c02581a1029e076c0c64755806e101c97584cf215218543aa531b8c720fdc2248426a6334294851909f26364c6299bd32d0ab54cd635c90a6a6670834319824aa6631f1c853531ba6364262996c4cf080e427298dc05b265e01f498d932ca65f00dc84e532da15618cc10683f11006202c404890910f2231c46c889b10ae106412582490e460a642ec86630cca4cae85393298c6a1ae298dc633041a016c3c2808110124c6c463831b10ae092a98dc63726354c7e106831d263d4c9e0f79060a63f092c98f884ea64b0a74124532387e20834319824b08320c6c27c8752a6430a64095531b8c6608341f88803101620244848879118e236444d88570832092427c829926361d4a935d09f2142016c855926b26294c7e483880101014c7644c930104914c6684f90990c660834850805b07e20204405880910f2231c44d8857262a10641258249215613e418d8299053e4c6298dc5ed0d961ae42ec8665214d4c6685387c725f54c5e0ed804b01f14c561f8862f09fe106294cc20d25314c4e18e876905d248b49575311900201fa987c25d16954c3685484e120fd4c2e21f803725a14c2643c889aa60f004400e930589d64c0e183818aa603231c42b52ff841a10c41f786470eb21b0485392ff10a22164484887911b2221c44d840508324b4c33d84f92156176431d87c70d961d3297fc20d04964b74124831b21560a6497cc63b0f8e4be493c52fd806e101297dc63b0eae4be62f686bea5ef147428c858aa5eb191c931924511c14bce19790aaa5e30a7c12452ef8d224bb62f68708a5d70fbc30584d7080d4ba6315805b101621e444d9263094a4b9e830857983de06e229ac2e902e514ce29985790a694b962608530a5c7136420352e180964b7e0ed9274a5bb0cac95752db885a191c96cc60121394b5e01a8031208d067e1f88419033e4b569528896a5a718bc2868418a5a34a6c02d88e7259f01fc966c8c710114b2e0358098867b18fc036842886770cec1c2833ca593011409c927ea58f130427952c580ba02840075231841648c2961c70905a61a62957c20d255d4b0647f8857041a174c39382490f760a6435d52bf841a0a74124810d257b214c95dc8fb10314ae62908428a56f005400881b4a56b00440db52b3841a0924958d25d00fd) (ReplayFast.packedGroup 6 0x18cc1f89323083222444839310a647014c84f8fff213213e431b932f07e201fc401880b101242744848879118e221c44d885726461b4c854860b266d4cb630a9355213921ae84f886b213218cc84d806b21160fc4029937921421404996537980d201ac22a90992136422c18e9061174e0a749c18b7c90d7427c7ff805310d601bc84c9061267f4cbc3199327853a4aca435d32f2136014c845886b21314c06099807aa41b18ac25292629b3f17b435c486b80fe49742eac31d26650cce85185d51ffe4e1c19946ad808e0252199c6ad025a17547ff90a3213e0ccc12a809310d617547ff90a30d5a0ccc096909d25464cfa199d09f025a426c9c6908b0666024c435d20d21310cce84d938d21160fc40969099041a019c319920d012a115432986550c9a4284199886b0832226446388572666092418d829d264e471a435c4f92132019c0aa81bb06364ccc427890710d64a44096930103de4184098904703b61c3416e82c706990cce84c863300ce08341f8812d0666106444c88c710ae4ccc124831b05320a748f890608667428484d909926b242ac09684f92602367c4cc89970da617e415f87530e9a2e2419982710d620aaa980d359215618cc033876b21521b4c3a9874d06361f1c99990a710b221e444d9265094a4de4830520d8c66019c106812d002600540229047026241840f78121036a483414c831b260222629c6c06507e204b484c8633063a4d9c99990ab10a221644848879110e207c44d841909f2140485084550f0a157404a84cf005e011c022909d20fe411c2018151018205ba6cfd0a1213a41fc26c909b21520c542798d9e8d5b17547ff90a30d5a4e1e1fb8639089a109a9c2c20d028a04fc823906101420a7402f824d26ef4af40875365a4d21b3439588ff10b128de39e833a8d5b428c3568799146d13de023809289e713cc2b884f6946f427c84c909b0f2e428451b935980ce4dda996c31d26c94c261d7828ca58f1cf429946ada14617547ff86ad04aa427c996845521424274984933f01260054023907f09b22a749798a9f258e130430a84ef0ade4e2c29652f389f213fc97981baa67f428485185d51ffe095484f83f1211601942809099041a18cc20c88931212221c3f1881f012600bc023804520fe411c0a884d9001e05bc05d8402a613428c2ea8fff213e1ab4996909d08aa428412a8145208e00f49ac90990c66019c10683f1027e4184050829d267e0db40fd81b50372053c27c800f08324c243f85359a14617547ff909f0d5a4cb484e8145208e00f422a90a107e2422c0328501213218cc20c8899112a231c47d8857103218cc1068065027e418496280a1053a04340c9824ca67f18cc106831b065e0934855885926124c52996c2550cbd4b163198067041a0fc4050829d258a1fc43f687e310f2231c484889b10ae205c20c824d033a0432958d361083124be999926906364ac4855488d8c66019c1f8885110b2242443c88871136106427c855d265a00f484e46ada136427c35685fb111a2d2c22a90a1125e2d5a8abc10f25762252497c765271642aa446c5fb21364264446864d08aa0244850909d126624bc55186070c161d9485290a921561b4c2fc866b0cde429c14f8a8f22ae0aaa446d3592116426499f93868d5b426c84f86ad270a422c446865f08aa4e348505301a60209329c7c5dd0d714e365ab876b0eca42a48558615271718dc32c53898b0215ec296488da08e426c1f8909900ce4e1c32684550ca60244850909d15461dac3b290a921561b4c9c4888d110a231c483885711224c8a9c4c03d080e133c98c5387a08e2a5c9c3813f20c14e1e3198067041a0fc414e80a104924afc428885903ca242443c87e31136106427c9291036e41fc0a78039001d4e169ac909ea6cb4d9420c5383a51e0f549c0c38d05514dfe23f937d84fe2d9a9acc06521360fc484c820d0c660c74125885910f2226c20c84f90a02428422a855e8d5b1ab484f5349808a051404946ad8d5a42643198067041a426c99f84550122428455187650ed642ac85486d326924ccc124831b053e49e48535349954618cc03383f110b221e444d84190a862a8299fc145152d4a06022814501291ab60a28a8a8bab428c356935925024cbc2ea85d12132016403f8809118e215c124933f269147460f791d102414dee18e824a90e32264438872aa6f307bc906430186be07fa17bc30105ee0e629bbd31526c249a29bad32f00fd4d660969281213e04cc8308135208e029c02d85d1265e01fc9ac9098a6e71b343945269841a49a29adc12d26b54dc61838188a6df13e43a8536d82a20682940c12d2502015c02a8135211641849af9046a57318e41fb92b8a5034cbc94052b988924ae29b5c12d26bd4c360f78122a50301fc940909f10064c6c4848887261a42829b4c5e90bd600b29acc20d1012231c42b9358a41b0fc420c84f924194d9e1f8832b25a64d969999361a6022262940d2812156016c0968133026a418482393611122241c400932f26c7016c03f536187e24b4c845935f83de49ba9aec88712124d46401807ea5034a049a8534f80ae01fa986d34f21394ac629181baa5034264997863300b208340968133026a4c34830904721364ac49998249063a0a6484581ef25014d6e0538124a6a718cc1f8831b065e4ccc84588590a02))) (q (ReplayFast.packedGroup 6 0x157468484eb0eb642a297ec07b2696427423b83ef0c024bf29cfc07b00ae4cbe84c932f273b18f4211532fa65e4e4c03e8133272a4182823d04721394e4e03d86291012231c42b939527254e6e02c9098a73318a496b5215a70a428496f807b242a147c855876316ad4e5e055858aa42b428496f807b16ae1da490a90a8a72b01c48de5393a5ae41829c8c13500f94e363c090aaa70f4d9c85586c526f218ec8535385a13e3ffc03d843925be190c22d8b4a8103020420c537980f61b1c36290a5214e4d9633587c70d694d56336858aa5bf01ec321825aa08f00dc03d860107de238c4738909118e221c404840500fa11dc09a92df208d4d2e03d862525b61d6c36386c5215242948538619214719ac34742818502202a497c4f9084f1d443e384238d8a429a040c07b08722244483880126e901ee85180810c720fdc03d842d0846109c7ff4423a146020431c83f700f610b4211892ea58b497403c44238846426403d832b258a42aa99fc8590bb221e446e52b980e64ae2273c4e70b154c9631c916b87ee4c92497d16b2115108e84c820d00b2108c85586310496213c483880101024cbc497807120c220a60998078884701ec21690a3010218e484c8059041a4cdc845892f00e2418414e8245109e215448388ed100220a4211533787ee01cc2958428884701ec84c80592146020431c83f7085a24bc0389061026601e400281a109f2108a954c06325514cb62d184f0884f01b42135325885a109a962d0a3213a10f485080810c720fdc21688f8a43b0164318875f26c924be040807b085a47a485143338b6248720cfc54717f10206851909f0102014c4978759033e3ffc035806921164264830820d0c660ccc84d879d0f0e1e4c85090ab2152140419586cd0e5623f44768855053a0932199d2c506664282962c081033e3ffc84c806b21160c7484f8633125e1d6402990a30f0a1e4485590a90a1a1b3439588fd11da21542ea492f833e3ffc962892f21454b1684f8081033e3ffc84c863300d24184035908b00a60fc4851909b0baa216443c889b258a18d431b90a721561294286841a86670ccc84f41ff87c207fa962c081033e3ffc84c806b2116426c18e909f0c6601a4830805307e2428c2ea885910f2226c48093252156143420d84a5214e4b1430a918d21521eec366875f0e514c9685192c50c26429436190a7260f1f1c8c652c580f610b432b90a2833f067c84f475585d21d7c47d4081a13e1d54040879721454a9e30584e10df123ee18f922d24d1020684f88fb01012056483881491f7428c47d892f84aa01ec216865f214523ee0cf8ffe9033016c0a8881890e3008c09548198656143495393328eab0ccc8504535885a195a040c081213d06960238098810342643198067041a0fc403d842d2146067c7ff808110e217842f185db0bba184c84e90a5034a418414e875504922144429890911f6221c40c8535125e41fc0aa8047005a027c95f810f03ca12948e390a7231a1ae41ec92a384de0aa2497d09d0bf64cb402084088a6b11fc29a487383de06da438c19f1ffe42643198067041a01ec21690a3034a418414e824910a623ec40c87550cae18d485384a5021e028429a481f80ce24ba0d2c19f1ffe020403d842d027e0254009930c822304fc04a4081833e3ffc84c909b0c66019c03d842d2146422c18e85d510a2214c42a890911f623b4408881f103220a44388613213a4294040907f0d5a04b409f9061053a21cc95f8111001a10340d24873825a4a049c29047020e00f413f847f019d020630a90a9213a4cb4020808090e34264033909b2116175442c88791136067c7ff863307e201ec21690a310e242ac28692a9083641fc356813f20c2129491c90a690e301ec216919121451d560988535a502411a199c07b085e42720cfc19f00f5068e48d887306f1067e219909c8103054429a407ba1460ccc029819f00e601b4038909921163ffc830820d10e202043ac879d0f0e1e4c85090ab21520cac31885030d9a1cac47e890111da21e442a8807105609340d081a3000a03fc03d408190e201c4830806d1ffe01cc845909900a6008404090a102660dac041832b100620248558909118e221c42b92d70ba21d52040c4490c7204cc0408809118e215c96b863111f242aa438c07120c201b47ff807300a621c2446c6510bf121c684c909b211621ae18e836b841a04cc14e808324ba09120cfc33300a6428c84f886b033e01ac845909906d618cc3ac879d0f0e1e4c85090ab2152140498a86cd06db0cac438436ba13201a4830829d00a601ac8458633041a09541f8801100360db485085010832224c44c8909118e221c40f8857049a0c6c1b582dd213a223483f830721524bac26b860b007a1004823847703b60514078488d82a21364020817286db42640349061053a014c035908b0c66083412a8455254604b40a29047258a41fc98390a926962234126831b07d60db2962c15100724b120cfd0a3066621ac3cc819ea647136c2a7419fa1460ccc0cf806f20c242647ff8053267e427a96bc20d2649067e845909f213218cc7ff886b00a6004400e9323214214040cf84591695067e1f884191122241c400807f0106001401992d7025a067c83f81e503b60c040c25323a116427c84c805326464d9c855532380a6427c7ff9099265e) (q (ReplayFast.packedGroup 6 0xfdc28f833c880f189c3f19201253510161ea916686df0b740c5436da13e01ec1b6875906de428421a876d0ec21d9c84d90ab21521b4c84c9353110d0dbe84f807b082e0dbc1b6909f2132101484d877b080d207e43c88588ef7000c023807b00d6055498290a90eb642ac1979338880b1d6403d862707e21da43b190a9215613ac3698081214a1dec84592bf10b221e444d841909f210123bdc07b0a46101621386c1214d0db603d909f06da428421a86430ef6426403d909f06da428421a862707e2207c202908b0a02106444c88c710ae01ec96e882a880b207c03d909f06da428421a800306de011c31383f100d6055497984191122241c45c854f099e03e40c5836306ae1014049481fa13201ec84f836d214210d431383f12136207c845850125624afa40fd09b213e0db4850807b086a42649ac90ab00060dbc313806b02aa1f8c48388e125e2411a3f1c20d07e2213c448824b267a10623bdc45717a910160fb91c686db0dbc84f807b082e10141b6909917aa265403d862700062d5c32380890122238455189072532213c830824905320adc15d812516e22f1405680a726110db6001804721321f8c84d836d211601ac0aa877b259615542ab91fd06ae062a3f1c405000601ec313864711c2241c42792bf211601ac0aa881e880b4b6403d436f80f6427c83f836f080a1f8c3ac87610ece42ac85486d3110e01ec21a862707e20c6c197908b0a024db496a8418910f4cbc03d47e38fc601ec84f8405086a42641b7862707e2000c443908b0a02230c20c488791b242ac197807b086a189c1f88003110e231c44c892f08312366001807b086a189c98a88c39132231c443c85717aa08345ab824901220afc55147e3a13e10141b7907f0fc620ae3c190aa8fc701ec21a84ff262a224448388b90a9e136c3c790a8880b01ec84f84170809137e366850d0656137a202c36f2132427c3f18405080f101c84547178126198e0098124884f18ec4614407a70e01ea202d07f03221d64850807b080a42a43ad90ab065e148c21344058eb2083403d862707e242743008041080a1064449890911b2221c20384cf0d8e429433186190d961c22202c759041a01ec31384f9080a4ccc124831b0e3e0a7c98e90aa880b4274020807b0c02189c7808eff10a21014484871711b2221c33147e38fc642821b6c07b0c4e0fc43c48795215642a4366850d06da4b4a3f1d09f20fe01ec31383f10fc642a42ff909d008213848f047e3a13e41fc1b790990fc61e545ab47e38006083403d862707e21dec845815126ce42ac3c48bd50112024484e8aa30c02010494d88e311c2242448387e3109e4a64007824920c2027c9ab477b841a01ec31383f10ef642a42ff929b11c2241c42788910496092420c831b053a13e4973477b800601ac106807b0c4e0fc43ca8bd5213a02443008aa325362384483884f11224a6412582490832418418d829909f247422e9c5d30e4d15762e0921886df427c1b7807b0c4e41fc850843521361db484e84d3808248bc8d092e286df134c1b744df83421cac47f882a89a701ec84f8417886242721b7c539213641fc03d909f0c4e3c0477f877b21164274300909924ae42ac2918417253610141b7863b0845101602083f110a221644848879110e226c202441780820fc447188e11212241c4438891080b10142038419082e137c26985b508ca144e2b6855d0a25495e3b19269241f495c32348e980d604fc907477ba13e41fc84d909900f6189c1f89367257e4c4c855885110b242a448488790ef6221c474909d0c02010497f8407214a133c04048f98c7e23e298ed3310ea122c648788b0a5c70fbc30092e2a63300dc03f49018656240290ac3f1242919ee10682a30491198e03d83ef0c0210142ec84770cc619ec85286190d1d4b7e2708fff87de101a1b7c07b06de3ffc18d90a72132188c960c20d04954afe106862926f54846106920d05464c727ffc07b0eb21da485486d311871f1c3a64809825e01f21b7c07b0eb21da43a986d32151020630c931880073ffc03d836f08824b7c27c8081213e4e6c84c86291186422c039852b21561d8440492db20fe240418d91c703ca07bc8308133257e000c03e49018c520834125885910f223a44809210901301ec314880b101221e446388e90c8e1b1496090a6918701ec27c8081213e42649cd844126ea01ec3148809118e215c46192dd26f242aa997d2790845020603d844107e2189c02d8080a5fb076c0c252f18bfe1d9c94d52df9ffe0dbc9c2939b00f6110499752db806601fa90ac5010831411e3bb90a8918718f484c90a7116f0834978436f86de428496f8fff116e4e6c84e8037085a01fc461938c916f01ec45b8b4a86df3ffc03d836f116f10fc84e436fa70a42847ff807b06de41fc019939b116e147c29090ab211601fc40488c710ae4b7484c48b79ffe0dbc83f8033116d230e40188c3101522de9c292df1ffe2d2c9cd807f116e200c40590ab1187242443c888711d24bf245bc07f0c7e4e4c84c455d916e2414461436fa70a428496f8fff00f6485484d855d0a3e1484855908b0c4a015c1b78d09208e4b6a1b7c07b0eb642a418383eb06dd1576850921521364e1496f8fff00f64e7c845807302aa06ec18d832f213242ac106862900b2092c4288859121221e444388e925fa) (ReplayFast.packedGroup 6 0x44ea999c60f248246ac7ff52f5887610bc89992f522754cc62299132a65f1b1489e531d885a425c89c9133088e114c88d85332276441c03285010c4e00f43008419112622648dc88e71ffe191c2a48bfea60b126c88d5225a60a04c484b91390936446c2999224a60b04c40599139260a4c74299806d012a0124856829104f62a3298ec09b212e2a5c54f923b0a8a2a8c984c35d06754c1689c9305212e4574912911aa60b44e429985c300da14c404a84c1008e441c84484d915394c0e90a850123ff47fc44b52ff8092024a97ad1eb22354bce0348094a41f018c18e920e90cb0a5c844449b888e44ca1b7c0431ffe088c267836e85c3200c40091ef0d7a088c920824925820e84170826507821fa4432832c892b12542b9849aa5e31f1c83052ef8c66019c10683f10d7a491497388d90832027c0cb87dea533010494c52e78c66019c35e84e9a6ae0922273c4e909cd4b8e26782dd031148560329214a5b323242e452d58b92216c465515780c224041509156a5a70b3c18752d183b60c5295fc2d711714af613885f8a567189c30092f4a5631c1427648898c0e028401e827f019e222492352ad89da062a950c6350c26196294cc4d9080549c61ec8398a4cb01ac049525780d64a42914c63d2379489e03192bea44b140454f521f8a862a7a90ec38d251d485e1908503175d48463698777084d483e300876d049548360bd8160a40317fc3b48646a3e3182c7ff51e7a5824d8420c491b8c660a7448d47e78fce043a780c29d1e0147863cb865ea3a30b440b0519b8ba2491a3f3d2bb0fcd460e27791698b02124a8b3c0a10fc9457603691da921301b4484512d8b8a07d2855c47101613bf677d8efd0b15423618e831f211942a63f68856a14f184c32d50a58a862f42850d14b03d1427e02f9398a13b18a4124509ba6c2236284cc7970abd3bfe77f8890a11719443c287910dbe17e283fc3d5066d0346068802ca0c3463c213504786361d5a780c10f257a092277fc89b103e092248dd3770499243e18d81b89043208400749098c7210a20c7c595031d241e02c92b2920b10e496848fd8c52495a478c62b242123b603791f091d701bc896484d80de213246fc43525e1237602a939891b70c7c90e475580b21d52469c05925ad23460339366918f0fc496945d580ce1752462c20b242d23063d19224917f16dc91348ad8b46460a0eac1c303a907ae0e281ea8f731e8c3dc421f8416087a112c20b04490876105821c8447082c11141d78386075a0ecc1c303b1074e0e181d288030fbc200440387de100a204c3ef081107b60e281ec83d307140f441e7838a079a126c20d04990916106824488330fc420c4249841a0922123c20d048d1efe3d287be8f8b1e943e247c18f4a1f023dec7a50f7922ae3d1916891071e8c8cd47b58f461ed220dc3f108351ede3d187b68f871e943e147e388761f8a040c777010121a64418868906f220c41b481d91062072451c8d311a121e646988a28fe321e43f8480b90f2202a406c8c7101911b6463846c8fdb231c3f64899918e2262308c8f10c21029647880a4914323c4450481b91e2206a430c90510c119a6487866890b7243c42d47e9921e1fa244fc90f113d21d648d8874913b23b447e42679212099a408c90910211f7e48387de8cd323ac334461191be18422ecc8dd0bb121de46d85d88adb23142b64875917e15b242dc8c10ad912fe45684be901b22ac25f446d913a11b21bcc87706f11fa643a837884cf216c13340a5901a0292007c7e9001d1f9e3f3800e8fbf1f7c00747ed8fda003a3f8c7f1001d265630c92ee925f17b4348490180c2483247fc06b269123660339332918710dc9a348bd87ee4a8245cc7ad24e1088630482209123019c932486f87f2487a427c5bd2451109603984248fc301cc8f341618396058236fc7ad0dbd09ce10a827288eb0fe423a41e3838e078a121c213048509061098240847b084c11e423f842608fa33ac7af0ce910a61fb842885b7085c16d44cd87f6133211dc213047507d60e481f489a70eac8ae442b8c7e4cda1b6c38d070e0cda03dc07b213e0db40339098884704fc8f6407b80f6213a14bc43b09a501ee001844b214201ec14b909880f7108c03d876d0ec21d9c84d90ab215214ac31f832f25590a5e03d8629052e000c84e8601089642842168423243642ac448804702aa22e402f9061085613e400584cf09ae062c85482dd060e426c3f0834e8857108c0aa8003008e0a5c03d909d0c0210b41fb806b08564a440dd85eb005a044c049864723c6239426788ed031621bc16e8355069e426a45cc07b0c02092a448c07b0c52000c84e844b214210b4269907e849718a4106920f04950a5e14b909890b305549814297885a000c22590a1213a01ec211921b21561d8418f909b0c520c6c300806b052e41fc023815523fa13e432388e511da22f42a784cf09ae22e214bc423243642ac21680030896428484e807b0ec218a4269429185220dfc14b4423a1164264001807b00c60db442c842d0846428403683f70d8a429c448863d085642ac27c876112012246031889106d922e698190a8912318fc9bc488788764b8a42cc06306da213e001806d23b24e7403d442380c6108a415c06d23b11f8e02092e28847000c1b6807b0846112c3bdc06d082f18f48ec433d8896)))) (q (q (ReplayFast.packedGroup 6 0x14d486480712236126c81d805900de425c83e913b08724e6442b88d9277a126c81d84390c660fc402c820d1fae3f6c03f8803100246e492288910832142c0cb87e5220e11ac30093c7016e491a9ccc49b20764b349de807ea60b432484b90e3067613a283ed13d0a6a4324038911b00de425c008861704820b7483e90e30baa0c7442a91fb069e1d64486507d8c2e44f4486853500de01c43ce93e48a6b4ed424d903b20fa0154883803727de01f440086bd219214d496b486b85ba088a29ac86b276a126c81d907d00aa441c01b93ef00fa200c8f791b90a6a43242e886291ffe44ec26793e7215a088c16e81890076076c82c486ba19221ac98286330c52446c89d807327314c169da849b207641f402a9107006e4fbc03e88010d7a4c129a0c6290eda48ba068c04b268206348bd80d090d7438c9da849b207641f402a90c910d6425a971cfff25c6088a9f7d3ef20f94ed62169133276a4fd609684b8a76b4ed440088150d7a200c24d903b220e10fc89d843d227210cc88d92b9212e44cc216803707de4324106907d00aa12e40a49059053a4fce050824527e304340c987e4a76b441c24d903b006e41f402a93b4a7df126c099903aa7db200435e88dca7d70a043234d9f8bce367a9f4c033087a48c29d9c04d047d14d629a9132843b0b9410e4535a112126c81d853521c64324019907d00aa04cc14e93b300f244ec40086bd25ae0914319831d2236425c22293b08a6b422429a913b2767432424d903b006641f402a8133258a427a29ac49b207600cc83e80551052432424d903b27d242b489e8635006641f402a8803100246e435e813325ae4ecc2e88633227e446c30a879327da44e429a93eaa7db44f431a84490cad4fae24d903b00664faa9f4d07d2192126c81d813304a2185c019805500f2200c40091b90d7a4b5c2e885d70c66446c9cd913927d2054484b807323d210b49f5d231220d4fa647a849b207600cc864820d20fa01543f280a120b2013412082dd060a05cc26d913ea767183417593b2a7cf013c9e04865a0b2219401d436f8096441c307836ea7cb44e488d8533212e14045a953e38f2624329f0c39927bf1b5c16d534180964d024efd1b9093640ec01892df102208f413a80cb220e0fbc3008fff02da059c4ef87e4a5bf17ec30e92df220d4f7624d93bd20754ece11193b310954f6e027861d061a09029ecc7590ab54f5e301803a90df02ac43753d58ce609ca9e9c4eb0f1a1a62404c03100aa20229e8c1550606062a9e7c1350105146e28d85150b154f3623b9246a6bf04ec9af48598096076c98b870d099e0b7442c8ffea65f0c0c0c2513da27a4cbc89d53cb8c024f1a986c06f26194eee3079230a27b126c81d9133220e00dc9dd939d22364e4c02d913d00fd4f263079247248211dc13a927ea27b126c81d913327764e7488d805b227a200435e88b721914f1e7ff92470b2e12f424288a10ad94c360a1930c916f18b445b529783b604ec94b53bba77641f29e2c4f923794f0e4008078a783094430b93bf860609029ddc49b20764eec9dec037220d4eee24d903b026644f402a93b510021af486493b98c5a234a9d6c2e727594ede30a878b0cad4ed624d807920754ece9668078a76301cc8f453af8c1e491a9cec63927394e863168031025e4e829d6c60d04454eae3c9913e8ceb11bc33a53a9859e0ce29d3c885111e4b9c405812d00f921b6436834ea74b01c48f453a3863a33c29d0c2a3273f01f492e8248a73b111445e539b8c721e74224865ca5bf4b7c89f5399a3d644ca9c9c49b20764e362199106a70f051404d53858c6643229bdc66301294de60a5809a901f1f7c40780cea6ef04fc04d44e9863a2d1a24dc4e9093644cc22884b8807700ec13d9240a6eb13e420d536d80c60c74960515d8a4245729b3c2cf07aa0ce29abc56f0a614d4e2ed91d8a697012404c5349876645e29a3c6350cb54cc630b823e893713a424d52258086183c91882e510b3223c3f9822289d3052c899449ba272126c88d9225215a13a40178047008a441c8449059085e136413d933289d344e4274849b2236489442c48658c1e441a42cc85910ca44ea98ec0670c6622da918c4d91ffd21960359331012921668568627086a180c432885921c61db432388e3237247bc918908902aa0dbc8834865805e011c02291072112416426c827b2639216630184350c4e432403388650ece44fc8839347099e136442c9088a68f010c301931d1ffe221435e933d85720922432c067086a189c0358407220e055443252258936446c27491390092489489d933d21c6093c932533da1921db421a806b00ce4cf48448155080e1804883533d8c4e1db414b9106a44b0124274825324c9126e274806b2272126c0178049008e011488390ad2112416426c827b244a09ec98e91e922754c7621d9332a44b10b4999449b89d2126c91f44e989d2446c036922520b2011424d809489d3425c274907d2272432402e8633263a226c40f92d6a63b140420c842f220d4c1696b90c889d3489482c909722724c74864842d260a018c05380690a0218cc20c889b103e13a298ed22520b201a497ac0450129489684b9139244a41f498e92f4a66f012404a52f5a20e026c03480b325ea4cf413d90ad049e094c99b90e2a67b02545b2933980920a4299bd0c9241e) (q (ReplayFast.packedGroup 6 0x44f429a82a7016e446c06881bf21c64324319880727ba078431a849b207601fc40086bd248a142c90a86b9227217743ce8656837f201c0df400da27a14d415380b72236126c81d938d01a20034856825121c606fe24d903b227a14d415380b72236432431993dd03c24c14483880105321af492281be90e301bc8aa486582b200b2285c1e1053243241f3c633049106fe2ea88d9083206fc84b42a7893640ec883803701a210b429a82a722360f9c03790c9212e18cc4328801248a485489c844f22650f9e88382a72236126c81d8037085a078429a83e7215a183c3399059014e2194400813b0a1614d2432c42d0f9b07849824673807604d492d450ba5ce43221f3d107054e446c24d903b006e0344006842d03c214d412893052192438c40086330d7a49149b682492582106484b8299037f0c6c27c81be854f0344222913283c3126c432903a81a3126c81d88650a16446c89d80d1211244cc89e863d0a6a01c48b580b7093640ec221887081a3142c88d913d0c7a14d4038916b093640ec15380d120b200c4967913b220e1804285911b054e44f431e853500e245ac47392ee81a3441c06890ad009e084c1fb853500e2029c0168155212e44f489d863d22d6126c81d80370c02078496688e726790a9e06890ad22761d6415390e30eda1da489c913f061a4f4a153c50b223644f431e853500e245ac24d903b07ce4b34883803700fa0a9c96f43e7a276034485690c90c520c0c285911b10ae4274960829906360da489e863d1fba3f6435d86b90f9a17b433983e707324d3e0ab82daa67b44ec89e863d0a6a01c48b592ef8c8e18a4864450b893640ec9de849b207644ec21c930510021af4285909d2191142e24d903b227610e49828801267a1af429a82992192175487192ef269e142c093534f8a6a045c15e82bf07d62a52977c5352192126c81d913b0872142c977533da276189c24d903b08724c144009245083213e435e8535212e432446c909d06360a640dfc1ef037d21c688381f3227106fe0378871037d21ce0378872a60b126c03f903aa3ef00d409a925b27ad0a9e29a8071093640ec0f09097054e219602c90c8854f14d424d903b26d601f20f0c49b269e40ea068c49b0432096c006c807093640ec8648059001a42b401a930500fa200c8f7886501a214d48fb8071014e04ec09240d1900e126c81d913d0a6a432402c800d215a00d4982807d10021af440191ef237247dc05b807107ee3f747ec8299054e0a9484e82492276174401d84492482088c82c9139220e09d416e80a727d2491c7ff908908ee133c02580f701e607848f280d0a60b44f429a91f7016e201c24d903b001a42b401a90c900b204b4899939d088644ec883913903e642249828299213a214409a91b923de416402593c8a60b14d48fb812d00e2126c81d8125014e4b7e09a9058a3ef47dc24d903b001a42b401a93051086490416292dea60b4b7c096911b23ee43243198807093640ec00690ad006a016435e82492266441c25b8477248e223c3f982b924814b7e88d91f7219218cc403849b20760034856803500b201f4401880123de1af499e9240a3cf18548f351f7801a42b4301913b227a17ec306913f23cf18d43c58658900f14d489e842d016e4e4c88d40b780e2105a006d13d093640ec05b800d085a105c88d8439227618d430b865a801b02dc89e800d2236105c8f3880721124f6c89f849b207644f48648059001a446c05b841723ee44ec2ff862922721d9c32388e323724cec88351f7893640ec2249107227200dc9ae92ea900f02dc006911b227a18f48de84f9082e126c81d90c900b200cc88391f72276112489c807f09b2201c8ef854f0eb2185c32c51f7893640ec864805903e644e48f3c443226507ce01992db24b2221a006d0c9093640ec0f990890066479c0068305227e47dc24d903b006601649ae400da3ce126c81d81f3211200cc006913b0c2e02dc29a90c900b20904009910725be44fc9d389dea5bf4f8c89e51f793be441a8f3c49b207607cc84480330a6a432431980b7260a241c14c91e7004647da8f3c535219218cc24d903b00b207cc844803300fe2004922841909f21af446c831b260a02dc83ec1ef037d277e27091f083e7003489d80b72192013c9e0930502aa18cc24d903b00b214d40f78873238e13e418d91e6801b126c81d90c900b207cc006908927b60c0c89f85ff220e00dc03f8905100646e47ff86f3168900360f9913d0a6a432431983f1016e126c81d80591fba3f64019807f1006200435e92450492224420c8299001a0bd417f86bb0f9a0e6405681250a17050c899400d8b6a126c81d803323724b7c05b913d0a6a432402c80fb0d363f5c7ed824100260134092910720b204b43008fff13be12f4006856c83e714d48648633016e126c81d80591fba3f6487193050a164224019807f120e200c40092cd053246e435e924511ce4b7c46c8419063613e4900913f2732008c83e81f3037d4e6629a91f783de04aa83ec013015a47dc120450b893640ec9ed913f0ed217fc9de8904816f126c81d853500e2446c83e913b087244f4864863307e201bc84b805901f61a6c7eb8fdb2732215c46c80b70106200c4009245112210642858507032e441c2b6d1b900b2083401b86010fca3ffc923846b0b2e12ac3fc856c816f) (ReplayFast.packedGroup 6 0x496403e545584fe0e041c982930b1215dc24c8cc70d063332a29c47f1ded222623f88889a6b13841758d34a8a310cc7b7544f8b665052090c14302413f3e1c08393052616242bb84990d863dbc9bf8e6a85030a049e7447b8396073423d9451042600b4a278fcf04fe514a7e7c5770b1212641c981c70712399c7e782ab1e620a7c50e80c91361513e1c08393052611ec1c482ab289d514623d838107260a4c1c482ab28a1514e3618e6aa8a3511ca27c9fd039a0724095944ca88f513ca238e66a89f09ec13f8f0aa89b5134150829d1e6951362c4857f0aee161473e829f23e9270e0e681c9025511ee23d81cb039a270c13e827f1c92084c0168e5b04fe0fdc72b8e531c9a513c0338633289a37ec01b84331411513e2f785e9247b0e4c1c4923c941307340e4812b233e0a64096939e9407497403e49c387020e4c149847b0aee162424c89c3233e280c0a189c4940f0ef41f14a03839607345018a050059271672d847f1ebd270e1c981cb071207340e482a913fa27140168a071386513c50149c58392282450289c5289f042c741847f1c7d51360a0919ea8970e4c1c486b9055224f60a1919e88f7072c0e6847b005a3dac1c0839305263cc41098f0b1cce09ec4ec81c7135a17ac2c48577064612644218a030d7a03047cf893d28963e1c8ec91eb0122096aa25c1cd039218cc033944a88f70e041c982931e62399c34d81cd03920fdc7b58f87007a18cc033847b1e1609ec3079241289a210a23dcf3107ee3e1c03386331ed600f42f081cd039208fc121847b1f7e094c7178135086601f4400944d8d7a512e96b89ff84924c8474a447b9e620fdc7c380670c663dac01e8df1072607040e3838908621804a25944d23e622647ff924724c610642cb847b097a16d442d88a7095603ec14e82a9136203244ff544d80ce18cc0e681c910ae427c1248e9505323e7c0a08120a8973dac1fb8f870862190c7988067007a38bc12f813506060c1403e8ebb1fa6200c8dc89dea8931b1c7b349fd839607344ff89fd0059511e13e8e48a88b04b48cf5443839a072404180d1025a048c71f51ff89fe47fc98a54418192075aa1fc3fb07ee14ba7edc5910192075c7ed9428a87b1864276543b8b861cf40d88530a8731ebc338858aa86f0854154543583061c142795433835206bc01654318a6614dc2608560a85f13042a884eea85b09bc157542b87f21242a14c5912781509e8d185c8a84b118422c86392379508e2ca9410a8431654a0891b70b91507e2d7941d8b2a5044a0dd1b70b9550660f591c50b99207640e88d481d303a40f154178b0215ec298541583d6504e8e285c8a8230e9c05f81d6a81f12e424a5027a1ea409c219910aa81b21bc2c553dd8b3a21b49ee53f787964fda961d2c3061d0ac61bf837b26d50ab61588387055923062c887f51181502e25e8874a8130db415554078b26220aa02c4c902c14fe62df83cb0e4a4fe2a01c6a728030f2c2df87c2a7ff186c11f513f82c644fa0ecc3a703b21bdc41b891727b94ff62ce87b6860f0c1c38553fb8db64d3a3b8c77109a54fe60ce87c527ef451c0f651cf81f6473a11ec61b0479465e8cb82ee8f7f1a9c3df53ef86fe0dec1be82ab27d31f1c19b53e58b1e15242e353e382c613929eec6890b3a1ee29e9c91926794f262ce88c0a783119424253058b6e4c129dec3bf0f814cf62dd933ca76b245c84453ab874a1bdc3da53a7844e0b4418740d381ba034a9ccc26907ba0aba9c9c5bd07964cf29c6c6a70f85034e069802ca1c7089c12b48b38ff212aa24bc57b092d1ff63fe88b29ff716fc7fd48798d0611943db848190f21202433c2cd107b0e9487187b4865b0f0c2dc819d0e3e07b4196886710794e1648c87c2a6d70464154535d906e22ca99ec6a50f854c1638c87c0a5df16f408581eca5bf0a34967c61b048149461d585a10cee1eda8d2c22706214556260852ea27f1b84189513d88ca12aa89dd1cb095544e62a185cca2670f2c3e0911ba28e07aa883c6af0f85438e8cb82f0a1932474856d14f110522a63e188a90955425e1c6828ea11f166437687b4a1131bb42695059a3021ed281dc3cf055d400639287c09ff70f1438d87c09ff33f6c24141d98742165c064816d03b13f7608d82ae9fb722844194fd78c7e20aa43cc8791229242648887f70ee9241e23a858a90db244c450848490530a34136868e900f186438585ed0d1d1f36027823a8a6b064438a83388a170d641ad865e893701cc8ed4379903620fa1b7c36f06f2019c0328ff886f30dbc80080631ff50dbe02b805900b6423a193c059086e18cc03f925108310c8e307803a85c3136402091a51ffd0a9e54d8a8f02162a2213cc61704ef012411f41e1889a24220dfd3ad05ce21b2068c0551051029602193ad23564baa006d13d0a6a0a9c05b911b270a0344403800d27ba44f429a82a7016e446c0f080fb093640ec7eb8fdb037e425c33990c900fe082c1f88803100247bc35e924524822364931841904f209dc1938323032e0de43f2846b014906fe170880323de46e40df908902aa0344403800d27ba078424d903b0ce60dbc82c42e1900e4f743e641bf801a4f7489e8535054e02dc88d81e1093640ec7eb8fdb100e06fc86486330a160344170807e81a306fc871800d054e44f406886350bf618349d586568a17))) (q (ReplayFast.packedGroup 6 0x161477e8d4723ed519e8fb80591e5151965a680bb160d5126018807d00b2015ca248ecaa8c704d472d5461a33e110c1c98389055e517ca268adaa8bf04cc09a8e3e8ba7174ca2ec6c51c6551660e381c9288f050c10051578286387a7f3c0a1026212948ab45d3800e385c0408e251bf6387c33587eb1c36189c1408e3b0ba63f9c0338e0e9fcf072c0e488c70832381c737c4f9036d174e01e8601112646e48f7924727ae11dc70583078c361a3a140c63b26c902061838e17000e020472982810d8a3dbc7af866b1cde200492288251fce3d6c31e91bd26ca1ad427c8f770f7618942e994529fcf189c46188df26e23ddc7b984f924213f7e003861b042619ac0e58577071e16140e6945508ba00b431e804f0bf24d9427786df0f1e511a737c809127a3a0a040c539000e1d643b687670ec20202728ce731e2e47dc02c8f3a8c470cbc0da40818aee161479f8f7301023dda183c539000e188c3ac876d0ece1d8472885770b0a384c71b8e3b0103186404086d3060e13ba728c0070c461d843b680371fbe394444286bd0d8a3f9ca2c8e6f26c63c827f1cf350c763cea737ce6f0c7a18fc7f1545980b2092415f807c9fcf001c3118fdf0d8a1d8431086291cde001a7efc0370ec21d9c300880323723ffc362853f1fbe18847f34fdf8d8a00dc300880323723ffc2678fdf100249149b8945d28b13f7e7f180811fbd517631e86c5100646e47f3c6011fcd4dc602d84189cdf3cec9b2945e9ca300dc30087e31ffe4bac2678e6f279e3942737d3cf038e390c9b88e6ea887072c0e3804f030d188e30081cb038e188c323829711c6239c8dc91ef259a510c6fd8e03007a0c8c7ff92eb1c16133c71b804f031b0c340c646238c42188c312945d10065184a21945aa8bb46e4a2e5443806e4f3ca2154619c66517e9e78e6aa8bb189431186210c023f9c719945ba6ca38ea7f3c0372676491c7ff8477099e516c7ef93651fcd516e30c808121463f8aa2ccf9301023e3aa2bc14b012951561fb845ca8a718943b08646a893072c0e48521036d511e1c98381132a1a649bfc23305194df60e581c7030d4da61f58202a5730c7c5195299839607349b44d41855604aa69bc613089e195a629c7970cad30e618f8ce488f7072c0e481b6800f001c23d8e2f0bfb34d47cf447b800e0e041c9829308f63dac733802f1a6e3c2c02785fd1f7e10fc6298c391e61314e003838107260a4c23d8f6b005e399c69b8f0b009e17f47df843f1d2a202440086bd213e3cc23f5c443082d17f67b585fd085a10cc8f48f868bfb3dac69b8f0b1d7617f4401880123721af44ef8fd31f9e1fac7c38f3113ff07340e4863311a627fa3f5c6170c72314c3c884490fd6197400682511e6249a47a84c539d763dac0e385770b0a3ec4277929909b23e7c2228d410192314a2fec1350bfa271403e8fb11dca016c95c8f869a6f04d4191884b259a4df47df8d371f0e016c219807ca6fb0c8c42592cd026a10fc03e8fcf80b23cc269bc32310964b3499288091d2a4e747cf49c580ae01e22fed3cf01a210dc2208e951f0e3e7c9ce8fbe800f11ec1c08393052616242bb8fcf000e17f469b8499138a4dfc7af8453289127162bb8589093217f413f89c5029612d2067c0a10262033a69bc47b1f9e001c1c08393052617f42c485771c2e11fc24c847b1f9e001c1c0839305264df42fe4d35838e0724443c14b040117f62c485771bf601240238499288e1b1c73185fd110e27164e28b66910f18d422993b68bfb390c7248e53070215dc1c785851cde0c5c27a8d34800f3f3c23d802f000e514c72b863d28aa398c2fe88871a6e212c8ec92cd085a510a443c02f009e394c7218e5b087e18f48ec84431cbe221c447880b2885515600394531cae47ac72d5453800e11eca298e3f28aa10cc7295455805e04cc02d807d10021af4726863325ad514e49e8e5a9a6f511c9208e489a67016c72686098c662822003cfcf08f600bc00386091a66016c69b86c71d223cb43198a091a9310cc7b34d378d8e3d9c09a8433111134ce69986c71f0534ce31e91d9085a34cc49e86c71d2134ce09a8889289130e602c86291411182600386c71f35001e09a8fcf08f600bc61c86090076212c9668d331a92182401d884b259a04d40178007085a01e402a8d36800f182401d8847102604d413f8673000e27140674d33987218247e7847b005e47ac699867324b3016c6a3c0591e4134ce69986090076212c9668135005e351c6a4c05b00f1351e1c086090076212c8f9827f005e0e4c1498f8f1d861e5c2c4857709323d6c23f84091a8e1bb46a44ec39efe10f47ad4d338c1200ec42592cd108e204c09a827f005e34cc067800700f1350e7bd84371f2d34ce0178d329a6f3a2c05b8f7a9a6711fc3048635138a4edc21684450ce6016c7ad4c399f9e18d409a827f08f600bc1c08393052616242bb858528aa49640278617045a094424c8c3916ce11fc4e28f3f1e3a016403c88010d7a49a47bb86d30ef21c3c32b844f09dd30e62bb85890932071c2c284f51a6e34cc61c8d491a861bdc0b68ec29a6f11fc79f8f731d520ba43418d36a4b309fc03b802f07020e4c1498ef104ae016492c8f1328a601dc2c48577093235243cc8d470dde1bb40288d330306350a92cc1350c2a1e4ca2986350cae3bdc2168607248e) (q (ReplayFast.packedGroup 6 0x113c72f944d19a926c679f893d28be0e4c23d8389055e1f6c2c4857f0aee161450986210c7218dca268a1d13621f3c7378ce319b21a948fa4a139e7e24f4a2f839308f60e2415781cd03960e041b7828d0fb6084c0038613038e15dc2c28f4313625134509802d0466013c2778a1d00b2309c668807d19b620040b686bd1d7e4ee473b4a1d9c9a3cd47908fe71cf9284ea2689dc936311ec49e8f3f28be0e4c1c482af039a072c1c0836f051a084c13a81c7039208a41138083005a513440289431362271c5098a1f1436217425783a30caa0b2450e8a23144a0ef42cf834907c63eee91191429e87084c0e581cd07ee11147a14f3f839a072c1c0839306de0a3410980070c2610b479f8de907ee18e47a1c02d0452196a79fc42d1cbe478278bcf4308663cfa72fc00707020e4c1b7828d0c2608a4728d29918a51f6e01880371ca50dbe23d839307120dbc285c93d055d0dbe72f89c308f651340038e510fb611ec78b91eb13863eec1b78fdf0f3a142c69b805125313f7e12b91e08a1715fc0e4879d0a1634dc2af91c70c6e50c21b7c0070c26072c0e68de91436285c66a802d04ae0d948c8836e9f773eec6f48b7c9f771e5c69b9299009e184c2bb85850f2e34dc32f85610bce08b438584f49e2f12bc7894ad995b22b4e15e82b915a53c4e0e38ec38392080256ccacf05862b6272fc1c70392080a3edc695000d0dbe2c2857f0a5a517c01781cb038e0724128944d040606dc1f0836f00fa200c40291ef10ba0b247618f131cbe1f6c72b4f1384f63c3c73d93a11de13b0e7398f7706463c5a737c05511a6215c96691eb1bd201f2728c47b1c6637ec1c983891c1e0aac31689c31bfe0284098805f1e0212948f58e1a9c930d5c18946738f32196223dc0070cd611ec3398e3f8c261a426f4cec3086e10cc7b14ac9806a00c47244673800e11ec0408e631c563d9c018813515923c1c3078c410ce601647964c41885a10cc20b8f82959338ac30d8c411592188431e90bb1e5a01f44008a0910312b26335861b24d63cb471f8059082e01f47c18801127a18cc40cc6bd11a63a4223dc00701020e4c1c0828d1bd2394473182750c36310423d813500620a047d681cd03963d9c30d82130cd615dc2c28fcb0fb63e0c1fb8417005a013c11484ef1d6e136434784af15911f6e02d9253118511ee09a80310fd63e0c02d87db0c424a6431d804f1f963cb475b881900fa3b84400847b248a13e49b847db8fd63e0c09a80310fb63f2c317805b0396072403e8801248a231c9b88e6f1dc11f6e3f58f830f023c4c1f087c70fb53c4e02d8135006201f49958805053221741644f038c6a1ad2728c0070cd618d4a254e3f87260e240e681c9095e1ae409182a89bd30204003838107260a3430d8c41039a072c1098e171c5618d48f58e1b1bd2389471f802d009e08a4701865909b21d6470780670efe389470d91ff1c7538fe8f58e0f1bd2389470d86350c3615fc2c28e3f0cb2394471d852d09fe27ba728ce251c2e15dc2c2877909da38dc26b89ec9c7f37a471282511c264d641408e3a9bd318d430d82130cd60e241c785851a6e113c3c2879d0cb638ec709833721164ae47074c41885a105c6208e1b1c2e38ac21786351afb195c3cb8e24988310b46208433087a3e0c7bf8d338c6a314a620c42d1eb63d9c21b86350cae1e5c7b14081810231046998d41885a105c6a08441087e10e471f4d419c3610c470b4d338102320e70f843f1ebd3106040945d087e26563628f6e8ba70e4c1c481cd03923502040c0810ba651246998031026a26546208d470c4e016c03e880310024b348dc924511ce4dc46f484f90d8a3dbc3008fff0c8e133c9ec4c41932a0204a248de907ee0e4c0e3857f071207340e4844311f21f3c155812b289a35e46c08d7d190631043d286a5079616541994de98d8a3ed26a3c6c51f1526560409449132a37a471f85d31a6604d4003861b1ca21fac300866b0062351c40191b9248e11dc3474d478062351c03e4e51800e02042e99449132a34cc6f48e3f0c02190c7bf863d082e4d947ef8fbb1e9618943b193eb279d38fe7b187eb1eb537a6003866b0ba60204a2489951a6604d4018861b0c4e016c03e8803100220149668811248a2174473937109f237a47b18e3f0bfe3dcc0e681c90f1a1a4434787dd04ea11dc1f080cf05924c847414e3f8c4e072c0e486470eb24bc47bb88c7036e3b426f4c5d30102512469981350062189c02d807d100249149b884f9259a239c40191b90816190c3008fff248e191c267847727b211742584d33800e19dc72f8e53006e1b1473587eb28d634cc72b862700b6494c9b84d33806e1faca358d331cad2656a2485d30102001c33b86c5132a397c7248e6b006a1fac72b862700b651ac03e8801248a4dc47298d3380b6189c6f481c124aa01f42da88031a6646e471f849f27952656362838107260a34a2485d30102001c01881351e0651a4313805b23ee01f4787880310024b348dc924511ce4dc427c8ef70c023ffc32384cf0eb226549788f130eb63942781c5890afe15dc2c28f030fd6518478791f700aa050c8fa4f03a8ce3c0aa35c12d233e517aa24ce5b0b1215dca248493000e186c85186c51f4551262e99463010251aca34807b27ae519c42592cd289151ae02d91f700f551a62c4857f0aee) (ReplayFast.packedGroup 6 0x1cc77280711d2a014c1c98381051e04cc14e8f7f1cce028401d85d710853dfe7a180111f3e071c0e6814901dd20167a180731dca3cc40388e9500a6185c0688f5104a24e6a068c29d063a034492e8244819b033440988049e87001c7cf814909713bb621992629c77071c0e493689c4b183c021925b2481384e09d81268fbf200414e85d7841a205435e8249048a04342eb81930fbd381e2df81ea9bff3e8c45b8f249bf73e2c7738f35064e3ed26f3c5a107561eda66dc19d0e4a3bb2568d14d07c526c66808cd5021631ca110c5a10f6d081641b89170f6d07fe1c98389055e513456241d19d862a2a065c081019637fc707806f1c0e0744102822104a2384c18e8dfb03fe38bc13f838107260a4c1c78389066a3b0c8ab8ad0844302040658dff03fe014c7178dfb00e2386c70786331c16088442186bd1c3e050c7a1420587020e4c0ff82931c5e37ec13f8b4083ff074404080cb1bfe01c470d8e0f0c6601bc703805307260e2430981ff1c660aac14f8e3b1c3e18dc3bf86571a6e10b471288b726c248520ffc1d10c6a184c04080cb1bfe01bc7038e0f00e2386c76181ff040a094466d842d11a2516a0ffc66b0c6a184c35c919904ea01bc70380711c36383c70985d510a621740e381c9053204640ff82c8840b007c01086351361074670f8081019637fc7618dfb03a20a646f341d19bfe38ac0e8825f22ae081271dce071c1e386c2bf8389071e161471d833f0a6e1434180c32b1ad108166ff81d11c1e014c0388e1b0c6609243638e2f10a247bc9eb8e0b0c3600440e381c9040a09d41808242840b37fc707805300e2386c319824910a6217416483e1038e072410241d19c1e014c0388e1b0c660924429885d0d8e38bc00881c70392074416483e11c3e379c08c82049bcf072448dc143024d20864108172819702040658e1b1c1e0a741c480fb07260aa40398dfb1d860e042bf8585123618e47bf82931c5e09fc567814d088a1b0c71986b90d764aac2ee87c71bce195a7bfc0cb1c36246c7bf84451c3d3dfe48d86130196386c31c808100e6195c31c857f0b0a4aac3bf8de78f2e14c248dc0cb1c360e2407d8393055238ac3638e2f0d8a38cc44ac63d2655074613a8fac81973dfc712840b07e237ec05080fb1d860204029801107260e240e48e0f055201d41068633053a3c4c0a688950946127c2528e330d76246c0dc831b049a21448dc8b85081a032c701937d09d6133c70b8e37007a47c2065c8111bce070401c87e503a2032c066827504fe09ec23b8e2f1c16186c93541d182a6074443a92d9170d246e0e481c70406383c0d985231c760fac3e88e13063e334c12f82570c2e113c91c4895853a18cc48d810f06364aec0dc889526e93dfe7bf8e0e9f5b09ec9ff8e0a9eff03ec040838907260aa43198dfb01423b0c02992d71e02215c25288991c663dfc98a93451c753dfe2178e169ec71cd429643278a020c9a721c1cb038e00cc564932f1c853d0e0e482490532049a79fc63325513b0e0e3812d1d853bc6024945695732ae456d4e779de239dc218843b1efd3bc67ad8f67086a3d8a73bce771f053afe2528a1e824312bc49d4081810234d40904e77885e3eb2737c6c51cd5397e2f085ef0d25394e22585309b13396c13d807a86df0dbc7294d7d8b1215fc2bb85851cae09ec77e4d439d220a747964d339de20a7473d49fd8cd64ca21b7c27b1ded048604081cb039a0dbc7bd83f70242084c024802c824304847928e5b01020e4c1c08389051a01ec13d813f05523a2c14e8cbf011627f2090ce5b233e3a2c098812086df396c1b7812d0262467c745436f9e4a02041b78d331cb60204003863300ce07340e4812b1d16028496b8f0110a212948f78fa30cd61ae431a92991f3601249eb807a9a670e4c1c48941827e0aa21b7d19f02433c9472d80810726072c1c08389039a0aa4745829d128625040168049051a01ec13d8ace81030e4c1c481cd039204841b78e1f1ef6518c0408fa305563c94095829f029a3a2c2528ade8c130b9c66040819a66001c335808102420dbc7cd86350d72387c7bd805b0fb60e4c1c482a90c123c92699c12106de387c0408f9b000e10b45118d4299b7195c32d879904ad288e3098d3294273e5c21e8f5e93870a3434a436f86de048470f49b18c260e3c2c2866b254217e43c987870dbd11ee03e925d116d0dbe1b781211cb50dbe1b7932508f5142e02c92c5116d11ee090946306de001c30985890aee124c85180311e4a016403e88010d7a22dc7d143239e4a00c402c807d100620048f786bd116e3c3c1918f6e86df04840408f9a8243020423d836f1cc63f0c71581210a163cb402c88b710a2215c8f792cd0ba63a444d89299009e3d9c1918f06936345ac404450b81020dbc715812108f6174c7318e911f863adc7b38f2d07de028402a8031041a4e8445b843d10a23eb43f2842502a23b82090c08106de11ec1c983891f06142c040836f1c5611ec7e18e63039a07247b384331fce0484748436f88f6001c1c983810712184c1b7828d136237ec7198e1714263d0c70d82ab138610b42178d7c93873f9c4e18dfe942738cc1c983890c7218dc94c8e0f055608a4027829f1426113c8f04a139c0638ec70d8e170afe15dc2c28e250a5a13bc26c84ff1b1126c61c9847b071224f41578f3f1362))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c4857f0aee161409986c523ea3e8c0c68011233d201604188051a8e02cc0e0805b0c4e495403e8803100246e492284190d8a37cc4ca8f6e958709d407b49958b6a18049238465278d243e2468f5e900b00dc4ca45d7827a467a2b6c28b01ed11ee02c8011005e28221b7d3ed00f9020e04189c506de020c2eb8cbf08f615b40188e6e8adb02040298ec300fa200435e909d053e020402986291d8601bc773931f1c763d4a23dc08100a63b0c7318f2d1f8600c423d40838bae32fc1b780070cd6020403785d700a63b0c402856d1cae3c8476a803100fa200435e909d25ba0a640418f928adb3b0c04080530bae0dbc03780070cd62b0c402856d121e020c08c8f128adb189c07d81c9006201f492a880310021af4922856d1d96427414c891a8adb189c20c85b507e2001c335869b0382231c2838c27213a236414c8197010637e42b68f76984f1a6c0038fe326ca3cea402cf831cc63cb477080310c66234403e8fcb100220140414ac3800e19ac040836f00de175c5618c2719b23e0c7968ee111a2020c7e54cd98bae2b0c04080531d86336442b92cd0fb601f266cc5d706de2b0c61380070cd60204037808319b23c8476a92dd1f253366040836f00de3c9476c88d11f51309e14c8f7b0102014c7618c271cc63cb40188633273d309e04080531d86396c792803114064272561cf9b08723dea487ce631c8e3934739843911a10dbe2eb836f1f063a1c72b8c271012200435e909f1e410dbe003836f0c36175c56187db00ee020403a86270872014c76181c900fa200435e9245083213e466c890f1cf9336621c808100a63b0c03e88010d7a200c8dc8cd8921f243c46c4cd98872001c84f8a1d0cd61a3c78e847719af18049234ac38102014c7618e631d2200c4561807d10021af4796863311a50dbe1c9838905520dbc03b825a997f2b0c7c18c27887e3d6a561c4391a9127fe73d89011e1d2376252925486df01dc2eb89ff24be3b0c0e388dd158a309c65f83a71afa0dbc2198cd5095e337c66b8fdb19b1237692f82b9168121ae15c8ac28baf0e24040807107260aa4039805300223b0c03b800710d6097c44a85d711ba3a643628e9091bb37c440086bd138a23749dc8fc2938b3cb43628f348baf1f6c6a185d7087e3c7476888dd10ae4b344e245d78bae350e748843f1d05175e7318ee11e5a350c01880a10bad1f7e7458ed91cb63c946f8803101421f7a6f8c07d1012390a435c081071201c41c982a9038e21ac6f8944d1c5e309a733d1bb0f6d38be6708cdf0b420eac8a191b30f6d37c61c4808100e20e4c1548895000d27fe0a681d090d7001c040838900e20e4c154886b112a5132457cf25053a3a2a435c389010201c41c982a919b117f602685fc8fdf1fbc9534623889e1e4432f45fd8c360a2c11f44a3810e07ce0a28080831b123493941698022011404040bd839607342f785f10059020e31d86b8800f17f47cf80831c5e111c7c384531f7e189c2288fb11ed6001c785860f085a072c0e480bd110a46e492288e3242a514c94d8ee51fb21db403586231ea102f62fe8f9f010638bc2288fb11ed6001c785860f008610b40e581c71ffe48c42678ebb008e061a041cf6b000e3c2c307804304160fbc2fe842d1f3e37c40e080831f0e016c789812d031a200c40092cd237247bc92288e71ffe491c2cb81f30a72113c7df86272536495420c8e25044616d423284bd0de621d49e388af017a13940b487e483e73dac0038f0b0c1e010c2fe842d031a200c8dc8fff099e200492291ef01063e1c03b8fb108ba4cec4618fd31fb218543bc86d310d61c3a0c6cf13025a020c7c3805b1ed6001c78580430bfa10b403e40839ed6001c78580430bfa10b47e7807f01063aec0038f0b0bfa3dac3078043085a071c40191b923de4b8a041c0071e163e7c2fe84451f7e110c7d88f6b0c1e010c216923103e6223c029805510163a54a228082800f0634008804d000d06367b585fd085a3e7c0c68fbf08a6113c2228e2f1f623e1c01b805b00fe3cc44008fb50d7a27fa186c76523fd06362fe8f9f0aee16140c68e2f08a20c3427694431f3e17f40c68e2f08a23ec41868fd30ece3dac2238f870c4e128a186c5fd1f3e063471784471f0e189c2288fb11ed602747a8876d061a128e14b8eba861b072c0e3830d030906367b58601042617f42168f9f0396071c0e6803709463e1c1fb8443005a3ec402981f31d7601fc40191b91ffe4cec267818d1fa5128e3138f6b0c0217f421684a31cce202440086bd11a63cc2733c0b30bfa016c3138f6b006e0fbc2168df103823a54789812d00fa49540408803100201bc35e92451dca3cc49b886c5255e141c2da81970ad9128e02d8f6b006e17f42168f9f038e07340e48e6709463a5409e80f108ee491c0938f31110a201614c880489473dac2fe842d1be20704099805b006e01f492a88031002128c24f91b9248a4f1c9b845fd8bfa3daa2ebc5d72785201635e82488bfb20147a180531e6217f471780371fbe3e1c3198fad1f3e0644a2c80749fbf3cc42fe8e2f006e20147a180531f3e0e4c1c4807100e63a541548ee5053a04cc03e8adb100205242eb80a11ccd3ed60298633064e3eb6772806f264e3a527bfca0311a520162fe8e2f087e10cc01b843d1f7e3e1c7d888051e16183c7a18f311e16) (q (ReplayFast.packedGroup 6 0x14c039836f07120e4c154944d142a28641c78ec300fa200c40086bd102a015445b8e4d1cfa3b2c1918799066a358a02ac5890afe15dc2c28e6b1e6a47d49f98ee68007001c04181c1017a065c00186131eb601540408ec300a601f4401880123721af479088b71f1619ac31a86b905321a3c422824880ab001c0e381cd091a063409e80f7025a3a1c14580550ada3bea05ec003017a3dea2b6c03500fa200c8dc81c7039a38942e993ae817b15b44028603017a016402a8e7c817b0e240e083930552201405e80830c721ae43ed48058106001c1c9838900a601c415487db0fbf18e499547db900a3d7c6ff8037140515b600181c101023b0c0298f7b1cb601cc03880311e4a3b643ef8e8b01a23d1a001c0030fb6000c01a80371dee001c0e08003006e071c0e6828b121e03da0cbc035006e071c0e687db1dee12342b6400380b6070400381c7039a065c0018819091a063409e80f7025a09d4145807d100249144ff8e251d0624047b748198006065c1c9838903920aac7098e8b10323c92001c197000e020c309866b0d1e1a44246828b0006001c31a866b0d720a64003848d08ee016c792890f07ce45dc9d7400380ee000a462c02124cd065e04080070106065c462806f0c6a19ac02d8ec300fa200492286bd0d721ad414c83e71d96231c3e38f3a918b18d4335923c864702849f84197918a016c761807d10021af4041891b00b63b0c03e8801248a1af4040806f127a10640cb88b71e4a3b2c22785011e51065e02d8ec300fa20049228081127a106403786bd1006102c1f88589038e15dc79a8dfb1cd63b9c10688d926da113c0cb8f5309260c8c3f2825128c924f631586331e69231602d8ec300fa200435e80810106001c3968dff000e020c040872d00b63b0c03e88010d7a231448dc40b143a51341f348c587260e240e488c48e5b007c01086130cd618d42fc86570d6a0e3c2c2872d276e1b7a46ed24723564902462c2ab1235174e23b8ac2841704ec93741c1841607040088081000e020c309893d00223c747908433005e3cd42e9862b1cfa04cc46e420b83820044041800700b2082c6f488c50ba651344ca88010d7a22dc12486331f152656017807e918b004404086131279082e0e080110102001c041861300ee082c06e88c5127b19ac2eb48d38c663bfa462c02f0022174c745881980b204cc03e88010f4f1af46ff40dd802202040268613091a113c06e420b80220204026861300ee10b425a848d01bb478412b879d1a6e179434980dd041512d67af84331ef5082e24684b483830044040808300ee001c10581c12636012c7af8eb114260164026802f25b6200c8dc807b27763e5a2ebc68f01d61a4223dca9102da2a1a105c08300ee001c79281c18c720044040804d0c26072c2bf85850392111490390a70cae095c3c3835d0f3a06d4298408380ee001c04181c1041610fc641890f08f600440178d411ede174c74181330a163c7223dc007038e07340c680f71e3a04f413a828b0c523a0c77b88d3006a456c462420b8382020c0038f671f36082c1b7c1490319082e01b80110bae31047e1850b1e5907060e08f67006e3cb43d38f83041600442eb863300b201f423d88191001082e0e08f2d00b2020c7b3803700ee001c105836f00fa3c1c401861b0bfa0a2c12191b904be0c0c1828eb713be3f1a3d3c1c11e5a01640418f67006e001c0e381cd0f4e0044038820b06de3a4403e8f071006200414591b90d7a03dc96b884588ee466a3d3c3f70382020c0e581cd0f4e3c1c3f9c213009a00b23d3c08303823cb402c8f67006e175c03e880323de46e403b81c70432183c1b7825b1ffe088c0258eb702da2c1a2ebc12d0266467c748436f9ece183c01b8007038e0734105807d1c4a200c13a91b9279a03da105c12d031a3e6a0e0c08300ee001c0e0802f006e00d4019820a83830704041800706de175c003890f0022014c0389273025a01f478e93ed1d050dbe0e08083000e0e4c0e38389039a1e9c008805300e20aa41b7848d112a063407b812d04ea0a2c03e8e251a6621121b7c36f1e491e9e0e08083000e175e3d385d71e4a01643f945d787260e2444a85d705511fce31487f286df3a2c099836e8fe7001c1c98389112a282415447a781061fcca2687a700aa4c04422c8010d7a42744e2480582663a2a3f9c0fb0f4f1b142c4857f0aee16148fa85d71f45180e09d81c924dd082e77b8ea90c3617f414582430606097a0e0c083100a07040178037006a001c0e381cd121e03dc1458ef6838301dc00381c7039a082c0e0812d01e2063407787a704ea0a2c44787f30005070610580070c06016c03e8803237207043d3c4771279070602d807d100647bc8dc80070166071c0e680f704ea0a2c46281c11ded180e00381c7039a3dec246818d027a03dc74382750516015477d807d108a2312105c0070cd61e9c10584770c0646e449eccd7121d1e9e0268011016601dc2c4857f0aee161413a8603237247bc4628efd1dee07040998e7b127a000a301d25926a1082e026804b0166071c07a812d0416200c92c807c8417001c8f7820b1d523bdc30182230d260bac30c8f72841746e400381c11d5a277c7c786190d25070630083ef0382016c313807d24aa20049228419132a1e9c3d48ded0416235a3f9c7f3118920160418805025a) (ReplayFast.packedGroup 6 0x320e2ab818109e531c6117826098831684a084c27915616848c5941095c32b3c19b4adf871a0a5256dc6e911ed2b3e398873b0bf12b261178258958b089c13043338f4a0cca48dc5a5123515fe218857e83e718cc0f94ac38f1a1f4a55cc05900fd288e21892b286d701641b549058e0a241250ec3c92719032e2ff80ca9433016c77648898262222250bc5bf226508761d991a4807f00fc10e4a1580864cca509c041246128262a690a4901b017c96b47a987ea203225fc3f5097d19a63d4866884cf083c133446d87e611b22cfc3a70b3d23c62df88f0915f0f14457473387561cca1f3c06707cd280e2cc93aa93ff10f499d49df8082277a47cc3f711f1231e03288c68b13186c2c444a385fa128a13cc25304f127169c991a3228526c60c88530932b0f743599192927b16442e5459f8b3e510248dc5fd0c360904487c17f03c5241616781811c9123c61e587c091bb0eac2d0882f229e075489f84d291a7064485048af8b6e400244ac59b282121ae2df914b123207a419087c08e5b167c39648458b621722410c3b3038e0384202857503c520662d685950b9120468d781e8900b028401c88208fe716cc3d285cb0666232434d914b24f603ec0f547df8b921f6e8d187c08f4f0f54154437d871a0df4113828e8f3b0ecc84b83108f0f0ecc1b18227212e4692399c5a103ad1cb606081d68c071ccc9a645d387be44b22c4c04d0516090a2bfc0370c02189c03f8905100620048dc92451ffe14fc9b8456d82764b8225ac5bd239a079a251c15727bd0dbe02c909c864718dc3c2865c83ff01ac8fe41f3a42a4d849b641d1839607343f941978a3e1d420b4c66b025718f435a40dd8c324bb2065c6250eb6191a02ac06f0255000e00180cb01ba07cc036814b00aa3dec7af842f1f2d037606581f3010e02145a540cb832e02040b48007096a032c2169273039a071c077827508ee03747af818d00f5065e065808903a1032e02a80cb01023b0c0cb806d1cee2a5a0cbc0cb010201b42bf858500aa01ac2978389072601a41548ec3000e1cb4a26819704a62b120cbc08100da01a41c4839305523b0ca26832315b62b8456f840d1af9032e0b48055000e071c0e680dd01de12d413a80cb2532014c036807b03fe39dc31a819683ff07340e380ef04ea49cc23b818d1ebd032e0b480cb01290636307818c819705a49398007039a071c077868b04ea03740298069247a065a02ac00300aa01b422581fe8107039434740038006032c1b78e1e80ab000c02a80cb01060dbe0a48f12810701540018e1e80ab020c0ff8d351ef634d40348e8b0106015469a8389072601a415481c909463b0c1b744a388623d7a1b7c9b1010a2ae202ac055000638ac69a80551f3507fe940808081070154041845102d23e6c0038393071207fc25184b5010201a4154836e896b071c0e684b486df001c0e381cd06de12d614580ee86df0204761808900d222bc56241ff87260e240ff80811d86497c043808900d221ac1548ac483ff10b40a281c7039a03c423b80ef04ea3d7c300818d00f5070603388d2831b010c46e40d180ce23c2041c0550006386c715845b0c4e000c065842d1c2e020c00181490195020e3008007091a071c0c680f5005e012c02682751c06382c05e9333109647bc27091f311c638dc32386190eb2020a02ac00300aa11542278e1e8107010c30793af1ffe11dc26792ec80ab001c5118007072615fc1c4838f0b0a0aac041801100a60344034806b289a07040ff8323010a429c32f86370f3a1f3c19b853700a90c8e761839307022b3c5628253051907fe8f082531a6a36220e0c0830022014c06881c7039a07fc13a81c101dd07fe00380830022014c06880dd032e070604291e0832f001c0e381cd01de0a2c03d8f5f017a1e9c42140dd828e0632068c003000e071c0e680cb1c66383c45b8e171c3e214424691ef01ee09d41458e0b017b010c30792408107000c00380810106011406e8e1e8107001c3098e5080ab07246388ce319ba336c6694003800e020c00180551bd210b4511800300aa37a40cb80bd053e03420cbcf2108663c72068c00300aa12d4001805507260e2415580070106070476180bd032e03442198f211e26016445b8851102218b4216861300ee15fc2588143029211dc74387970102395c06780a10cbe195c2af80751afa3c0431b81b304a21a947c987cf1e2e0c7c6b840d19eb6016c78e83e710ae226449e81c70392511c7ad805b085a3a0c252841b09f2426205ed4511f1501560418077000e0e4c1c4805501023b0c039807105521f7ca2680bd029a07fc7928fa300ee05341c48393055202040298ec3071e22dc42b92cd01a20cd456b8ed9063a3d1a068c08100a63b0c1288ac900f102f600380830c72000c21686130cae02f478e843d0f2e3ca205ec0830006070402a8ec3010201cc038800707120e4c15487df032e184c31c842d0cae02f4029857f0b0a1e5c06887870a624aaa068c0d1087a142c7b740d19dba03447a540bd9cfa142c74c4055800610b4041805500a647a202ac05500e2180a02ac1c1000610b404180bd2762015205ec007006e065c7af405580aa3c947458ed901a238ec7a34055800e07041b740038382001c04186130726072c1c481cd017a065c00183f70c7211149ce82a90cae2254a268a17005a))) (q (ReplayFast.packedGroup 6 0x46be11c831482eb05d43e151aba51e01bc15651a58b821f3a8cfc3b51bf20604852511ba8020f2c2df911aa3370c3c850823ea323186c34851778d361ef23e2c7250f8945ae167870315c1455e3d79342a2a713042a8914d8b4613b27b5c9191ed61e941e181c522962464703832501f6068c13182aea27f06b40d3802c8e630b1439851338786380a192c3c50b7e23c419281e89c671eb4719512d8096013418a51078b4647e2056c0ad27a942ee707809481d3169c1da80e894b3296452d802ca14f1c1474150978e0a169484b50a5a1424ecc18745358b7e0f2c8a589190a694286187861d0625427603981baa12f06047ec50018b3a1a0c3dc4fe3845e0c427efc3e104113f6e0bd83129fb3154c8a94fd380d2024a7e7c5c303e93f2e39b83389f8f168c24847318e622dba7e1c5c3036207d27dfc63f0e9d3aa67548c409f6b160c2ba84ee9f6317148b84f8f8c6a3e3a408c71f097a16e62dc88109f5b1b343f748a98b7622a23dfc069055115b62b682a887830f043df4fa9876608cc7984fa38bd217bc35a4f9f876608cc7b34f9b89ee011c00e81869f2f0eac3964f6b8d3650027a3c3ab22c51cc6163873117853cb6263872f0dfa398a398c3e50e613bee3c587d29dc337ec3c187dc9ca30f2c2df8efb28013466229809a8e631cc47b54c778f561f4a4f9c3c527a51e1e218901a8e630fac3c3812d0e62089c12b82591e5a0802398c7c90f0e1cc409687c9232609a415489f3004230241d987d30f5631dc0e38f0b046a0a3c146861925a131de13482a900de319463b8cf5185e34641e183ab1c063b8441d49f38fa609a41d987ab0246467c9378027051a08d47854731825a1f4439889f3181534461e58f4693e72ec44f98b388e630b3c19b873118c927ce1e18f468f0f1f248c98269076604b44f9835f044e095c12c9173051e07e4309866b0d1e1e1c3e9848f1ca127ce1f587c904d20aa40f789f318cb0b3c19a49f38f9207e40e49193181231943e987ab04d20ecc4f98c2f1e16344411a868d051d31960fc87d11762302c1e28b1b17da4f4c6324e0f80d6383a7bbc0b31eed3b961d585a11dc937fe02280928f930afc5c347538ea61f246ff4f938e120c42796cf2d044e0ecc7cb821d061e1e2c30a81db030205dc8b98709042a09ac2f385f31f253e5e7968227042e0e34168837d22e6184c07681db01ae1a3c18a85ef0bca1e2c7c9c02d0112195a79dc06b03691e1e79682270caa192c328878b012a08743c38e6f0036008400f82d322e63cec0784731859e0ecc76c873b0e7a1cc43bb83132522080446281c71db931962d083ab076620b448591630e6631943db816301660c4c33b838d0525243648686591f1f18dc3e74f2d844e0ecc02380451e5933662d28cd89f1718dc3a74f878756458c41b93b49e9716e41e588af033a3bea712c3c71e9534461d581cf1c4a462c6884f8385f20e627bdc57b03e93dde3fd87328e2f01a438b4f73859e1cdc19b4f6f80d606ea7b5c2c717853d9e022828c9e8f09a4154919301f61a6c7a38e069eb708d43ce4f5380d6499400a81ba90b3010c42c4f51808e0c527a5c6a71c5e3d1e8a394009e170f747854f438b6e287279dc68b0bf13cd61ed91649e63039c1464f2da2e60e341874df98b4a37e278ec2cf1db23c72794c2d102aa0c3a792c39f0f693c863a487ce8f7f1c6c3df4f1d859e10141ea87af15c13c5e11382909e1f1acc90c4f0b8d661ac47264f078e0608bc18a4f01894a29a277fc3dd0d660aaa77ec5bb220d05d66be892282e3107c299400582ea00140b84efba28e07a229ac8f10a6a07a277bc5710b021262776c2171cad344665f8d109dcf50048e78e069dcb1edc8c587329dc3453c41785a10e661edc05986772691125e2b784969dbb1ebc13683989db30ecc11a8703062138be2df8e2e9dab21ac6be4ed18c86097a724c0ed1c913b2e1e381ea9d77072c16891649d6f16841d58ea903a93ac632787030f3d39ae08f8e6a81d305f40744ead81fe0f1c6a3486990d2245a754d18b09a53a660ef80ed28193a562d4858a9d231c241894e8b82ee05f40164e87871a0aaa741c3b5250539f61d9838d05f20a3273dc5db271d39de1c6837f072638ea739cbff033a2ce2737c38d06fe0c42735c11d0059398e16986de8fdf1fbc4ef4e5b86220c4c027823e9a8b1a146a24c658dc21c143da84d30b3231922aec7350ab9395e168802c9ca31ac435983dd0f5607242e291711c9b0ecc8b2917b05a617e266dc5a319b613b2102c3a90b4208146204e498b4e078a6f6c7471bd9391e08f82ac84e711bc23882729c870f743d587470e8238ee8bd92bd073132761de83b9193938de46285f9004e0492719c2d3073138be07f81ea95bf2b7c18b4e2b8b4a078a712cd110e5a30ba70fc26b0249386e049845a9c2f49942e94e13804606ea707c0690ba5382e230845700da46f2701c1010b7a07aa6ffc55122a90bd617a83989bf717141ef87ce9bf306040f14df38766169c07681e306060a426f8c6b30bf10a5617a82949bdb1d042fc4de981864f0233ac26d0ce936262ab84f29afb22041f14d4989a6058c37084f29a8f16e40f54d43877a07aa6a0c3b701da0a4a69bc6b10ce934d61db80ed22f134ce0ce8cdd8b7207a266dc581092133661d9818101da078a65fc68327f9) (q (ReplayFast.packedGroup 6 0x3bb418b53cd83964f327adc6151eb54e161e489c6a56316c49c285c890cb1c1495394352562219427954cd97b2150460254cb96a2151c5a5419f8a9a067aa64c3a90f69531e1d381d6847308e430f4d3f874e34faa62c5410a8e29c2a61c9bd13821bb44df546981fe51a2a60c5b3249552fe8c593c8a28b2374399838d228952f616986ff0dbd240e1de89029d9703fc7654fed826604c47f651c580360044077503fa38a172a7f9cc0f0a9a2f627f7cfef1fe604d481f54a7a94e2a5aa5dd00708624022a3ad47520e152b687f9015295a40c27f7c13102663fba3edc7db0b954e169c288c8a9731c1427a415982b2061aa58c213296152de1df8332a96b44b493a4d3f875634faa59c01505a205ec8cd4df9876a37e2a47d48f152d4836262920c91730b4c45c54ab830e0c5288ac39d03ad43fea5590ff08664452a58c215051d52bea559015295b10c480e54ab887210fc87354a98b26163c53a54a78a8e2a7293fd12d24fd529633b8002a94709f413d9050a943185430b8310a93f164c2c78dbaa93b2efc29d8bc0a9372fec29d8c0298af16542c8858f18ad30fe46e8c3e8fbf16c43ef54998f1e0c5aa4bc3b51dda0c4c18882131d1552562d38490a5874b0c18a54938426095aa48c5b30ffe079aa47c54d15455236116805081bf037c016520d85a2483213bc61b04ed504e2d9941303cd522e3838310a913164c2ca859118b522e637f88b8a43f164c2c88afa9fb7487c5514cfd958e335415d8cfc98cf1bfc7ed47cf8b2616542c78c6686f70dec3e75487905e075aa42c82f0b3d520e884911d08724092285c0370a1552061ec874105ad025e0368049012d47168e281e8a8ff16cca0981e8a8f7152458b42ffa8f6150c2a48bf485eb0bfc17a52718f560b3c938547d969615345ab547b980214ec5fc5479871a0dfc18b4ca58b2616446525477876a071c72bd17b1cae0e62a3ac1332049431e150829d218d3e4e10982171f2551ce59d854916693e4e2fa85e31f2551c62a48b50a8df16cc1de946d8b9647140f5546b8b662302a34c3c7289d37262c985910b1e3722a33c0e1040d517e5b8854316d950562d983bd282928265048c010a822f529eec3130da63a468508e90a577228c2e64e138036384a95cc3a927b93b9e48c914b04d20f5477346fb8df64ae2389c1c928be07d211ec23d0e261252110c3ab105e453c399822101664f628c0c6ef257539ce8c087b69bbf39cc5d84da38c264662385c61d0e1536766ce8ddf1b4536763778d9ca8cb0d741b687a6a8c7187438854618c36090aa2fd45107314c4e8319079262641ca783c3631e0d517630982589e6308a4798545186625142a2dc04524e94da60099368a8b3004c0088122a8a3056c36dc6db05b530760e181c5183939261db8e48921f16941db80e7121d4cce99991be8f8b0f143e24e2f879238ba8e5d1cb227951362e192e4a8970f5498f4d9d8dda36723d9c6850f655126027828ca88f07bc2984d5585aa3552a22c20d267e091aa20c39f0f6d503639784c70a591b6631f86d884cb09941d087e88f671bbc3d947b9874a1ee29ffc61b04b1372e02681e29aab0d7494742f19076217c1784d459a8a372c3438d549a8b1a0c6a253d784524f5a9fec35d066d4fce2d18498a7e302bc23a53ed80460074092482d8e6a20b29f5c89d0e514fa62d184f49bbf1bcc6ef53d98cee0a4236bc6d70e154b661d592d8a7af03ac14653d58dba132416d531b879e0ebc98d42d785ae0cda9e9c3d51a214f3e1ea919282eb0efc0ba44cb89961b7a9e6c7ad05b20e629e5c02301e14f1e8a589191dcd4cf600a92748f8b16dc3e25163a2c6134c0b1933ca7870e9465f53bba5c6462c50153b9a5a235f29dac21304b14ece11480eb05214ebe02280f0a7570b5419c482d8aa64b92171c90b105a0e8c8b182e309a54e861df939d86920f8a9cdc87b12324c12790c3d91e414e3e37386f10bb14e360b686f305e14df631c85f8a6eb1aa42555369802204927e1c3d71f854d963d382ad26a30e349f4534d8caa097a9a2c3d506b24d14420892111e2500438a869b28114d161ac83cb0b7e381c0f4934381f606449c1533d8dc23f6299dc1e703220cec94787c71d0d4b461d592d0a667131426182da815b0a94056532f86da0cec0f787a6a65305940b587f0a64f09a48bc828f009a4c9630b8240a6431bec45c531fa296246429a838d1dcd4c6e13490c9123a20ec77353018c2e0a42976c67709291c0638086fb1be14b8e1d1859b02da0752970c3b907c543261d585a1105e453c8644ee787963b9a96ccf97231632fa699c3c31a6546263778ea8a1931ccc8c487b69ff716848648ffaa5af0f1499e4831905e0752176c83110c20bb2968c82f229e458c17484d2a58b185438552bd802a007404952bb8b4220f295cc7010bf14ace5678781254f0fec27652a1809a012c1875299877e4cf26f8c6b11be14a0e0088186a4d703e48cd52678626013c188525f808e095a92ec027003203ba92dc5bf079607a2435c3cb10d5381e1e58e06a4b3060c8df52538b4612642c084f495032a043528a68a483466c024830e8a97301c5fb854b17a548f695b923ea46317a431d942d0059481e13780d9215547e630b8615062947de34d80fb055947c62a884c1237d47860d6928ea39f186434851cd82fa) (ReplayFast.packedGroup 6 0x3ce44ef8ea503fe055429092ac80c34f142154001849e292c8ca88e323721af43d785870f5a0e5c2be85750f56084c000891f00c20fdc31f833d0a5610ac36c87570122187418d88eb1e563c7c9758f3891d7427c123829911d63a3c74292eb1d39018648f8001049e292c8ca88e323721af43d787ab00c2019ca9091592a320a7c35b8f8caa33091c18d9444a2b30e543d6838b0f560a6415582470c760c6c3ab8f5d0a4618047ff8f81099e1f8c9758eaf22b23e42030c91f072a0e2c03082ab0c761ebc211c7ab0d6901867918061084639fa48fc24f14961af448f95192a423c8c0308e7eaa43427c0338e88aa330e441c58337027e213248fc3910716093c19b8395123e36c41559445827e23b274dc6770f6136c61c8838b049e0cdc05b80911099247e48f824f14961af40248db1213e3a7c18f8e809b633c9c2238812923f0e441c5824f066e292c35e87af072a1eac48f82a91b62511484f829f1af63a6aa22c7af0f5639fc1508d7b1e6d36c612393c51ac5247e1c8838b049e0cdc52586bd072a247c1238db1055602dc9e2c4471e4d36c69e28d62923f1ebc3d58299123e3cf414f8fe51af718f435f491f85320e441c5824f066e45743d58dab123e4f1405b8db11af63cda9e2c09111d936ae3b187611e99247e1278a4b053e0a641c8838b066e01ac412891f01220fdc3d787ad0f56084c0928e1309f2107439585f90d7e1b3430e8fe0923f093c14f839107160cdc07d840b0f5636c46d585bb0996247c3fc84aca2bb112c8ae4d7b8d5e36aa525c8e1110a093c1298049232a3d3c7978d7b1f0a292c9ac88d11f5e3b8c7ce845110254ace3d787ad042617e47b4861d13be3f22525c253049e23848ca8f2f110a35ec7c2863300ce01241098fcd278a092442b889911e613e4959863b1ed2511452552b39e5e18cc033824910ae22644798f4f072a0e2c1c882ab1f8a03447498f9d0282049c0f783351dc6140418e8faf08a2358a525c8850f5e1eb42ba87ab0e9a1d5c2fc87811f5e1ddc9598fc909ae292c0489518aa3f23a415455199f5e00ac1ca838b0aea0e44370860b13be135c97592a71d72100401e8a21031611dc73282a9043a49faa22c253049e23848ca8f691e5e22146bd8f850c66019c9e2824910ae226447984f91f9a01243d6838b0aea1eac1c885830bb61874117874d0eae3f2419a89df1d7205540c5878109d94f161298fcd1e5e1ebc3d58299053e1adc7e24d7b84a63cbc3d783950b0e0e5c2be838b0aea160c10983f71ed24f147e686d9067a17ec30e822b1f5e13b47e484d725d6100401e84771cca3e74964844705523a4c14e8d7aa78b094c1278f6907de0fdc7978f4f0f5e1eb41c587ab0722084c38a8631063e0cdca8c85f90bf6186c30e8fc11f921d7c36694451f8a4f14a8ec2990d7d4f16797831f0c6201b41238855113a4f143955445853e1994a2255199e5e0c7c1ca838b0c7a0aac7e2829f16f146568ca950d8f5e1eaca8686c502563d52a86c3f70f5e161c3d683970afa15d4109950d0db217e4310863d2a32546e3628f70aa33180436286470ec63f92a88c6c51fa1543630d861d268218a4799c6c71e654d0636392011fa946563d787ab2a1a5454a8982992a324d048ca9510a68348043d5951b1eba3e449a08ac31f01546e90083e710ae226447984f92a363dd43d787ab0d6a18ec5618f7926b23d92a8dc06724021eac30093412a0623f43ac90611f7a2b0c7f455198f563d147a095032a2f1d643e955158c4e18a479146b78c761adaa89c7ab0d7554467918f1f1e7a1d8ca81550daa1a543e3628f8caa1b189c3628f551e6e48047f08f710f564d045618fb683830a7c0e04901a48a1af484f8f3712023c8aa85cf851ed210cc71655098c0217fc7ba55078c6620348ad80bcaa0b1a0c73355038c0210c494d425b8c6a096a37cc4d70c161be2a80c4ff0c5e1caaa7fc2f9269d53f63148646a9f70194286841aa9f31de494a54f785d21fba8b4c5a322d213d2a7ac6a7066553ce07f94eea9e30ea43428e669e171eac78554ef8b66164ca3654ed8b66399aa75c3af2191063e417914f1146063c26954e9806e181c7ff54e78766459476e86b8a9cb01ac0d24853858e0d42409c06b28ad033e40680cf1026214a916d22d11b1538e0189390a9c3016403e54df825a12da479c63311e52126868842f2199088e4248222a1970b9c87d5009a1a6432c21e9008a00f401c2179008a9bb16042b984eca9b7447c89884d721ed53660a284948fb716c43ed5283803a4a0aa6bcb23169e2a2c0948b5aa9ab07f40c353bd83aa0e9c6664adf8766089c56f429587660e3414a53558b42171c8d984d2a5db232c417914f0e66379c05992ec89c750f434787af26a911e62d8839f077e172c46488cb11aa24648a78881277a1ed41f187150dc20d043cf43738a921bb42ce87a3097a16b49f288c9119622c48a784e30f6a1ec41b9847910e9534e47788cea9a31654543530587964c129cec39b2739533e085913aa65f16b42a185c89ee70e8c0ea41ed879607b277ec359265d34fe1ab8f728aff016c2bf4c838e0a320a69bc39d1a7d24161388d3689970f2477e4393876a241216cc2d909950e061c980030cee0e04149440780ce101a3f9c3cb0fe5422e325908a89bf019c26f4e678b26399aa1ac3b51d16)))) (q (q (ReplayFast.packedGroup 6 0x320678d87af072a1eb41c587ab0bf230fc1558f55147b0a7c51e81c0987f1eac7d14a4b872a0e2c3d5869b053e07041558a3d8d4a28a251cc7af0f5a084c1fb8a351e9e185c9be4a3580023b4248fc05911ce4b343c2490188fe491a475c7af0f5604aa474c6b51c6920563ac922f1c511e1621f93188eaf147c3ab477b887210fc7ae40618002097c030872b8c9631da1a5cd6d1ad21c646b8406184260e441c583350002097c30b80610f5e1eb42fc834b0a9f1e5c63b4479863e0cac76744099e363b3c7a288d11eb10d2e1fb839107160cd404f834b0caa11e470a8f1b1d9e3d347a284091e8111e62be858307ee14dc23c8ecd1e463cac79e84ff064228d223cc3f7013e15f42c1853708f23bbc76f93591dad11e61fb87ab063a28f451a8a390e3238f47ca8f791f7a102601b8326869715f42c183f70a6e0e441c583350f5628cc5268a51049f1c947ac8f3d063a3bba04fc09f1c523e042198f64813f027c70c84371eb9027e217843d1c3901863d787ad0afa1eac31b87570e9e17e43c2943e8003093c000842d00c20d2c04f8fd708120e441c583350f5a15f43d585830a5e1d5c31d950f086a11e2204c33d2a2a0e441c58335081210c47698f1f1e820c742a787811e3e0e543d6838b0f5646141558f71053e35b22a7c7ad0f561d643b4874f0ea23dd42ed84f90e124aa42758eaa88130e441c583350f5a1b147c6878124f1027e1a58061000210b412787af0afa160c2a795150a6e04440a0877b0e563d147918ed71eba489c300885123721b1c7c4861b0d1e123423b8e59007a027c204472b885a10c47698f1f1e82489c18e850d0ec621549548559113a3aac39584eb0d9a3dd23bdcf9508623de22a7c34b00c20004127854f00da0fdc2168049072a161c1099281012a04fc058802d029e3d841f78edb1e4e3d2472e8e8d00c6489c106803d014242a22a7c06d000210b4778434b800210b41a5854f0a42126a2a7c001069601ac030842d0a9e10ec20b951a8a9f10b4362877b1f6d11e63628fb688531d843b68f5886a31b147d2434b80c200042168049102605067be84311ec104460888431086a3d92088cf8108763d72030c00104a601841298f2f02823e14319824f1e9e00042168049072a15f41c587ab07220cd477185d5063a215c44c811105523a4c0fa829d190235bc6b883cb06960f846b5927d0b260d4429c92b10fbe1294a7d43518b2611e21a5c2531e5e093c7a78ee3063a0e2c1ca8049000210b40a08f8507220cd42ea885523f6044415487ab1d260a746b8857d03ea32042df83cb1ade0e0c1a58fc906a235b4377875f0dda356c3e08d671d0630fc48e434b8f5a0d2c38583518eb20d42088c06902210506129800100da10b402494571f3904363d787ab1af50186216804910263e72000c253000201840a08f8480c300041298a4b0d7a093c7a78f2f00c23b8c92287ab00ce18cc1f388d911e622dc40682990636043427c92fb1f890506000825314961af41278f4f1e5e018477187ad0f560504749829d00be203412292690c420c6c4748fcc8283094c127800107ee292c35e8f4f1e5e018477187af0b0e0e5c2be8575042605047e2862d053e091c214831f0db23f32214cfc50c361b0c7e04141a43636c2030c7af0f56018c9b6831d116e1884122951d1f89000652592450d7a093c3d7838b0f560e44000833500c218a484f842902821eb42be87ab0b063b3c73c80690a9e3bbc40a8ed70a5e019c3ab88b70c763ba240ac63f1db6111c45e454f9dbe15f42c18715063e4d6429882471dae0a7c9148ee88853427c31484291d9e39e42a78eef063e23641238ed7053e112c05b8ee88a9f1eac19e8ed700ce0f9c47988b7053213e497d8ee8885318a43d787ab0283018c9b692dd049222dc7aa8f5905321ada030c3910716093c00083351496491402487ad0f563b3403095151e46485403288c71e56106479e84f90eae18ec4808e7f00d23c9c0a08451012901860008ecd049e3c6c1c8838b066a292c8ca88e523be209402483950afa160c030863f0c7a3cf41558f37064210a47958531242d10a6036844b1ac60a840888e7e80c3153c03683f70f5e1eb410985f91e3e187479c876900c23cf419086cd0e5613e4281842908963caa030c7ad0f561d5c19e84f900c1153e1fb87af0f5a1eac10986210c4a17e479e8f1f0c3a1d5c3a7833d1e7213e43ac80619e56135c2a74001849e465447191b90002188431488eb2a29000652586bd0f5a1eac0008061213e092496082990636043440a863f11d314ac3ab4815a48a1af445b92c10636092414c909f0b0e1eb42be85750f56160c40a87570c7651148fa481589f21064a228e88821b0c6c127810d288a3a02086ca4b0d7a49a4a228e9e80c300041278a4b248a0e2c1c880611e46106427c881511d20cdc08648e98f5e0e541c587ab0c76547c35f4815920223a473f410d83fe3a94791824f1496465447191b9248a3cf498a8f2b021a1144793410d9e3e18040208fff013f133c2ac4061849e3c6c0008a4b232a238c8dc881500920e2c1c8821300c20cdc79e876311d6027c7528f1f052e4574795409f8c7a3cdc1fb806b03fe471ca19841d03ca027c04a812d022639fc150810c91d70e441c5824f00c20cdc1fb80490f5e1eb42ba8583042617e478f861d045e) (q (ReplayFast.packedGroup 6 0xc6c0cb8e3d25ba38241188e208b1310c44ef43c1872a0e2c3d582ab1c6a0a7c6c887251b19091e12388d905320a7c70e810d1c690cbe0b488e10d7a0004030803300fe1d640b78e390eb61d9c71e8e29032f065c18d832f255e38220cbc7ad0f56065c8c28e1d263a38d20b4c001006605a470c416f8f5a05ba0b4c00100c200cc03f86290c0205a471c83c12a06191c70e842d0d8a090c71a43c18eb21d6c1e08e3c88cf18fc28f874c87831eb43d586c51c6a1f541ac918482d300cc03f862900c200043d683050e160a6c40a403380c2091403f80330d7a23840b484390d8e215c966805929c61ebca8483c1019639c42338fd4878301fc01986bd11c205a421c929b0eb2016403086c50d8e215c96694e3113223cc27c87ab078219a43a8863b06aa54442c48e6c8cd31ebc0068e7508cf0a2c8c843c18f5e1eac35a834b1fc905a601986bd11c2215c966807f00c205a4122950900b20f043c284439eea1d9c7b243c1a9fa0dae220843f1ec909163d6824486d3180421f872282d301fc1b487ab1efa1b143638fa502d23e821b4c061053600cc35e88e110ae4b3442891b900b201fc31487af06d210b42218f5d29c61b1c01b8cd71cb23e2423b861b05161a5a1b4d50906d210fc3918647099e1d642b043699eba0c9e121951a8067016403f8033085a10fc21c88b71eba090c7b8429b8f5a0c143ca870a806701843d6824500c201fc14d891f00b201fc47392cd29c6238492288b7213e18a4960831b06de0a647b88e851caa029c19392dd1da601bc0868f5d11e64b9c27c812d23fa01f40198eaa864f3dc43d787ab0d6e3de214dd50900b222dc31492c106360dbc14c86c70c8e1d641b480cb06d600dc1f7836f057e0af414d8059116e18a4960820d29c2200c96691b919ae0c9c391436b8f5a1eac7bc91851ee10da63d586bb1fc10c9e3d586f30dda1b9443b84670cd224741e08dbd06be3692128c6010f5a0c1430e87110e16133c3ac8fff234253f2122c3050f1e1c2a0b7c3050e1501fe3f0832700c209440008e2d1e5e01643d7839507161eac7b4803700fe0aa474986bf026618847bf407f80c209440008e2d1ed200dc3f0872b064e05bc797805900fe091442b92cd29c63994053930c848b01643d787ab048a3f34318824925820a6418d86bf0c7a3e141b4889b1016292ca70436986d623ca122c7af0f5a1eac31d91850d7e0c6c122407f80c209447718f690fc20c9c0b78f2f000238b43d685750f56160c1f5807f060a0d541818fc9230a3ae427a8fcd09c20cac5d6407f806e3cbc02c87af07161eac1c8836900fe0c6c19f88010c761af435f8245853209123f0c32700c209440008e2d1e5e01647e288b710ae4b3498c8f688e5701841288f9c86d713e418d8578864f018412880011c5a3cbc1ca838b085a3da4a85843d1f3a3ebc12182ab1f8a0a7c797838b0f560e4421288f91dc60cfc7e6832b1ae21a946b242438f5e0e541c587ab0c7a02dc15486be8463050c426416f80c20944797800104863b8c0b78f690e5638b20b7c36306ca09440008e2d00b21ebc3d6821302de3da401b807d100620048dc86bd116e3f141938f8507ee18f42fc85fb0c3a1c8c7e484cf09ae3ebc7ce87eb256608c400e818b1d710c9e46883271f9a1e247d7416f825a04d4732816f006e3da20b7c5891f8201fc40191b911ea0dac75c81510412073c0b78f6913be1364526436b83b606247b484cf29d1090e030835d06c6094479780011c5a3da401b8a3d1466090c1b594e10266292c749436b87ee000471680590f5e1eb41098803100246e435e88b71f8a18f42fc92b30bf608c475c836b0e45090e21e8f9d1f5e14843f0909d0bb600541214a3380020184128835d1c5a28f41fb8f69006e3cbc02c87af072a1eb41c58213045617e431e82ab1f8a22dc42b92cd14665384395c43d0e5528ce0968133146528f67168f69006e3cbc7c2950b0c6628f455c8e93101a04cc42b92cd29c12ae6319803700b21eac0378a4b29c2200c40091b90d7a491412488f3053213e497d91fd1f9a3ae446189df149b3ebc3ca8fc8949704b44264a3d9e5e01641ca838b05563f1445b80d110ae3a4c966806f29c601f49ad8e64946723b4749472b8f363eba030c00100c2097a20dc06f02aa41f21b5c4cf250d0d2e3d687ab0e9a1d3c27c831b11d10706905887280c31cac109861714720d2c0e0806100021ebc3d685f908363d7401b8c811e4606443d687ab14661c543bf874d0e9e06c418d836b134a256c47885bf8b7e4fda519cf231f2a4ba442b92cd1571106e2be838b0f560e442c1841b086628d419b8a3d18ee19545288a330e4a29343cb852c947b0e541c587ab1e7a30fc1558a3d1fc928d63bf8c7691d3426c479441b8f5a1eac78f863308363de43bf874d0e9e13e4291831b013e23649b0937088373c7c97488571132230c2a78f64869728d40e08001042638b430b8a391c3a23a4708863300ce0e541c587ab0722192c31b8635066e38f41558e3524d20c7c14f8857069635c444c84f90d4a106a474ca390f5e1eb42fc8e1d1c221ebc3d58c81149623a2640c42d18a6027a51cc7af0f5a0fdc9be41c183823d0231cc63904bd0706000825f0002385451c8f4508663c6c1ca838b0f56084c30b8c810c9a18d41558f55053e07046adc6a51b01) (ReplayFast.packedGroup 6 0x1eac27089df110a491420c8d250e32348219fc0cf089e189415186290afa102c2c187150a5a018c00084ff1186224c44b91b923be100c19f875d13fe4c8c7a093e71d550cfe00082a30c4a15f420580cf089e160c38a852d0c52185c31184ff0806230c44991b900c63dd47ab833f27ce136476244038eca349a19fc03729d2100c19f847702d118a630b80010f5e1eb42ba82130c9217e4462802700324c9443286ab06c215f420585830e2a14b41c18391127627bc3c5813509fe14341898e61262e3b7a312c0cf0c2e00043d787ad0426189432486290bf11aae49d82c713cd18a61ca838b127630fc15f82ab13b91896067844f0546185c03180010c4618a401b8625271600347de8fe90bfa27fc73a888f026a3cf440594e08c533de431b834b1e3d189630b8001271619dc067844f0c2e0a8c00086590c6a1b0c2ec433f8b0615d4276857d081614b47ea8f6d1f660cfc006462380021eb49ed8fb50e11176603180011ee23edc7e88fe5006e181c461889323724bac50985799fc24f6c76044e980021eac5308a8514ee1a0c7b68fb309b2135c75e93db1fa9119e1558d0d0d4e3352067c0cf0002185c9a3806300020e541c582ab158e0afc66a40cf8286033a1e0c6a90d4e3702067c1490002185c9a3838b072a0abc03180cf1cda390415084a51af1033e0008617268e0e2c1ca82af0546018c2c3857d0aea160c06783c123ea3dc44448fd0819f00c40008617268e0e2c1ca82af00c61ebc2c3857d0aea160c0b4865b232211dc310827507823cdc06791f487833f9c1e08e7e85470a8c0a580011a320a8e30b82a302d200042fe87af0f5637f423384af1e06185c03187af072a1eb41c582131c6a3f9c70084e9055638da274c7ab0c921f4a233c61700c600041ca838b268e38d4708840785560f0614f8cd485470f041518e30878300042298279065f026c123c3950706091a151c617081600042be85750b06386430382a31c720cbc32f8659089e18dc2768e290a5a38f419fc4d70eba13fc6ed432f865e1dfc71e432f9c72386430b840b00c61ebc3d6857d0aea160c10987150f2e13b4714852d09ae13fc6e18a710c9217e2151ce190c2e018c00087ad27b6188c7028fb51c521c243ac87791c7a13fc17041698f5e1a3a031c16900c60a8c2a7809e864f00042c38575092617f424842a3854605a4031950a85671dec15942a380c605a415182b39c3a10c470c42a380c61dea14dce2108723df2123c147052505a603182471efa05a4123806907160e541548f271d1a1eac35d8fa5053a12945c04247885a00049bc4169885a05a211dcf611f3210bc7be423180020e541c1823b0482186c149406380c604347b48063085a0c9a0cbcf651586542203fc31f19ed018e1fb87af072a161c3d683970afa0e2c2ba87ab0722084c1f7807f0c0210fc03186d90bf2188431e819700a601cc038806d0842382419f82b31c02384471e8e3506560a8c1068d691aca35c412686ab0e424cfa0cbc07f087e084c031842d087605a470887ad0f5e0fdc2fc863d0afa15d42c383970db238f47108e2900020e2c1c884251c120cfc1958e351c220e541c5819682d300049a5406380fe10ec21f842d0c3a186c2ed860107de0e2c1c888bd26a6014c039806d1c1238447148e311c72380431482431c6a199415182311c7a05a419a806284630834366832b0bb2207c126407f8002043403f8e2d085a01b49a5410d8426185c51c407f887a10b4000839507163e747d7807f02d23f342128ee3021a3cbc19582431f8a065e155829f19a504360b4838b07220cfa03fc4251e9e00041c583911dc63cbc19a84e880c71eb43d5863f0ead015e02b878480c31b1c7d040338d9a53da000c00100c201fc0198e111e3e018c791857f1e56043479e878918ed04362bf8f2b05363ce421f80cb11c623848dc924506d2277c46384cf1d4a3b3402793d080c710fc0868f2b05363ce40b48f3d0196238c47391b9259a0da4267806282d31eb43d5878908cd04361fb87af0b0e0e5c2be85750426043479e86d90c363cca086c43f0c0200dc3d686250ec2514c14b88e31d4a46e4181836925d6133ca318f3880c700dc4ef8ea5009e0c0c0c4818b02aa3b3402b81db00fa04d47274033800200cc70c80330002018403f816911c21af484f8e0100c6387403388b71c6a0cbc1f38299021a18ec71e92dd1c1201bc92288e3237218042189315080e38a40aa829b1c0a162471c410d8f5e1eac35f4063865e00cc000807f02d2238435e86290f5e1eb410983f700c6065c71482310c7a04342fc82991c32187412491e309ae38e2118c033000238d4362807e832f00cc000806100fe05a447086bd213e38040cb8629048e0c6c3c48e3d25ba3824290857880c700cc000807f02d2238435e909f1c0201c421680b71c6a22dc0318e090d6e38a429091da832f000403f8629006601840b488e10d7a091c18d832f248a238c0b78e390bfe065c71482311c3a0f0435bc43b1c310f0671c831b0cd238f436683f71c5246e410687af0f5a15d42c18213078217e470c84ed0c360fbc26b8e3111ee378433f840087830c6c3348e3d072a0e2c31e82ab1c6a0f0414f841d1afd19a63d687ab1f7d08c63d58067086a4c54479936f1c79065e03f800100660184314816911c21af484f8e01048e))) (q (ReplayFast.packedGroup 6 0xc9c0678fa100024f6c7d381971f32135c69186831a1d065e067800127b6013c03183950706065c7ce933108aa4e1c14941979e923e847d3860b0c4e4d0447191b9028e39740a2809300364cd20b7c1890316038495e4147807a2402067c7af060d0276759805780c600043d683830722015c29c824b0c4e027430e93db049a3ed43ac8711060a033c2bf922f052e23847029245009249040a387771d8d051e31392151d4201ac29c840b0afa160c38a84ff0a5a34140b78092819f027430e87ad00ae14e400093db1f6a1c4418280631e82033c76981f31e3d033e04e861d0f5a015c29c800127b63ed4388830507220e0c1098063019e3aac0a392410092204c932816f8f5e12bc3478246828f14e4205845d1c32016c96d8801248a0da44618f78813b092c31380570a72033c205806300021eb42ba87ab0b06084c2769509028e110c7ba864711c2239492291fb242a3b4c04e84db1d5605bc22e8e190c4a230c9b882dd06063de427c8f4106d20d3c2ed9046813b14e42c1857509da018c0008d0308ba012404e414780ae14e42c1857509da092c31380cf0816018c000857f05460b84681845d0092065c18688df0ece238c4708297237249149759215007a3a84722814724c90c3631387ab1d8a545c14b42e189ae136471c81971d890a8e12580570afe189c03182a309ae3d5c71c876d02de48bc77588e1248a4852151c24b2a12015c29c85830aea13b4067840b00c60004681845d02de1eac6928d230c4e14e420587a10afa160c2978d1f09fe140427e84fb1d9e3bac6f5876d2402478c4718a23237210042ce846510b624748be424b80ae14e4067840b00c600042be85750b063da412584ed1f92135c681845d02de14bc77185011a3d092e0678f6900ae14e4205806300024f6c1268fb51d721364681845d0092092a126c61d0c45092e3ac8f691d7213640a592651dc6140498185d105c1002627f80090619065e00082a30606176430d82470f9905be0248001013b052c932400b89fe002c8ff405780c602740b78197049a0cbc7b28f4d0ed237bc2ff86270f42480447188e111ce46e435e9245259a162402b8eb51c523cac0339227049623cc76f831b09f207fa19fc49d10e90cbe1978451032e09342ff809d00c61e8463b87590f0237dc7bc8e3d2a06238c47088e7237249149668056865f093404e806300021eac6858d0d1a0e164c2d885c71192232c48c914f0f821ef41b886c10f6d093604e80cf1f5e3f343c0809d019e3f340b78faf1ed2065c1268f4f00c600041c583911e5e0cbc716845107e23b8c19a93a2865f019c01b834b0c763f140688e9326221af492285d511b223cc771831b09f2106a126cf4f1ed21b8400083830aea0e442c1831309ea3ae417484e119d1065e0cb80cf1f5e100c7e441978f5609343008196849b05bc04e806300021e8419788e311c2239c8dc86bd248a4b3419f824d1eae37d47ba80571c720fc477585d51e71015e31380370e46015c9b88a19248e12f42da84650b2e144a126c09d00c60004109861d27b609347bc8eab06d2114470c805b25b50da692286bd0f5e1eb43d589e91a1a17e431d8f1f1ee2224435783e6849b00049ed861d00c61eb43c68709099e3ffc1b4802f008200f411f8e051c8a17f4126433f9f7a3ee430e87770c450cbe3138063067e191a0b7c4e902dd0936228832e82df0274067840b00c600043d6857d0f56160c7d78f651f7a189c0b78fb90f06093475a82a30bb61d3493b874e849b1eac795806713be221435e9245112223cc27c90610ea23edc18d86a9049905be3be816e8c4b342c68186f719cd17660248303257a062a274c79b18ed04863d583eb0fb10276274809d0242018c00087ab1a1a342c68385930b620ccc1b886c71ccd13a604e80cf00c600047d78c770f363d3c38a838b07223cbc1b7c3372485027638a80cf00020e2c3d58391013a31dc20184510fb21d643cd855707c20dbc7e48e2d1e9e3cbc19b92e9063e215467c8cf323f61bdc1a6441983fa12da1b7c09d0806542463b879b0eb21144090806309d20dbca898f5508323cda274cf1f08323d021b7c29906de4c2c708436f883238541b786bd11c2540a04ec121019e102c03180010f563ebc7b28fb708ba0124274809d1f721b343ad918d0546090475a82dd0fdd13a630080631e9a3cac20cc06711f90fc6024845125950a8e02793be82431c5434d80cf0816190415183f10241100e3c68c768243084c3d687af0bf2231406786c50002006403187af080638b43618fc10bfa1a3c7328135024227a2201c45101310fc630d86c3019e1b147e0433f8eb231da151c0cf0d8a3eba067c0010f5e1eb42ba82130c2e0a8c02d80cf089e0cfc257816918ee19242fc88c5004e0064992886508060fc43c58fb887e31eac3d786b51f6e084c3d683f10bf1100e10987ad0f5e185c2fc8027118a15d40008019264a21943d586b500b6100c20c85d907e318ac1f8806309d21a9434e926314da298c49288930dea2b6a2eccf711fa2135c52a868314e910663bf878b1fd1100e205857d0f56160c38a84ff0a5a176453e86a514cd0cfe067844f0546185c2058063000215f41c585750f560e442c186250e2a14b4314862309da0cfc7b28fb908063ad49f38f4d0ebe34bc6938725066e33da201c62f00b6) (q (ReplayFast.packedGroup 6 0xc9e19385ca884b0c341f886e11316106e2d192a687e325f418683050aae262a186c36904620c144be85a127760fc4257830d064e172c465882f229e3d1c39984d31bce058c05986e10cee25bc4998c2712c62b7c4af440187ee439c2f785e9004e127424f910120d21ad498687c72126441485a862f09bd0fc61b4830512fa16840e187a313260c9c2e588c9119620bc8a78f470e66134c1f88de686d316840e187a307f215bc2d589930b962324465882f229e3d1c39984d31bce02cc33b849906d20fc626a887508fa26021b4c3f90b5616842b789930b96232c8a78de70cee20bc39980b3093225f41828251069f0fc452a423193260c144be85a106d20d3c118856f064e4bb42e5432787ee0fec2d685af0b62299c1938a6e86d325f42d083f707f6155c128845711961dfc2e585ab0b5a16bc2968a66869f0fdc8728f5f1ec20c142d081cf03861e8c1f685a922e216ac2e588c9119620bc8a78f470e66134c6f380390c0a260405d867f08fa21d40a986cf069e13543d484bf14c6249c43b84150fe10d3e28284fb21fa1e0487942518aae0942193c5551ec50c161d585a107f2264c1a783050e6620cc41788371142232c48b85cb1bce15ac2d78677090626047e38a6b211e298a182c0b3069e264c2f083f90be60da4200830514a648ac384832714c50c164c9834f01660da42d085af0b96232c8a783051bcd10062d08a5d14d612542d786770b9646cc6f3436987e2264a1a7c99312fa0da41a784af07df0fc44c0436993261684399882f11960b8617085ca869f264c1f780b3069e253c1b4894707e30eac2d09505197e1a0c2b5848086d30fe49f9894906d2252a1a7c0b313260fbc06080bf069d0fbe2d085ef0bc219dc6f3868f0fa6245424587ab1146172c2d585b30b5e45c40e489cc869f264c2d085f70bde17a42f085f3069e26042d187dd072e29ac5069143119653ac71b8a250d72040c354906a872f16841cb85cd0b9615242d78a62872f0eac465914f211e282ca7582bf14410da62a486ed0b5e4d521a7c3f9093229741a781631f0e3d1c52a882f106e232c48b85cd09a614e437092a6869f0fec1a789151146173429c854909de29521a7c3ab07f6134c84786e109ea2952197ca690756168401580210032009c257887914b10c9e37690fa85470a8c2e44323877e0f8a186c94d0e6228ba183c7331bce02cc182c677092a2602170c5af130d0a8e2d785ad14cd0a5e4cc854313190946417914f1a923d1a126d18b1bcd092e417914f1e8e138426942478dc2058c75b424587f620bc8a78f4709a6058c37084f484630fe4a1584930cee088e0598ee4841b135c26c8eb6832f0fdc21b90e482df011423041698cd619bc1574147885a184c09cc63702571dfc32b410d8c1a010c11186f8819f13844ef82e91115032e1d486850b261eda04ec7770c324a5203fc607028d01f63988aca80c7107429640619b5610a47de405b9f1213fc00640098a5e1d42000c09d00b601840048063000201f47ae8f8507de181c30b807f27ce09147578f9113be221433986210c6a18dc7c68f951e461994366820d11ad01fe004800107160e447a2854f1f02032c06786370c923e5479183370eca01fa067c00900c21ebc3d586c30d6a3e32065c61700c600043d787ad0426032c4f485f881973d141c583910c6e3e541b78f2280fb043404e88eb1f8a01f402d409d80b61b1c030407d8d86018600480611eba3e2400085fd1cb200f403e8f850c02018c3d580cf08ee335c8dc88e31e46545ca7e407d800217f472c861b00c601f470e8f23026a1ebc3d5805929c2200435e88b71e063e3203ec06300020e541c587ab08a64d1c2338f8c80c3018c00087af0f5a084c1fb810d00c23da47e085fd0c3639942fc803d1e5e188431e8fc5053e025c03e8e2c812f04d402c939e80c31ebc3d5812b00c101f6223814b012d0186a8d83f700c600043d78587072e15f42ba821300c2544436285fd0c3639b436c803d1e6e54347f2825101963f82030c8e10d7a238c8dc83f700c600043d78587072e15f42ba82130d8a3f442fe861b1cda1b6401e8f371fca4b7477484251f6e1f8c975857880b71ebc193807d00123df4086823080af04e46ff4041872a0e2c3d582a90d75002602b8f6100c2185c04e860700b601040b18057064e018c000821302d200242678fb51ffe2214447924510164d8c710804908aa4b2c1918edb118e3eaa004c7ad0e121c443ac87910ef21e4c16e8f991f563d2426c800882d3058c3d787ad0aea160c27a8fa7048e138412686831a45018602b80611f39027602b83270f5e01f61838fa080b7000404e93db0b0615d40b784ed099e013c02b832700c60e447d3860b00c23e749f3932502d23a0c7d0824b08fe39740cb8e2100b600dc391888f101601f40968133296a3a32125c7ab19fe155c3e9406180ae0c9c067806082df000404e93db00ae0c9c20580631f4e05bc710805b006e092c72e82971f3a116c6818d0b0dda540c47392cd27210a5e00093db1f4e018c3d787ad0426185c0b48fa108fe093412341698c2e05a2126cd1513d6343c2fc86ed0c92344a125c00127b6015c7d3840b00c617f47d08231048e153c22c42479a06342c26b86ed1f321e5c68442318d8e3e720b7c09d009e000412383030f9a05bc118424780ae) (ReplayFast.packedGroup 6 0x10b401080190131065e8798431223904ae95d891481470fdc051820d0bc217a421686570eb20da41f693b70efe065c3dd812b01460fdc1eb9119222e42e436692e9063e18c41a643d78866441488190b50c5e1b34974831f069b4fac42a419787ee028c10685e10bd210b432b877f276e0da41f6875902560f5c219911921720fdc88b92e9063e1d5442a908323f6065c16e834d07c21f620cbc02b00320fec0cb43d787ee028c10685e10bd210b432b877f276e0fb4095802b004200641fd90e7220a440c85a88db0eaa13e42869081212606ec0db83d7240a065e0cb818a87db04ac05183f721a610cc867412b87ee028c106842d0bde17a42f08437087a195c1b490090efe4edc87890ef07da0fbc212841b0d1e04ac87543ef8bde17a41fb80b515021ad487643ed887a10dc1fb854111b642c21b4c3f70146083421685e10bd21e6432b420da1fe10dc220843d21d107b62e0858a837b10bc21a9016832f13b42d28184814710b42f483f70146065ca5793b72061065e051819707ee10b42f4842f08764edc80f412b94b61a0c53f40a3832e17bc2f083f7014613e4095842f0a82109420d8a5b0d1e29fc341902082570fdc80e80a3025610340de841b14c506f621684b106d104ae81b819709c23fdc267842d0bc217a41fb94af2062195c3ac87990efe083481c812b05ba0fdc80e9005063e48b2095c02b0032062a051c19707ee10b42f485e1085252bc80e90372062182c32b8415014629e453884d10256299c2d7840f0f7629e42c789290eb20fdca5790311c46389c1f6877f24421f4481c88c91196290c53d86cd037a21d48a7839f0cce1eda095ca7d0bde17a453386b507dd028e20a85e10bd210b421483f7295e40c432b875906d240dc80e8e231c4e065c2f783fb087e11dc09590390a5a14cc2d585c10b86064435a90351502028c53186a514ed028e366862f0c16134426e83ed014624ac0de869f14dd028e1f686a50d3a488449289cd10ee23248a5887503da028c236412b88520fdca579031085a17842f4812a887f10b425844158bc217a4216842907ee52bc81886570bde0fec20d84ed0ade1a3c819843f082910a60cb85ef0bc20fdc2178429084a106c3478415204110a62f085e9085a0fdc0cb842f0876407c32b902307f610a4276856f087f1dfc2964429832e135c4c54425a98a29e429e8a72832f17a4216901507ee404421a9017276e40540cb85471325105652b868314f5065e4c5842d0bc217a480a83f7202210d480b865b032e17bc015801907f6106c27984ed0d1e12ec0ee9019029206147f58f1704fe258a05ac5c10169100621d901e87e32544342893e87df1a9481a4369a04a0fdc879843322110c1e50189b284a316cc1e1903e848b0d5c167877f066d03f68ad93ac807f094407e8369048a00fc086c19707ee439421d910b04aa094c868807b07ee439421d910b085a17a42f08657276e1d643bf911122260b9c366810c807f09440cb842d0bd21784217843521ea095412990cd00f642cc033803f21f248e49db87590efe43ec87e86cd05c349a418f8855113a540201fc5ef0bc222dc42891ef0d86379c87b89150ff61a447a38275007d065e0cb83f707e1091612280fd05c2264a182c43f0f0d0b862e688cb105e453c1828306848b03f4128842d0bd217841fb90f321ca0b8412283ee85c303f41fb90e521e6094421685e100420b84059928102761ccc8099067105e10e446590f50b9a1e5c91c8f0121f10fbe809843918a643d2170c0fd05c212541f7899285c319dc6f3891511460b821cbc067085a008400c878b0efe440c882860d24d221448f7809500760514826436984a210b40108019013203f412883f7072e0da41f8d013085e406a1b4c42d0bd217841fb90252026406c2188368872f03f41288993072e232c2e68197887a065a1cbc82f229e0c1c128842d0bd217841fb8305032e439421c90f306d3409c3cb865c849b09347a3434f885a008400c945681fb03f44c94327a97e167a106c3f7200e52ec8068797201d03f610680fd064e094421684b2848b008400c809481fb262c2d180fd048a14e4197c8cb0b990c9e1068251085a12c40a485a1064e232c2e685cb0a7216bc07e8a62864f20bc8a78f4709a6379c0b186e10cee494c4c5430d841e08443f4424b878e53ca106c98704a2264c2a393bb041a1734465914f1bce19dc4178733016625bc9a480cb12c508364b485a104a2264c2a385cd119620bc7a3914f09a6135446487a3038616bc43a81670756423c48c914b041a213c26585ef0bd21ae44cc895b134a37ec3c08400841b092c10688cb05c317344c9425180fe264a118c1011c0d03f61fd91bf048e106a05ac3f707f63d8a03fc5a105c209444c0823112fa0fb446488cb114a20bc8a7824b1e8e1ccc2698de702c602cc03f86e10cee22144479253092a249c257894b14c6309c33c80b50b5e282c18680fd0dd628b456f89ec81fb182c3f788d726521a8c07e841509590c366138397058e2902128c23104a2232c182c82f229e1ccc23f8de684a31684170423184620c144be83ab0b4200ac0108019004e0da41f8830d04a2232c193832f14d229644a684650e5a03047fc430d87e20c341a78a7287e30c341b4830512fa16841fd83f1084a134c48a87fb11463d1c0b191bf14e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ba015cfa3132602d412a802b0ac2264c05a81c70f5616948b885c10abd00ae0fe821d1f46264c05a83b1038e0f4c3d5838f05460e642cb8fa303f2264c05a825507ee00ac01083fb0ab617043e38537036a0d641b645979f461eac0e3859685473e8c1e985ef0bd2008401381f902464e0435c421d9f461eac0a48505083105263e58fa280ff3e8c3d585ef0bd201fc0e3848f07a61ae410e8149054508767d187ab038e08742cbc5a505471f2c8b8421d854617bc2f0868f1f4609544c980b5076e17bc2f486b90f56071c2ad85c104390d361a689ce869f27541a7895082930edc2f785e10b4e12dc3478148891f0c1c7d1421d87f63a648bc407f9f4617bc2f4821d00fe0f7c35c843184d2051e08d82a880ff080c24782691f460f740a38993043a095429c869b07ee01fc218845b0b2e180609d82a88b2f190c1d782930cee1734a6986c8886304fc927407f84d20f744c980b50bd2178432b807f128210c2247c5ef0bd21ae20a3cfa3132602d410e814703f61f720a3c5ef0bd2087424786b91f460f744c984af028d15de1ee924e829309a4149813d0551051e13484ff0bde1784280868f0292051ca3780fb0551052613483af02920a4a247c21d0c523e8c4c980b50f5609542b0855f0b8245c42d184b080ff26dc03f8a4e871f17a42f083f7004200642cb421d891e24d44dd85ef0bd21ae44c989c104d23e8c12a8539016a164c2d789bf0b8e232c8a7888313660ecc16389b51356089c1478e9b1f4602d43d5825507f21b84a6189ab06be0874113838f062a1f2c273448f8bde17a435c848f004e0064078820904d217bc2f083af09f71a3c149448f8bee17bc2f486b904d23e8c1ee87ab060e0ebc4c98595007e29b48a188cb105e13ec2bb85a3073229d4300848f06fa27e2247c48f22e627e227dc03f0b2a29b48a188c92296008401384fb0246140489987a7147518a601083968c17521c465460580020a3a2cbc6591c350ace159950a84ab114c2f785e904aa1ad226ec5b10b66275a207c001072a0e0c147425584aa1eac18381fd096e1f2c282434f94f63ab4513434d9442252c1258a74860f264c05a87dc84ab264c2f785e90bc20fdc35c8fa3016a0d3c22c84570cb2024412a834d0fba264c05a83dd01460fdc015802107f6009c0fc812326ca1f1c3e581b50a5a0a5c183434d932602d405183f7005600841fd8201041217143e3852d1dfa0a5c0dd8307a24a442485e88d121290a8e1fc85a701da124a122c5a709b902d63e8897b0546028c05a860b07be17142f785e907ee00ac0108307048a1ae46fd87370efe06ec0fa81f7027e050c22d834c860f0a8c05a82090146182c2e287ab0a0a12dc4be85e907ee008400c8e0b081e1162122c0a30c1613ec2c683df0bd200ac010811b0ba607dc0dd834d0b2e450c465914f0c0a168c25784431c1627044de8245060d181622186288547182c27d858d016a14e415188cb229e114c3d5860b0b8a14140fb82c7128e25443028cbe8c5327044dc8627873e32fa05ac4530c1602d42aa87ab0b8a14143cb8021003212c44be843103ee0252311c11b0411182e30587d10c0e18864d084530c420e7c1d28a2a8c43144c30ec61d2a0a260230ec3f901c6169c24c860d8cee399a305c02b004210940da860b07ee0fec2e087350a6d182e28989a10b26172c464914b12b6263469989748c0f1f441034605873e2542300c9c125c628c22ffc39f0b5a54122fbc03f12a110c61fb85f7204e10c421cc439202517f6080906c8bef0fdc87283052215176691183e28bab521446544fb839213ea2e8c9bf007e2a0a2cbc9bb007e29b226ac18109a9140628089a68b13116c2ac457fa15a232a2bcc3c712d114f62e0852e8a2716bc2d989cc8a0b071c2d391708a0300fc4ea44ff8b2a16444dc44fd83d6380c07f8a1e89f71eac7d844e98b361bcc8b744dfa5c64d742724375907a245c1ba8d7c89bb038c24944d981c637e226ac3fb0b4a52e2268c5a701c6078a24fc3bf093d12761d6849c895b0b3c1ec8fca893f0e6c9cd93a0893b0b3c1a9831289070b3c1a983cd066912061b18227062911f68db85cc88db03ec0f3446787924ac2229c957088700fc4d0444194ea00fc4de443f877e1f7a21ac9371292213c4a144299196453c501442587b234fa20dc253048110568879121226a4d64860440f8caa024a1f7c00722e10f5ea888fc0872f0524040434f814625f21a6ca4f007e26da170c9d701fe28a2124c6830d0a28120cbc31f13c9051e4da810d807e291207ec3cf249d028e07e80a3085a17a42f083f7021a09241eb8147032e212432b93b70eb21dfc87d90b321fa1b3403382e084930f5c08683f721c9065e2f485e1032d043607e80a3085a008400c842f07ae043404c419784aa1e6432e414787ee439421a90f481fb0d3c1eb8197085a17a42f0865701460d341a783d7032e03f485a825521aa094c1cb807a81fb0d3c1eb834d0146065c12a90d504a601ec21685e9008642f40338249223e051c9db912501fa448a124c34f07ae028c1a68197217a18cc033825521aa094c03d840f07de210c83886bd049223642ea82990636511484a440f84fa02f207ec0fd24d10fbe13e950687db052c25c43d78146052c00c842d00420254051436987b24d921a7c3f701460d3c884434d8146) (q (ReplayFast.packedGroup 6 0x3f3418f8e2d00b200047848f4f24d2215c966885523f600d42018faf0eca214c03c41bf9e5e000478480351e9e1eb41c587ab072210ac31f8ee3066a0c743a787590eee06fc7e4442f808e0074036818b1f0a13ac7d7842f03e510663628fb708763dc20a0c1411f3909fe0008e0d04fa38c213dc00104f609fc786427b84fa09ec73443f980020e542c383830aea124c4e1427f84fe392a1f7cc731a1a335401f8d0087830f046ad8d7887af1eb43d58f8a86ef011c91f436f87160e4438a836e869f001c149828f014e474a1a6c2690f4e0f541cc928f000601bc33b81d1051d0cfe1e991a4860f0e341bf830e81bf001c06a80de852f52745e141d1800e07440404123802a4ad205ac007290237c201fc4cb228e213a005c5b70f4a12f42c785c71192246445a87c10f7a143c1bb833e800f002c4bd8007058e24ca013c595108a488c0104007807e048c3d580270016001c18381c70b4a45c44c985c1016a16ac14b85cd1192452c4bd895b130e0ef442782c303d625a44b180fb27310c1e00582028247264c013800b0406048c26a86208247002c3eb4027804e002c183410d87b63f72013c993004e52a40058a47021a26d40fb89c9138a28fa013c027007f07dc22940279326002c10184dd13420e7c30e4021873a0c8a005c45303fa0d3400581f9007d002e1a6800b1326001c0108027126e2524091927b12860fbc1e394ef12a10d364c983f9069e0d3405a8a830b260f5a1fdc37d05b50fe60fc845287ef165413c434f88a60fdc0fc89930b2616340e387590016001c0108027024649ec1a687ab22e2170414b85cd1192452c1a7434d800e002c013802108a607e4091927b06990fde22981f907af002c4c980070042009c091851324f60f5c15f89c687af172c464914b0af213f202dc3cd00b50d364d2895b1c4a25a2170c35324090a8e2d88a1c84f30f24a7a4249879e464a10ec0e1051904f62d885ca8017110c005895680b70d4c9d4400b8016264c02d85050b5604f2005c419001504f64b194f11341028e1f58260812f220c2a187f4807f17dc49a400b92c6114c005803f058a24ca01dc79108b500661f390c08017002c2f485e10146196c051800b0bd2178400c83650cad00661248e5f21ee006403d860f000e44bc1fb910d217e019c04b829f116e21448f7803b20a24b2483a82ad1d7d025e12b8019800e092472f912f07ee443431590f70146002c13c90bf20520a7c21980371436025c00c82ad0276414200cca491402006401380f325262512005c00b014717bc2f08693000e092401ed12f0d8a449a005c5ef0bc21a4c21683f7007a116413c807b01461d64124910d21ee447c3c5877f0c1e536c005800c81470fdc22c827900f617bc2f08693000e17a400c80270cb20244079905304f6258a01ec019004e028c07984550a7217bc2f08693085a264c00383f70492443489790f720a240a4315803d026a251c49f895124aa16bc46040a383fa115429c8993014607ec07d84ff049214042d9944f06e2399c4d040a38032009c0a681fd01ed016e02d85750bde1784348942b0881016e32380a30f56264c2f785e107ee1a4409e85d10be60fe42f785e10d2215d424c80b30f56016c323899307f65154257821d00ee0f5c0fc81db0a2613bc1a6858f0b962324467914b1232206c21a813705c218a436182a287af04f41ca838b000e0aba09ec5ef0bc21a442ba83f907ae126409e8605097117465008a4f0cba29421ebc5ef0bc21a4402d800704920f5a0cbc3c90d5e040c454405b80b617bc2f083f70d22174433285750f56191c4c987d30f321e2c3bf8655254e199c1c8838b066e0fec1fb857d0a5a27bc29d8fbd1e56065c7a6466794ea1a14505405b8bde178434886650c8e15f42ba87ab07ee0fec3e9877f0caa14b430282491f66016c4f746058286008401386048ccb191c05187ab1402293c52889930cbb16c4a7846478a9e17bc2f086910c52001c36386c31f8918a600383d68c0b048c0fc821c8be709242e8cf89000e0e541c582af1fa23a5c25282a1143d165e465914f0195123e3fa87b6888317bc2f0869704923e821f8c3950c090fbe1f789430202271a1f7c10b020624da1cbc00105190e3e08d8fc2854750049c287c284ab062c0f14245878a0cca0a4c241051d01fe7399400807f0fe4122402b82760202003c48f1f461eac03f802b000e1f2c0a487d10bc217cc38485ef0d22264c3e382550a721a6c01f84410b9a232c41782a307e20e3c3428596871f284444a89c0854700342e685d1119e23bc36487630eb60fac87041498bde178434885a904920fba01fc1fb1f46264c003802b0f9e01fc2f785e10d221f2c3e387d104aa14e41fb83fb0ab6158422085cd0ba2140429b84af1196064424a882f229e51fc059837103ae423c4e0400780563e8c03f87ab04aa17bc2f0802107f205243e887c70d220a8c0fd803f22e2001c1248397092100fe4c985390b4600fc4d789a7137251ac4e0403f8b4616344c98539007e284452f89d50b6617542e342a380fe17bc2f086911326095429c869b24ba0a8c124800d071e28442cbc03f135d0e3e27f838f0196244c48a88ef11460b1436485c7126a251c4a7875b0ad6032495c438f858a2542124c24914221a1c52f42a387f24fca10ec01907f2009c2488499095e) (ReplayFast.packedGroup 6 0x7420144dd8e8a1cfc0d244d59ede005491f44b58b663b2a247c5b108f3163c3fa8a0288a720bc8a79162888720bc8a78f4722da1ed2220d14b109d10d6a67884e8513166c0b684de850b0a141448398819b028409780cd1011093e2f28357059e176c127427784ee1252217c07123b510ae335863d0349106ea7783711ccd10662c785c8882b3d1c4028732881312f42d68510880f040423284b4800f001c4384403800e525a1f7c00728690f5e0038eec8783001c72b438b800e51da1b7c0071d150dae00386fa86a3001c89f434b800e45aa19ec0071be10cd600387008657001c7354329800e3c2a180c0071c990ba60038e3a85cf001c73b42e5800e3c72159c0071bd90a6e0038e4284ff001c301424f800e2b82121c007159d08ee003943283c3001c8e140d3800e034a0ecc00724d9069600385f8805b001c01641218092106a04cc47901323c6a01ac0011eb23c641738fe8801300240ec8121006a190c0008259034a4ddc14d80b706a1069600481430971002663b8121006a002429c87810f1a0e541c582a90002190c12c839107060c4419b81e104763c6c7798f3905ce069211dc00107220e0c18887ab04763d647408329053a338c6708cdf0b261b14958423b80020c7c78c8fe91d3e0b9c14e8cd083c300041c8838306221eac6728cf919f633d41d286c7037d076601a86430242000412c8b4a837f164c2d8848e836b012c94b41a58f5633446768cef19d604461e4859329e902960aa92fc801300d400480a506d61adc71440a5824200d4321800100124c3a020c34325c10026090838b072200d402083350002190c12c8111001202940d240098afa1eac2c187770cd200220d2c7ab1a1a0e2c1c8833519e215f42c18531049e3412088c12107160e4401a8041066a00043218259070615d42c1831109da044467886251eae3ce418e8eea822300d4052c11104861062020c0010c8609641c185750722160ca72830f09de02940298ce719d204442158040814b53942c1857509de00041c88383061e0e542c387ad0afa1c4430c828f2596011413d8499236233046658cc7198a30941fe816d1d55027e3bb84ef0d3102661908ecc80830e441c5833700020e0c18880410132135c7ab8f3918723fa204cc39107160cdc7a68f2b18723ef2020c39107160cdc7a08f1f18723de201ac0350082153c3d68121034a016400087af072a0e0c04c81bf013e184c14785830aea13b400081d9036a02947828f151df210f431241b58b0615d42768f57036a1892052c1e104fa3ecc7b68fd5087a02920f0ccc519820b9c7ba843d1f7107660008e151c1a09fc3048e38813f1eb43d781bf013e17ac32d409f8f5a1ebc0df8a39072a0e2c9a382ab0f5a069402c80010f56027c1e08f551e223edc7f080a51ee106fe0039493056502660908098836b3d347a0843d1c2902660008098834b00041c1839106221e2c04cc2570cbd01e63d786130d1d01663c592c480a700040298ef51e2a0ba47514053a49a0b9c1758ea6808300d402081210a9e014c1c8838b146a0cda029c06b0afa160c0d2805324fa4ec429681b9037607ec00a809480a7069403587af0f5a15f43d5858300a6005400b92b7037614b451c86510fb207ec04d4053800e01ac04c80950c9619443ec85f903f600a40da40418a9e04841c5839100820cd40d240418b0615f429881e1072a0e0c000812100a60a343d785870aea1eac0208069027e026c04a804700b212ec3e984990ca21a4202cc5830aea13bc2be8587236200041c88383061e0e2c19c8493047601e42048059211a3bca02cc059063a0c8479e40799b26312c69c8da91b5a07646d740599dbe3a849128ed280830e2c2be81f50b0614c409080530b0e15d402c91b1110e010202cc39507160aa40238079012a052c020c1e1024208ec1ca838b05521eac020805880f307843d580790296021411d83ee80f3007c00e80470f5e1eb42ba8583013601e40c58007037e0ace325888c837f4b142764079824200043d6838307220c44a50878b0e1206041004059878210547aa40538afa0e2c1c88583008a051404d8095003e014c036806b00d20cd40fa80590a5e069403c814183b6080203cc38b0afa07d41c88335000201e40a08ecf1d920b947504141800205040df92171d6a0b9478241bf80023c641728ec682830e541c582a91eb23a047a68f1b0a060a74180407980020e441c1830f07160cd403c8f591e9a3c6c76785030656365203cc14100f106963bf83d682832e3c594819d173501e67668edf1dde1d9447d4059800e1ebc2be83910b06422c84c83d7286100d6090800104b200d40008f091e9e3da402c807919ce0b9c1728fc91d72011ca728ee3013210bc797407980b200d4000838307220c441878047013201b41a58f8480b3016401a93790281016601a80011e123d3c036807900b20b940d28eb880f301b40008383072206941874059806a1eb41c587ab0722016419e842b0c7e0cd43a787771f5e3da42ba85831f9213b426b8ce880b33cbc7a7838b07223f3419b8c38806b00047848f4f1c5a00d403c8fc9275a210c35e8e2d1e9e1ebc3d58f2f00b249a445b8fcd1f8a06fc31d8f852a3a0f9a03cc079000209847c282b306973d3c1ca838b1e5e0dbc7e68777069618ec2038fc480f338b47a781bf1e5e))) (q (ReplayFast.packedGroup 6 0xd2a19ac01706790cae00b833485cb005c19542b3802e0b9213fc0170565090e00b827e8477005c12141e1802e08ea0d2c01703c1034e00b80d2805b005c0d24025805a005e0128275002d182e2c9854d0b5e1fd444146098e6a37ea302c59104a1180e45191428c0316cca7845f98b26450a2fbd059260917d61b585a503c23f622f9c60d1a8117c608f811d005a0d446aa45ef84be17ae02482588bd3017405087e68bc70b54a0245e1802a00440dd45d98b5e16b468b45d78dc2494a2e8c3d5249d0d261a480608b6f0f649a8434b86ae0d2a204c53b08110a160008284880b0f0c20244e982da13a221bc1c91e6906f621b81bc870b0e149c0456d808e499227ec5c309f9137e00a84de85c30f3417040a580960292256c35709590e1e30a94f8842b0e1c10a41218c2e048229fc68b0ce914461d5916288831d4c3a74423838e3a621a5c3d506950e863078858869b0e14743434787421eca180c61327fd0b961ab82e485eb0b4c63342e78c263d6a10bc00105e908561ca82e684270b145a041b7a272468c98241478b262d62030c5d90b91007e22088c8802f258400b83af29620854109828d003e03b42f885e30d1d00a61d287b6803f0ebca588677042a084c14680b30051005e00b801f12ed00a64a98ee51339007e15e8966802f25842f885eb002e0924211853e802f25dc4b0801f039e005c7ef401f8be2178c10a821312a60edca58828d01da1a3a00bc215042608744a98213073a005c00f8a0710fa08844ce401f8426051c4e989d10442168446591431395005e4ae83410426085410e814707c2178c00b801f0052085c9da9493012200241808061030a1444947856d29f206dc29184f286030d0410b83b3069a0c041a3459b87ba0e6210ec3b7043914fe1e7853e8afb0e8c396457982164a2a2bac541103115b64a9899d12da4eec4c44347932e0d1c4b9454f86aa4812289c88100410e0e8a58919070514068d9932e89d7164c7924405833a14021c1ce0723ee5002041d14f280d0096012808284f7164c2e44147842a0f6c0a340998a46157a041c97705862582030c40512e501662d9805387525412012c3e5004900d6357810b27f100962a78c7707d600942a787ab006a4ed428989f713f619744f840358be2178c3488009002e17d410b80590efe195419b89d904f627844f18053006a029404c40258a9e0e0c10b821300c200941b0878b062100962a783830be2178c10b821301060d7ca498311061e3e4c34886e102c60604012827b141e3adc4d6408380c217ac2f1865880c3153c1c184eb010615b41a980608adb27dc10b821306220c3c7c986e102c6060475b89a88107153c275856d12720d8404182bf13b513ae1af93b480c327d43d589fb070617ac2fa821704261d3c4f1871b07d63f34188830f1f2613ac030456d8a9e0e0c10b82130ada0c441af895c8adb153c1c18c77002e00a410b821306c21c14a6a830e8a27084c289454f8a9e0fa410a801f042e0e640e38081004b005c012814501dd153e1f5949312b914fe10a8217075e52c4a5283988a23085c83f448d8b8220b2202c96d068625da180c0170052085c1098311061e1c140c341cda3b214ca0a0c22904ad01f67f68ff1026a40f2026c1cb039a00b4015943680070f3c134800307021804789800381060f3c75d8269075a45ec8b28405028202cc03e800319560df411a804d05561a6c194830101ca03b42468511186a144429f859329a2318c0948c208a7f09143f98c188a23165428885b10666172c1b8860a8a23165429f88cb0a2253ac6db453f8b9616cc8a18cae8a232324465914b29d632f458191331bb112361e7826906560aa2180c26902820f3c3008269010605041e7916500060df4655804d060208d4155832929ad0c061e781fb03f20c02001c3cf075a000c0a0826901060aa4155813b05160c5430c917b1d7619ac2eb868f065603b41004301a4ea0aa203ec2690602050404183cf22ca0df4154813b00f90c060a083cf04d20eb4041800305160c5430c848d01ca036c075868b07820aac18087bf04b601f2246c00302820a2c18a8619079e020c8b2868f0cd63a1a17cd4eb119506d68958b568283020c1e783ad22f609a414682331d7645cc154832b2692186c12483290369000e1348083075a0f3c0018e7d07020e62001c3cf04d2000c65583ad01060be41cc848d01ca07240a0448d879e09a42b64003879e09a4001868d0ad90fc60de901080070f3c0418677000609a41d6917b00963aec155828b0cd60c04194863501fa096419581b5879e2c8c6888b5a81070eb41c887ad072a1ebc000800906220c3c04181b507e20a3430c81db0a7e1c243c6878b0d1e153c24685108a7f0eb41c8800106221eac38287d2836b0eb41c88001061e0e541e781b507220eb400083110dc20c3c3d787ab079e3bec8e7827b0a9e14fc0fc854f072a1eac15480fb199e31bc8a48cc88a9f000412c453f82c6333475b8c248a2709644ec4083879e0eb40fe851300021ebc1ca853f07e2020c146453f87220004187816306221ebc1ca91cf0a7e09ec0dac1b5055114fe3708b091d6e2dca289c39100020c443d587030fa514467cd84608a1f006c00880f08a0b06741a2871f0786457a280c53f102113fe56881e8883316b420c44fd899206a429844df8046) (q (ReplayFast.packedGroup 6 0x1e2454d492f877e232476a88d492572bfc57d8af907fa151c879492995da2b94493d1bb1405249655e8a03156d247e5788af314062b9a483c57126ad2406446820691f723ec54e48fd8d1a1a2c01648939126009247dc549154523de76e864891d7164c2c78afe91cf08ac016868b1a81139e0e3856109ce11c40d248e583de081a470cef70a5d237e3a5864089cb1bb427248db8f1a1e6c18948d98eee1e0c18948d783b20a3421cc0011f050c16813830508724392468c38d1f5107860d781e103b202c2446c0d71119231e5db8343174523165018bfc84ab15c426482549187011c22e46498c92193c01646b787b61ada460c5af17e5227616d8edc8cc721149f6866290e3164c2c788709137121c03e4899a87214fa44bc4c106d6453244ac1af03de0784449c1d9215522462e18ef70a61223e2c8859317c9223607381e091172134154488984d20edc0e386bf22f20a340f182850ae2221c39e86da910f14dc443853090ef09a443b48878aaa221230ec61d22862f6a442c0b72325198e331818a8dbf131c36f4879804613244834877876e3cc2020c39b008121c66e681971b15068606b81a090cb303c2a48bfc90b32fbc2a48be890af0d0c5da485580da14ca429c6ef0dee2fe2424c34516ad211600e801103150a06140833a907b121c25b4833a09e04c4838482d85fe2ffa270d055209613848204231820216f411886a5239506860738024801f0684952800e8edb13143b648278ba6481c1a844cd82ba1332081c5af02061aa489e481f873e4b4450345139196235496885128cdf3e5c8db866e8bf33e5c41785f8902b0e8c0eb48138bbe24ba408c6771ded20162d98804901f1fb43fa457f8afe450a405c82f228920268ba8839109d20162d78ca88f5b16cc3ff84b48bd31eb49044295852a539a1f9c3f30bd110561f9841490070fcc9c7480187e64ca2007c3f3001d1fc61f987f08feb0fcc43b47ef87e623da3f6c3f30fd91f961f987e4890b1a0c24243799c0e0de409b47eb8dc21ec238dc71b0fcf2a7c1638bc08fc3151c5fa471b8e362ffa3e6c5af17d517e646585f88e371f34601871b153e1f845f5941f0bf20be45b647cd98061c6c3e687d1170a1f846008a9f25b22f7c1d5859317d616bc8a181030d5219943ce88c9119619dc5fa88a5105e12ac399846301664fca3f1d3ed05b51f366018b850f9a30123f0c1f916311f362c987cc8faf0e94a8247d58b2a31aa38dc71b040d1ece86488ca8ecf0b3c46e471b97fe1c6c3d98c03166e30145a985b30b261f4460094f10b962db4465914f11061d9c5cd47c38d3609223e0c36901f64cea3d9ca9f18062cdc1258b848f5339bc18386e103b64f643d8471b953e1c6c65a81291ba11c6e3e18201153e1ea413483cf0f661c6c9e388c90fad1c6e13485b10fae23244658919229e1f541b883a50f823244001836106a61c6a3eaccbf0be6328a3d4c7a90b261f543eb88c9229638bc1188d848faf164c09e47d584f232223e6c62517d51f0e5ff85b10f8653c45b647c3953e1ece65c81291ba51ea665c8e251b1d1c6e65b871b193509fe2de86a90216472c4274235875e49c41a9827f046a39ba3d0c269279e1e9c34d80fb22791e7684791b327c91e561b080028f2719943c8c6c3296d1e2635294b68f0f01743c2c1050ef720bc8a7877a8efb0f1c08594ee84cb0b8c132477b87e60eac2d08f4703ae32fc0a88039101d0c961e587a5038a452c48c832503451db60bc91be8bab175449e476983ca08023b3c35f00051d861f986ef00ba45d475b891502a205ac3fd81a10e66459c413475790762474478925b0e2a064402d46698c7e1d5a1f9c99f07e626442ca81c30f4626142d786688ebb1d2402d475b8e0a454a3abd1bd243601c42e947558e721cbc016475386a6000a3a8d26706a11d3e2638e628e5737ec26085c50ba61cac298474d876e03840f143f387e62642396c5c303c207d21f9c3f312a919a633486e59196172a367c4af29ba124a1f9c3f3133d13ae2d281af034a50ba1fac5d30d9e01c405782e502490dd61cf859306ea13aa1f9c6e50b661e8c2c981c507e60fd443a88c90bf22612372c95903f207dc372897889e3169426084f08e5714dc2a880b689e31544278472387720182385c3e10fb9045e26481a902ee4742089c11702260092380c341067514062c9850111051bee0d9833a8df3140c47842898de60a2232ec65d0dc2336ca6e8677044648aa37ac6a511511bae3418de68dcb0b1c49845b98e3e0f0c0ce85b88db320ec42746cf8b864552360c3ad24c11afe0ed944903151ade17281f48d5737e40c083b5233e0a0c187469783ca073c8d6467f8b4a069427a41978c4a159c0cb46758c3a19ce8db857c8cdf167409e466987e60fd442d466787aa5022332c3ab1ccd19762d18eb709a6058c48a8f772305196e6ce8da11bba1bdc6f2464780964f2c0c3462b8c96089c65582e70f3a09b437e802c8c530f34947833b071a1c548bb82aa8c4b0f24310c6af066518762c8813c8c1f0fac001460d809e4c92175c2eb1f5917d630c866d0059005e00b85f48be3005c2f8442b802e10aa26ec01709b9093e00b824e869f005c1a740df802e037a05ac0170169001e00b800687df005c1f7436f802e0dba1b5c01706d50d4600b83508697005c918433d802e) (ReplayFast.packedGroup 6 0x7e41d781270926062c487864f146d062e39e81271c92062c02788768317062c32793aa89271ee401787d10d7614fc0fc812707d60f9472485a701da071c1d784930aa6243c0bc84b306ce166c2bd93f30d1a222403e84b922a6107c3c5845c8927049c42286ad005e1f4435d853f10e21cbc24946ad8aaa1ab425c807c8e5f1ce4397875511fa0a4411581470f5a2d0a249c845238e505c299849309721114223825f028e212e4258b4290e32cfc4388279164d22762f488fc8f7300bc44e83cf0f721f441d783eb11c61cf447b88d101f923de0d98a3691c7092434d88e311ee0f2c447833291ef16cc472cc1117461f5c5f348e391c6329446148e3994e32f464b8caf0b5e1f5a46bc5b1167d2346134926f051a0a4c30d868f0cd650222c1c58327aa0e62461c5b1066609141b88c992a0a327a44ec02f0f721f44118c2bf0461225e01281a10161224e2c985911b05224626393d51dba00b2118cb8d164e2e041188b7e91130074035806d0a6621563aa86db1db9004612c82570f2e1dfc32a864b0022073604a806b10a9004600892b7039921de39e836d146e0a340d981ab0341212e13c8b5a8f7307e40174711874a0e8c62846cba32e1ee20c7c3ab123a063c49046638ede0c843ba401f803e450a327c1b303560d9a30cd2b701f11836113808f295517ae01686bb0a7d142e812912121e6142c85e458d8f8e16322eec7072299166e260852d00e64b922b4c56927c9163629f84dc8ae742242a4812a8ae3454c12391f08a4b16342e181c90aaa1f3ca4484c122a62264259806306d5135e2608553287512ce2a98739112d08963a482248917185c32b40b78a3e02da243c8cb11aa220440f447f898e23f223dc48b0b1500be017820886cf224c06d8024852b11ec54e425d8b6616bc55d41dda17a0c7486a40e78f5609a42cd402f8fb200bc25987dc805f00bc10340339dba1372017c7dd00661f64017873503ba09742aa87970f3612e405b85cd1192229414a80e721760c1454b42958b8202dc29b85810ae212e46fd869b0ba603ec1db8295092624e4356830515ee2bd417bc5af2279097639a889104490776019802f0fb214e444894a6825f0a4c148804f03b100ce3ee82070fb20edc0e383df035222340d780330aaa1e5c3cd84b9025e07740be88d683bb0ddc29081a907be062c0f7924f060a013c12e412f8fb200cc3cd87970a4215540d8888d03520d9c2b9884d03c212e41ef924f0bd60c14028822919f900ce3ec87351bf617041ef8033025e230c31e8525090e06bc44683b7038e0bdc2d3889911ca493c35c412f805e23ac3ec8dfb035e22340d494a709720ddc20b90250b9a413c88488e503ba4e2446581e10926453c0be891f125643cca20843308fe2bd2019c7d90e6a37ec2e083670ae214b431e81a90ae622340d8884d03c20f7c3d581c700662344a7340338fb21cd46fd85c106ce15c4296863d035e105c0d48573111a06c41db884d03c2392425b83df0f56071c0978033089a25149278d9e825f177c2ee82db246d00ce1db81c7006604bc3cf402f8fb21f7401784b3891a154c39a85c1098214b403981c70f5616942c5890f076e0d9c0bc81a503b2068423884e305250d9e1db890103c50bae2d9946c852b17040f18571040e02dc29b425d84ba33f2017c20709661f643ee87350b820edc6fd802f044a22340d784170a5a15c40f181ef0972198a112c0b70a6500be3ec87dd0e6a12cc27e83df0b820edc0e38891111a121c461860d1c92078c2b981ef005e0782097c71127be48d46cf40338c7a0edc0e3803306ce21dc6cf889d0d7100ce31e8f2d08560a52017c7351bf618f40d8842d09fa0f7c3ac87ab005e1e643c5844d128a1b2c444893b127e04bc82a9057209600cc820402f805e10b413a8461009201ec148866b26561a3c13485fb0bbe18641cc82db05ba089442591ef23e6238c3278fff05d6421c509912285d7135c175464fa16653f487a42eba24a43cc17590848c1b1f643ee87350b8212cc1ef88911186121c0d7888d076e071c47b82f78e6a13f46fd83df0f560bdc32a864f089a25142f68f2d0d1e183414842f788c2011c0ec818b05ee0e6417e879e91ef1f643ee84b31122121c446873509fa22540f7804700f9230e0d8888d09fa0edc0e3852d271215c40f181ef03c205f446144878362223439a84fd1bf60f7c2e087ab076e071c25b85a71c92225407488c30a4a18f444c858b0d72121c69a48c3a81a230c16d88f691231cd427e8dfb0b820edc48385310a66131c31e841f0342078c44884b712822516230864f0c9210ac4a1c26d052525060d083b709ee011c12a81d90d6e089c90948918a62131c47e88908967081c3ee85550fb212e43cd84b30f2e07bc4a090bb0bd717ac04d4941911a01f249fd02d202640bc0198ff49277402c09790489113416c83c906529ee419a331c37700f912ce3ee85550fb21cd42598207016f37ec05b85d289671f743ec866301da039c2aa84b3040e170439a8537099215543cb90bb0d6e1e6c182825f19f9198e2e087350a6e13242b88555076e078c10383df0f2e174c3cd84b912721ab4182893b1112198a49dc3b7038e05f435b81d919fa10e412e49399c1e211408f8305158a33f249bcb890a922e0a338c67127e124d66c38101191524ce26e85369263)))) (q (q (ReplayFast.packedGroup 6 0xebc0c8852b21be053c62b87b1228609ac05888c90526118c452932b094e0cfc3528864829f07e4a39840717c500de252947508b201f420f8037019f3f0c10081a103b606ac2f14037883e10740a488591e2600bc03e842d07ca24ec1d7825f04ae194c000822704520a0c44883990a1e247c0fc81a103b651cc0a793cd02021c3c833905b20ca41e47f88037019d143e0178529239207e407844a5805e1294287884d008a036e06d80ed0f61221e29788778b821f4a287c02f00fa03b443b44a5927613e4443889b094a213497a850f112e06cc0ed90d5221242f484a8f3f2109213644b8832894b226c49d8887029221340358533112e4be48389121221242540ee90c7094a3592426c89b25ea052449d889b109a20cc42c928d084124e61488293044e08ac1c681d91122058244dc89728e9221e0a486390e5f01b48f4872e8c7318e4245484d90e24bd442648718602428a426c8710521122e12f848b04ad212e12f82570c2e48e23dcc1d9069d19ae6af9469192518762e688cb229e24e4a348c8f1962220c65945859b3635741258c8c8a4f170c0e487ab1bf616a42934379a8e62164432810106f103c62d480f124e64e5a2a3c84d110d149644885368a37008c00a93ed0e59062e1d781c90b860f44448818b0a6111fe1cc85830db614c20e6c5851121062e9d8852c829300bc3e881490a72154c2aa879703161e541e781cd013612e407e888508fd07361e782690aaa0ebc0e687bf012a4a041148862839b1e6c3cb825e8317062c100818b005e05242a987cf0fa2212c01781490aaa1e6c3cb818b039a12e428d852506ca025412f452587a2170c0fa923f10ed146e01787d10292154c3cd81cd0a721e3407588b3057e186a0e6c02f039205242aa80090316154c3e787970f361e343e884bb0b5207349b4927510964da429c88b306ca049404a80af0a3611fe182854686cb01a412f41cd805e1f4435d81490aa6062c2d4855509760f442e181c900121e5c0fa92f7039a004c23a866d007907362e181f5035e025439680ab00f905260c58149040105be13483af25be46a20a4c02f06ca0f3c3ca8269039a1f441d785c30f7205bc0f7852508fe03ac17284fd279a1ce415588fd231a052223fc269075e46a4249868b0eaa14cc298841d08fd149601783650f7205bc1f580fb0316073429283cf04d21f441d7865504be01dc04782e509fa4f3439c88fd235202cc09b881b119e172c8a185b117e505be1b287b9023a00bc134818b075e05bc9d7866a82df1ee41b2802f039a12dc0c585250f2a1f441d7889b128249d40b788550c864c9c30e8677119e23bc36486a5169d250613483af0cd746a4249868f0cd6092244dc1cd096e469a42ac8c111c91ee601780fd06cb00bc1b281cd031608043e88525109511ee1468291072a226c23d4365805e0d940e6818b0f7224fc51b8635805e18d40478089075e0d9449f865504b2089c11581d1024e4fb42e183d103b221542c185308f7300bc0e6818b0c6a023c04487b90caa0d9412c8001044e08ac0e88201075e170c1e881f5035221540ec93e10f3d18d632a86348f733f0c10041cd805e07341e7879503160ebc3dc493f83de08020e6c1cd057e2d0a49dc3eb005d24e664382511acd24d635d892b96864a345a741cd805e062c1d781cd0f2a0f3c3dcc0fd04d23c4c10085c303de22143dc48e3879e09a41d791a9092605a434741cd91c6217c0e6403d807a1b0c3639128920324d494687ad19590c5682e8131208507364718315005e0ebc480878b0efe192c12986df01d6073236fc291051a23f41c686de9203238c017818b1202247e10083e51f9d24061b2806b0e5d238e18a802f0316238c2f5c7d10c6a1dfc328864b0bd6131c10081ef2539239e0e591e491c70c54017818b097221de03e80eb01b61ec610083e50e590c56017818b075e1ec4328887704a60c54a2d882990520a4218ac7b110ee094c32586510f1600bc0c5836500120ebc789820107ca170c7e181f5035e0ddc04a84f3062a01142d488910522162c336868e9167089c7379172915347a429948a7840207bca264877805e062c1b284bb0f621e2c328864b10ee1dfc10081ef274a14ca44bc2bf084121de00483af00fa3c4c10083e50b863f0c0fa8257044e08a4386889101e213cc0558e948f6300bc0c587b1040121c611480948f631ec431a885f80d24dea3dcc52f258e160a3d8c3d10b860d940fa81af0c6a1cbe04a86ad8452096231ac36504bd186e5c18b77171a123c5c5454797262f645eb848f179d10865c1854716f908c6136802508e6225a0c5c02f0fa2062c3ca8f2d06c21aec11881f901da3924074853f024e05dc73e83671db21d5401684210972186c03e442188421924320461b884201ac29987970c8108c60c5802f0f2a1f440fc82308b572d0c3d68b2289270a4c30d828c8317071c01787d1075e1ee40fc80ed0b4e39241f283eb02c6062c13491a9051a19dc345868d043200040278285259e1d5416581570d7e13042a9849311ee1e9c2f49409067603ec8ee88e70d3606442c586350b561e7c37082f327a652440f385670b2620fc4598dd885e71ab42b38593197a32b464a88a909560dc4453885f05e51ab62e588cb10be453c3d88cbd192a0ccc1b882f2892709248c794fe831700bc3dc83eb07ca) (q (ReplayFast.packedGroup 6 0x53c2a88089011e080406785a503c605e40978231287a1a3a0a7c0a500ea00a4017893b02920ebc0a7833b05071d243e9414f9f860a2c1bb8e2b0401034602384ee814b01d401484c1005e0f9449d8149075e1f4c3d585c105ce027c2a88f13247e025448f801b003a01b42d285370b161cfc23a866d07f63b7204fc7d30b820c0425b83af05ce130404a8339014a14c448f81db013d02961d783e50fa617041738301012a10b478984c10f560a0c29692f9029e0294113807b074203420a7c4c10a5a10b478984cf07ca0ebc13a809f0402053c113807b142a034683390e521f20344859409f8982169427881a1274e027a141c44d04b2089c1158283014a0e6436b84f286733c4c2e08301075e0b9c2608339123e16940f1817909c604ba19cc5c1060202541d7831d081616940fc81e302f23cea18ec3af083a14ac19f8871062b250c35c430180d601b48aa42e7808a08a40f0c29128ba20a203ac075005e052449d802909820ebc06d807d097215448a98ec300fa1f4c2e0847b04be089c22283870a5901d649d814903c20b9c25b807d051601d406742e7897601f4145833b0e96122a145c1b3019d0786014802f1276052414581e0851f065c599428b82820f941d784b700fa49cc2a887d30f56170412f82570ca6089c14183990dae096c97293fb09e5096e05284f284ab2c2c3998b8a83c300bc1f2893b02921f4c2e0825f02ab3e3c2454029829200bc1d7802902aa09547e1825b01b6080472483ed008e111c32781e084b709540aa893b02921f4c2e08f210e92096c143c64f0675096e11493b304b64caa12ac155005205240178255050e11442238089011e036c205836703f2392426491c7110d0a1e12a83ed00510956014828712760954227825e84ab00bc0aa80291276052406d8f1307ca0ebc3e985c10516247c12a822711662b14173847b098e1c2212ace490b820ebc4228257045208ac12f82550b1a47ac296428b851608040d4803700262252145c1f91c924adc8719286850f12e401441f3871a09b419c87430059053e2e1814e82ab12dc014414f83520764253403782821cb2014c02f1276052401b8029075e158406d807d0112023c22583670046053c3e987b10c9e05520a7c0f107ca01f4044808f092a0d9c18080230992146c3e987b10b82163472491c70a6d03c6224844b04bd00a601b81490ac200a407880cf0366022403a40f1805202cc01b81491e2614e449d802f01e2247c0fc85cd119e206c0a78077026e077e15f8b2702022e020a7c1db03be07e463b85610a720f941d787d303e6116c3268653029e089c961414f9b92173446687f71196453c44f86430b8202cc44885370b161c54231814f0ede1dcc14394070de60d146da42878b0a12145d0414f829e2fe20f9c5c10a2a147c211833e81e300a401b8149127600bc63b8f130a3a14640f98287008a03c2143c02f029224ec01b8f13005207cc28c851d18ee050407841f38a46148428e8c770ac214e41f283af03f2077c0f980891e76472414541f3885a064427c87d3067e1a6c12f82570c86089c34c8dc90b9a187446788cd11de1fdc0a781f30de64444861919d11d107ce2c286c90d060afc6b04131a3920e641418256805300dc0a4893b005e15841d7807d0896022404780291f86080409881e18fa605562e087490a6e016c12a4131875e148c0d5836d04620a4c249868e805300dc0a48561005e01f4047845508963c4c29c83e512760ebc098891f03f21734465914f062a1f4c6e485c104b2089c115869904aa14dc97c84dd04da3b7414993fb0cee00a40aa8901057e220c5bb4155a0ca4c4c82d40298b9a232c8a7866b00523032098c03702921584017807d011e14e449d83af0a4604c410087b1035209ac0f08293092611cc3474131832201f404483af03f2471c79d93a71b921a6430e84e1029e04c483290790ebe41ea0a7c8350cd611e46064037805e00dc0a780db81d6036a03ac41f00e9053e01b84a5005e0f9449d814900fa022404783670046146c3d88e4902aa055c419885928e6040418a9065029e0ce438a8749142e21920a7d063057e0c745bc4037894a10b449d84f903e60a3c86a9109006e425485e80dd863a23a201bc28f005e129401b8089029e033c78983e501ba3e641d781f90342077c8e48edd073221e414385c1223e1aec3619120851f07cc25280370112053c06780b31e2601dc01783e502920ebc06e81f90342101c1bc84c90a7903760f984a5006e02240a780cf1e26023c01783e5127605241d787b10402008c13585c308ae094c14780dd00f21834253c7130b0614b2203c0b3111a06840ef837923921eac2e0828b9dba21e20f9c4a5006e02240a780cf1276113412c81f305164474363911e83e70524252803710b2113420e814f1e2600bc1f2893b075e0964000822705160a0c1cc81f3123e07e4a398101250907ce0ad82db0bda1ae401e414f894a00dc047842d127600bc0a4883310b2053c20581f928e60404832906d106607e4a398101080e0c540f9906288170f941d787b1040209ac05885c322e6161c3899388880f06440fc947302023724a48414f894a00dc2268149005e20cc42c842d1276053c48f831503f251cc080906720ca418c9079072829f129401b844d083a102c0a4802f106621642d7808f1276) (ReplayFast.packedGroup 6 0x27447d85cd1192229454c8a8f15361aa417b40ab8282023c42f4037869e00bc01b85c303f23f0c1f581d90f620f440fa81af03920ebc3e987ab073209ac113917306fa095c12c80ab13fa02542938455013d09ae1e881c90f560e642e181f503523f0c38982db1b3e0cfa0ecc3af00f2050201bc02f07a20fac1d785c303ea06a40d781d904d60b9c01b434f805e004c3e8921f154e09e454740458452095c35680450ca220a219cd3c7118509b6346822b0ca6187a112c3cd0bd103462e087c70a6d00a62c887f2802700a401780130b8208940688f210e921acc0a4c3cf04d20ebc1f58f1304b617a410088fd1a810346112802f0f56004c1e7826902920ebc1f58f130006039c2c1826d040234d42d38e4901da1a2c0c384a311ce4fec35f828d107a0cfc8a9891b01a2212a136c02f075e3c4c0098269079e0fac001858303f203f40f782ab0b821f1c29b8531110a112c224853904be17345ac87b3160d089601785c100260f3c13483af1d86039c11281a19e421d242f482d5066a124c1f5825b04021bec0d0425b83620cea112c02f075e004c76180e70b821eac1e7826907d6000c2c18225040208cc90582db0db6177c2f6833f0d1e108c8d44233a4f6108c4714225805e0ebc0098ec304d20f3c1f580030b06039c0fc822504b604740f782330aa216a40c384750bda19b416d933d235108ce1d78ec304d20f3c00185830b8208cc298425b84d207e41d783cf0006160c07385c124f6238c0fa886f0352061c9ef85a90aa2096a112c02f00260f3c2e08149044a22140f7943104671f1c1244225805e03f400941ed8d4a2e020c3c7ab03d9004e009802982921f4a009c187024e170c0e491ed26d24fb400982250f5612dc01484c10aa2168c1fa858a805300bc0c38029029206d42e688cb229e2d5c09381f904d901c61d78071083a07640c684930a7e137419f4187805e0f941f58013044a00a425b80db030e3c4c0a4802f075e170c0fc851b03ea06bc44a82330ada4bfc8f8828d060e2d145838b5927762d42119c233098247c4027847a846706d42e68fef11961464417847b04662d1458392e316a106d6a388b568027004c01482250292049c01781f923da0fac38b83d103924da49f683af067206d4053812500e2116219cc5390aa2173418ac8cb229e2d5c136cb0716a242245ac41b5836a09b432c82fb8c264c02136c41d0c6e14ca0dac45f00e20764149828d050a4b3c17d81b4831b4cac18a401380520d9401783e507d608940a4801301b621dc0c38477257a10b41d782751f8607d444a856d00920a3403d8307031a2d148668b57068a2d1a009c02906ca00bc00988ff123e07e40c340138052061c7898365005e0f941f58225005205241d785c303f207d4932856d0672004c024828d07f209b4183847506ee0fac1a7868f100e184c89543798b823c821b2c02f005201f411281491e26036c0c3893507ca170c0fa81f900fa1eac1a78365125621bc22c83778aa216a497b436587d60614290852b28ea437c19f87650ed6479c89b434f9a3634b461885f91a250ce647f933924c9089625c8225029200a4a3e85cd119224641b24225829200a419c8127005e47b41f5809b28fa0894a3e85cd1192229432f8561016e1cac39f87450f8e0d3c47e803c86cb2d0c1518b5a844b089484a81dd168d0ce6014809b097200bc19c80290292197c03e80db28fa173446488a5069f0c146808cff0206335219cc029126a00a40a4818728fa174c2909474830f051c2d54185a0ca04cc805407984523d9a014c02900f2049a09bc8ed0b06061a078c5cd103a04da03cc93b029207cc01481ef0b863c4c03c8069005e0f9449d83af10be023c9f6812503b21ee4053828d22e6160c14286db0a6203c429b4079805e052449d802900f20614093807589820ebc2e181f903de01d42a89153114e14bc369863f27da4da403888fd0f710616093809d89820ebc2e181f903de0ce42a8852f114e01c49f693690f72076493a9173030a0274279433983de170c03ac63900ea50c203cc029005e24ec0a48079014b049c05281f38fa606c4057c7490675029609380a511da3c4c1f283af015e03c43e985c307ca0ebc12f82570c9a194c113858d0a4902be3e985c304be095c3268653044e22442c68530814b15840524079867200a4017893b029201e40938f1307ca0ebc2e181f9036212dc9b49275069e31dc057864d0ca607cc14989fd06ed02be1b2845b024a14540578e94869f4da49f684b708b201c423081d90ca60d3c2f4842b06ef3c843e94079805201e409341878db614da03cc02f12760ce40a0802911da3c4c1f28149075e170c0fc9275096e4fb40c3807901e2116c32686530fa620a411388910a6e1b6c0194079a7da05041f283af08b201c420e846104ae076449c8079044e11fa19cc1490ac200a449d802f014a47b41808201044a1f4a180c1f9024d029631c88ed0a6601d612f8637091500a6017802900ea029418085510112023c1b380230eda1ec2180c0a500ea00a449d802f0292053e00485a309820ebc78980db097221dc2c5889908e2034448f87b106ee08a49eb84f5060e198412c40d18b4621dc0688009098239241bb84e7092a01b43e9868d1265034626080d106020252097c41d11bd02960528fc300ea00a4260802f075e))) (q (ReplayFast.packedGroup 6 0x2541e783eb0f81033e3e9809f83621d24395407980ea1f4c04f807900ea01c401780110b4613041e78269075e0fac789820101ce061c4878e4901da11c49a784a302de06942f391530f7e122a04fc02f0026004403c8071013e2a2454c8029154d027e2e087ab09820ebc789820101ce16941198187241619c436d833e80f301d4038802f00221f4c1e7826900f2222c395407984d21f1c155407580e213040178011079e09a400983af0fa2154c03a835b0e7a50ec47b8f13040209742f485a5121e03f407d820b11a246a40b781e3051a19dc47e93cf2612058c10c82850c961a6c0c882cb0f3e1b841798d112922164c5814075805e1f44008807500f20f3c13483af1e26080472480ed1a820924146918f29fe0a1203cc075005e1f44008801304ba487c2e588c9079e09a4124869b06722a9a03ac5c3039201c4260802f00220f3c03a85a3113203f4259854680eb00bc00981f929a21f44549885515361a941224071805e0044307801300f2097403888fb005e00441e78269075e1f4c2e08075038e039c0d08071005e004400988fb00f22a8c574809f014f03ec07e4079802601c4017801111f60ebc54d85af03f201d647585c9119620bc14a80792192033a038c02f00220f3c13480130fa223ac5538a9b00e201d48a14071805e01c41ad80a58e7a096a038c013005e1f4455381f9052a16c447580710b96091446586a5105e2bf47a38aac80eb232446593c7229e01d204fc8eb0b9a232c8a7807505d60dc41e1809d8f6a2bba019d14f0065025655f8ab7280e2b0201bc049006d01d64928ac080e323ac4948aee806f011c1838f9e8067494440540238b2209e2008c01300222a2a00ec6a708cd00460178011003a049c1ac803303e500760118011003a00bc03a8127006e3c4c047806907ca0ebc2e1814127da04943dc80a70fa60a348b98071026e0a1201bc12707d600da03ac02f0aaa0c0431a403780ea0292019c359024e1cf40f7833a8047008c42f8010804700bc01183e507d600dc3e94023805e0fac008801d04be1e5c18085ea80230074017803300220d6404a808f01560a1a008c033012a0074017808f01120d9c26481cb00460ebc1f583e501b61ec428d8e4902ee471c0ab81791dba02743e98555002208ac14287550a6614c42238496813b1f442e0869904da16347298536812b0074019802f07d64d3412b825f045619343e983af01b901e65558ab108f22aba019c01d005e0ebc019835900f2095c12f822b045204e4143403392760074017809d024204bc04f802f003a24ec04e812f02421aec12c82270d5a025400d806d0f6200cc724814f108904be09083af025e094c9db87d30efe036c36f412f82421aec29f82590d5a089c04a801b0f623924422814f0966154c1b5879e82430f943e885c102423e3c3a286ad067e18f404a806b80d650c2090c7d10242096432b80db05f504861d7822b01bb163419f80db0319033e7b98aea813b00bc49d83e5006e097c04e809f8c961f4a04ec02f1276097c12b822b0272089c009848b0f2e062c022ca89151e2a6c3be8aa4806f170412f87d102a9007601b8127005e0ebc00e83cd006e011406e808f01123c4c1008131075e0d641e68089019e027c0f0822b044e048404e86bb025e00b2098cedd05aa08c204ec3af0e9202741b685e509f50376022802f003a0d641d7807980f202ae39e828280f30db419d8079247d027e3a182d6808b00bc1d7801d06b200dc12b825f045608a4022934d0c9a1f4c04ec5c11e421d240c6828b0675011601783af079a04e419b836d06760b5414581b304020a4c118868e803b00dc093801c80671ce4320401d803a00dc009921f04ba172c464914b15122a9c1538e06803b004c25b8033003a10b449d8037005e13e43e88045013a154422a8259044e2a8c34c8ae90156437488880dd21850276022802f0fa2004c49d84b70066007421684f9013e23ec8389109217a18cc47993611019011601787d1002624ec25b8033003a11342258259013e089c47d8aa30d324a2488e401d806600bc1f28f13003a1f4c0098037127600bc1d78011243e01141158227012a222429c8553154e09e430d401d806e00cc91e8013005e24ec25d82011e260f9439783af0fa21704a47943105ce4be404a801b003a02742b085170b4a061c23a8edd0cda0df436d409d83b242540ee8ad68067027449d825f0c9a190c12b822704564d3401b81310002004c12e82010fa63c4c01783af07ca073400985c1243e172c46687f703a20cfc38a873f0066110447d8aa315d21dba0e8c423031900cea288032826300bc49d809d07ca4d3401b82010fa600bc49d8257013a107c0e8825f08924d341d7822b0c9a089c0e682290002004c25b80370b8204c429892f909ba0e1c11880230cfe23ec2854131883e0ebc098831c813b24ec01b809d1096004c25b8a8f151215e454d409d805e0f9449d825f04ae08ac09c8227096e00dc1d787d10f2e1e2c32586bb039a004c04e890709da529c285409d802606449d8809d0a5a15bc27694a703b3431c83840ab813a41e414e90c2813b2b7455a860515ad00de017834f006e0d640f94037806e00bc1e881c9075e24ec0fc80ab24ea02740a08293051a124c8b982850d1e17b43f1414180d2387a04ec02f069e00dc49d80fb0026) (q (ReplayFast.packedGroup 6 0xd5c0b982cf1e5a0b9c47b9157005a06ac19e90a1239a0094188826f03b10e1e053838700222d9c5f281cd17b50e1e0fe80a7070e2d9c0fd8b310b6653c45f24387814e5224589802f03f62cc42d983af0b96232c8648be484b745d4485914b24b61d8470340838106232a06ecb671532507458940a784b60b0c12d8389014e164406e85af127a232c44f838703f22a543438de8870f16bc1c340dd84b60e2454d80c301ba2fc212dc3890022029c2c88a8d16d2450c2d788cb229e096c0fc82c716c50e2605381f703f60e241d085af127a232c8a7825a87432ef41618b68871300bc053814f87b610c2067c3590c51029e05380cf165a2ccc59e85af01b70e7ca8240cf814e033c0088a89164a2cf406180dc819f029c06787d103fa036a067c0cf014e004459282c5151103860fe8b04819f00bc0538b3f0b622cf42c885cb00a6232c59281fd075e432458240a7819e081c06780a70b2216cc2e588c9229600bc070814f00a60e0e1628aa4829f16cc2e588c9229600445468b6122662da2070c3dd0e920fac19b40cf814e03840a785910b66172c465914f019e0b0c09b8b72829f00bc05380e10fba15743588365040503862d980e10b22172c465914f07a103862d9802f03fa0e0c30785910b66172c465882f075e03845da8b1f17420f0c40a814f05d50e0e2c885cb119620bc46488a5075e00bc1bc87530d36038458f8bf1174211942558815029f03ec05988e281c343243eb8b0c814f029c10380a70b661644017814f179224f4a3788cb11aa03ec417888105862dd42e88269176e01045d18389164203841c14389a22a02cc1c1d17316b50df61618bbc829f0e844648383005d029e2d98591014e00442e5814f11962a9c5ba889f0d0e030c1c4414f814e004401785b30b22172c46484b712321a549c9824f06fa0fac86c886b1755029e2d983ed127a232c417814f005e16cc1f6893d119222942c883f5176e0f0c05382ea87eb174407d8bf308ca1f0c25543ed8742232401788cb229e0f3c9e382690b660f460fe825b870e096a1d0c5b312790e269e08bf2870f16442e580531196521458f433786760cdc0c8846d07090df61f5944a86ef0f54930436b89ee49021b2c3b701c245e4347834f876e09a40708492867309a410e417f82fe05e418ec11502320092184c11905590c061ae809126990bee41081d904390bce07d85d085cf0d5c9b342b59212220a150c5b1284e1ef20a7cb750b3e07f4590402f829e00bc5bf412b8256032a017c02f0022053c54c82b716cd0a7e1d4879c805f053c5bf814f005e0a7c0fd85630ace2f6c354843519490a7e0a7802f03c207ec59841e1878e0782114c1fd16250786175810b17b5053e0f0829f029e030c5c580dd8b2203720a7c29f03c2053c017822915c50a7e0f0814f00222d72142c1f916790786017814f03c20adc0f0801116e616443d6828503f22c92145cb710a922daa142d2d9161107860f08aa504530c9c02985b3151207e454341e180222a320a7c02f03fa08a40f0802f03f6322c60a83ab029d08a601781fd005e08a43e881e103f6164414288d70b950a162c888cb229e09e41424229805e07f40f0802f03f6036e27c8229160a2cf406d8b32845332ec60f8683106a19920f0c02f0516079401781e10fa208a214ed3c916d107862c885b30b9623248a5884f005e07f40f083ad0b2216cc2e588cb229e2fc49e4829d16d107862c881e0853b0fac0198b1483c316cc0f085ca85172e2c0fe85910b66172c465914f0dd62c2a143cb3d27922c920f0c8c92296213c0f288cb229e2fc40f08883172d0a1661186eb19790a0e20b852c84db04fc118c23105420a7c831426b8e0e060c8d7425b96121bac5b9424f8d061a1c5b9423396fa15345c4422b96ea507c5f942298b2208a4115812f119216bc49e4231a1820a7483b422b9232452c114812f109e132c59f4229964e07ce5c089c51719067e0cf8bd50a922f3a0f0cbef1676213c5c441dd8b461b3a066c3630c5500c601880cc816f148405b41d9861210e20e8c53b083107362d794f083970e3435541a1879a1b020c6c39b0e2101a6008871a80af01a402b418b87aa153a0b9c3d5049d05be037935e82af0eac22941558b66106a0a9c3bd09fd002e29d800a809b0e2402641498b260e7c03041378d065102017c137005e05242d988930b96232c8a78b7f0c4e2e2a017c02f02922c9a0a7d5050b5e32120a4c2bd026f2dec0178136828316bc2d98ca0826f2eec5de8b2d0243164400f40dd80a64f24344856b10d9033e5dd8bc700a62d8a017c121005e03745ae8b81019e2e2a06ec02f01ba04dc15a82bb03ee2a32017c0dd005e04da09cc3b3006504de09285910b5e172c465914f057a04c658586eb171504be13c8bf2824b0af45c0412181ba040e15e8b7e805f07dc01740dd81ba2ef45bd8bbb0b22450c46488a503ee040c54a40dd977a16bc5dd8b11178e0eaca8240db8f46070c23285af0b2215cc2e588c9119621d4417914f0e663d1c44184d3018e054c0b986e3104612fa067c5af00a502567968703005901e616382c5057e34c203ac79b0f2e0962038c1af082d004e12c933704bd004601780110c1e01d43e98079005e00442e08f210e921acc0a48079005e004c008807100ea033c12e921f0b962324465914b229e) (ReplayFast.packedGroup 6 0x95612a8b7b09fe2c9c5c48b8b170616cc1cf879c89ff336410142558a0e2dea032c4ff00ca09540fd8b7a84ab01945bb862500ca15cc12a83ad17162a3c5c685930b6207e45858c270b962d7446488cb00d2246420c85228ae7189403287d104ab2e2412a802f16fe2e142a385910b5a171c465914f03f204c212acb89151e07e45c58b0b0ae6309c5c18b5d002201a42a385ad227219949aa88cb0cee1b8441782550c3a3d1a306c60d0b15189603284ff16f5019631281fb00ca13fc5c842db8dba0b6a312c065057e2a4230ec1630166494a30dc2590bde518205dc669245237ea03cc8cb03a1019605d84ff00ca01e2037c2b9161101960fd87dd03f60ae45b1806f00c918362c093e88c0b54145b345f9845e522a2fbc7331bce02cc408447d8bee2dcc23e8b1e8bef03342f485730bd7309c5b545e982562c22066cb71184e2c7203cc0bb00f2033400881f90fa20eb403485ad07d60afca688fdb0b92232c5528033150d033615f80cc8a1f1eac88384dd08e21254383912d01dd033615c8a8c80f31f7405d850f00f201be113836304b201bc4fe80cc8a1f13fc5a4412f8a86143a05dc4ff025e02ec0fd85e8853b0a745ed45e983ee2c4205dc12f09fe02ea2f3c1ef241902ee05d81f9057e2a1a2f2c0cb1519178e29d8b168b572ac40658aa8825f04bc2d2c1fb0fb116765d990891759161e8a7882f07561ccc7a387b70166058c33b92528b0b22bc5d2458381962d8a2bcc1fb179104be0978595057e1894553456d96e63e5c5b3412f8b2a04ba23ec47d284515ae6138aa68ac714ec5fe454f8e3616b4a4d9421154913fe15e84ff16ed14a635c863d0a5913fe29484fe8a8f150c5c24523915e2de227fc4ff03ee0af458582bd09fe2e245c08b8b039a2d0c2918b5c8a7f450c5c0415da41a05ec0ae932c8a7b2e0c29d8b848a67167c5b645298eb21c2a293c65d180514962b88c108a470d8c871814506c6091a290c2c31611147e257865c8a3b16b43e6451b834e4832089c113029a3dbc0fa45198e0a13140bd88db2659145e2d185108a2b164c2ca8c468a1f1c643ef450b8e4a1f6a283c2c316b913fe1f080c289f70b0c5ba44f79762302c3928bfe89e314e43ba415b87aa0d7439b948128ca0cec33393fd066a045408c815b0ca20094045825e89d30f1c97744e7a45611bc24a91cf03b91396083805d0ef5099648e891904c901be6fd877f0fb90156037920300a9023604680870049138e2f0870c89c30454a1644bd847600b2259c091095e0532254c4e90ffa0e8c9c644a78d461a7c40144a587561bdc971918b2001128e41c8d32842313743a7420f841e08440d144858dde0e942fb447f960a0674587447b87560ea45844473874a0eac586446d897a1392233c5b52815117e353807e88b31bb425e93e288ab0af415c8b6285af2e2438c8b8484770f541ae823b05ad0fc61f88bc888870eac2214453807e2c52123c22722e622cc123830688a304045b4427f84fe4aaa223d14b109e2ef2220d0890829101e69986a7080d10d61ed924e885f0d0c587441d858611021f8c03f17790ce615e8b2684ff10bc13f4327a95a08341f842ef96222efc0b68b9084ff18f41564223883a1172064c0651685030e06180c7888e2dea061c2bd01770afc54a4065857a2d22007c22317c230240078b6f064e2c6c0fe82c51541003e6048be10446003c0328aa10e622e749e1890b0176302c0fc83e5167238945c38269278d02ee5f08065154230243418731173a4f0c48988a10b3a02ec05993c117d902ee007822317c201945508c090e622e749e187d1180e244443081c7075e02ec3e48c090dde0e9413480e710c6124c16582190d1e0bbc3588345279e2ec205dd1a90f91019600781fd0445003e58d822318122f8496c8aa103f62ce4061822318122f8496c8aa103f62ce41f586eb122a1fec7a3890b114a452c3418ee5018e02ec05981c30f4616744c788e300062fb407d8b9d08ca16f40f384a902ca21d40f580650a0e0f0c00740c3970e09fc5f640c18192030c0608b0881932a1c0648a8c8447088c604433185862dca111cbc317c20cc44858917114a220415e8b8704462fb41638aa106722ce40fb811b16360c9c21a4339857a2e1c16185bd0f422dba111c2bd170e1a0c5d88041058e0b0c5aa8b9d15422dbc11383b304d20ce41468223163511360a884148897071c1db80e6888f0b1c5474441858e2a3221cc12917e110d62e88b6e885730447a58bb4866330243138bc285370cc414d441386b20e1a208c4110826203a211c3a51ccd107e0ec841b84de009220cc3570ecd102e0fe871a880f210449087c480f301e456c43fb86aa31921fcd1ab06dd0fb6a338df887a30f7c15443a1823617421cbc02f0e350e1e1e987c0846b0f641d982cf038e3b741a9823524090d3e1d98269072e10da194c5ad0b5e3752053c353027100be053838717760f4444783a1014e0e1c5dd802f07da2c4c0e381f7166216cca3785cb01f6235444082c316ce0d3c2e8939917520ca40208b9487eb0b0c5b343ed814e0e841c38bbb005e2f945ed9143039a232c46a8b67105e220486483b3172a4b8c020881f17ba2ea404f8b308743029c5f380a7070e2eec44783a087a3004454c82c116cd0e863c48bda87132f2c1808b4c85cf1cf41ea81c7076a))))) (q (q (q (ReplayFast.packedGroup 6 0x172a22ac1110b5a1154215914b0b2646d2088cb3d02222cfa20ac53d1649016e02d87d286cf2324465914b0a6a20bc0f48d4713462c84608819b032a1052153c1d110322c5a110ca9d1c4a2ff20f9d14b0a6a3ab455341df83be0a9a0e5d32f127a2f8a02dc0330ae604c4019803f0442019402d81cb06ce07cc26783c7109e2fbc58a8bf1130613fa0f9c3c709f20bfc3e7947f0322120a0e5c1fd00b70d4c16783ad0b5a149c46488cb2296016c05483c708b23ab40f48d4704ea24b45528a8703361e12054cb3d11ba2c1202dc52706a60b3c1d681c700b649c46fc818103964a8405492d3044e03cc0f984599192232c8a5914f1d5a1794552405b86a60b3c1d685ad09f20bfc22c88c91196452c4588373078e3ab40f48aa3154a23ac54e819108da016c0b193dc86e72cec59e81f3166a0dcc5984235846a2cd22a3c3c70b5a1724a3f88c9033a24647a18bb68443151c110459d833a09422a3c03f006604c403281fd06ce0f1c2a384cf0b3a15cc699459d92e22ecc5da8b0f09ff150c2c984fe8a8f13e417f84590f9e51fc465847f033a453c2ce8bb486cf07f459d827b167a2c1499788cb105e453c39983670166151c591422180ca00cc09885271192452c22a8220819b30340668aa28ae7452c46485278b5a44e42e58593181911660e885ad09f20bfc2e4859317f5115669984b5152507ce2d68b3b167a150c2c994f10b9a2c944658cd91c9222c422c8b34807f00fc019813100ca07cc10143ed965a34cc5d241f387da06dc15e84f9052e07ca226c2c316d5101e5b194f1178d0a8e5908407161d09ce5d48f4b17cd03862c7853b01c108d65d68f4b17f90386a3f819d174a0b0c5b0403f88aa04c2019c13100ca08d401f80e100d22cdc2d9803318061a0c332827280672cdc1d68bdf0816108400f852718c211341b08dd5054600cc48e444d88161084226801d1809149e2058421003e01a409687d10a4e11346e98a65020900ce0198dd28a4f102c630427383fa2c62070c065026208d401f8b3701c2165415c8272889b1c6c29c882d141212bc2934273803e352a070c71b03fa0ae461d403f846a03841398131005e07f4226803f0b2615cc29c877d0bfe171c26085a30c3a2c522e3c5b30b8e0eb442c83610c49171e2e38b148c4b317c6e78033123a500a2ffc77d0a72164c01785ff0982168c037861d8a52110c48e45ff8b6601bc5f485c7831e14a22b9c593078e16cca2785c90216232448c852985462fca226c02f03fa04b43e885c10b8e03941c0844d0ae6042c2ff85390a5221622ffcb15130604122b9c44d0b2617043e8802f078e513c29c85730a5313042d188990a5115ce1e38593289e007c42c444d805e17041e385730982168c44c85290a7211342ff4529898217042ee84dd0a520cfa2ffc5b32831171e01787d1078e17fc26085a30c3a18942e385930b6607aca27883b0a72110c58446258c0218722cbc5930b66165a30ec61d0b2a0ae461e461d8572007c6a645ff878e1f3c15c828b289e171e0858b688b2f165c2e445738f9e117e1e382eb089b042c5f84273846a04c4032820104e61f4c84b845f0f5a09e455342fda3e20bf48a94273802200bc1008f130b820f4c3d583c70b660eb422684c1220e0604237827327d238cc8df87070a72137401685cd067e18f446488d301a111363e8844d0b261eb4291c77d1535113600883c70b6611340f5914b1192148c15c8d4e8a474f94606429f957e2acc55e825d053d04ae0958c7c84430afc54440e1846a04c403285230a7a03840fe827b16662c9459e9143119608841138b228a8f0d7c123453d9666073459e452380220ae45924507819631e227fc3ab0b66513ca3f85c9236e05c201fcbf1007e304222fc5930b1e08cc01f8de2889b042c07f8afc888f164c2ca8b1e8883164c2c78bfa84f7164c2ca8c20846b09ec11a81308843164c3ea427b82620af413d43a99826032c6104367960a2c944558b3c84f700bc0328131165a09ec0cc820284f7527c00f8bbc84ab1a141d4845e820b16541e385b328fe513c2e4805d020a232c8a788ab0ef508d615e8bc08467164c2c78dcc83e7111c46485cc836f0af4596417180ba11340ea413196ee05c409880651716164c59387d103e505de5ae81cd170105c6032820300ca2c9c09881b702e22e340bb802f170a14f47a5839316f105de032813102e22e345bd81991706163c3c48b8082e306dc29c8b270b662dec1de8b8b0a0e164c1cf87ff2a0a173c0f58b7f032203ec07481991c9214f421081770e6a05c41b341b7964e16cc5bd83bd1716141c2c9839f04f60524163950511960d045478b7f0192453c07182270f5245ca0ccc4d9040d064e4e28b808263019412a8b270b6606dc0fe819316fe24f4465914f0261064e5858b89032608cc49b85470ae22e2a0c9cb0b0b2a019459385b3171209541d685c91196064c5bc82cf06a623745c541938b2a019459385b30b92232c8a7882f12ca0f0ca3f944f032606642208b8a836f13fc1cb8b2717122dfc2d6893d0b2206dc46488cb171a452c8a78d3316f22e2c29181310d061fac11a44ff84022e242b9801100d2336472485470b5a13fc0b185c9119622c45c5846d170515ce59385b30a472d74a788b8a89ff164c2c78d8a84ab019412a802f16f62e145c585ff16fd) (q (ReplayFast.packedGroup 6 0x14ec2a08bce8027023c00984f90ab2018c16e803304121e541d683610446173446580f505a20bf40f782e504fe12e488490950a1a44941c987770efe097c116c22d1ea108d61298234811f023c05bc1f90fb1023e009806305ba00cc1048795075a0d8411185cd119603d416882fd05ca0e4c32a808f016d0bf61ed938081eb03d454388dd154903d617e80f4844713e429d949b162e17ac54e40a3a70247f4189401380c60b7401980690e36016c10483610146047c0f782230726154408f836100261e5c4544223823e047402d820906c20eb41ed81c904461ddc3bf8393016e023c1eb91570a55088e2aa84fd05ca0e4c32a808f04bd028e16e803300c601a438d857304460f6c7e781af0146016c104836107ea15463bf801287eb0d84796856d0f3e192c32882150551028e16e803300c601a438d857304460f6c7e7865507ea1c6c16e803300c601a42b982230caa0f6c02d82090f9e0d841d68f2d1d621e7c051808f0e5a50b434d85510b6209145b094f1176915466088b750ad62c82111c3db1f9e06a40d7805b04120d841d685470aa21ddc111457385ba00cc1ed8fcf035206bc031805b04120d841d6878d0a8d15b61b0878b00251546154841b0a8e0e3415192a1281d151e154841b071a499a295cfe30ea90fd6295845d011e4a8c39640a387b60724051834b00020dae8ea82e8844715547588f2d07b63f3c0d782a9071a09c410a836b0c92088a14ec29d17e1069e0d383f48837106c154453da24a425428691088a1f0e3485244ff871a17e410a438b81d20e2a261cb07169a167c5a04455874e16540ea40998b9a026446543f586aa4e0a1b3c3f5177506b632686530059069e3d381ad06aa069c137853d004907c61b382ac819b07c423d80cc865f3034a828be283e3223c2e588cb229e033414e8cbf039a2d9a066c88f18222fc43c48bc68133026406680f58bd22c7a04cd14f105e534404c85aa819b232c41788c912321654a0887331a7622bc6ac406380c607e43ee40638fba0cbc0f8806305ba00cc1af800303f603d426181ef096e149c34a80cd1196150c417914f08aa4834172822d00f6528c584856d1519130e16e8033065e0d7c0fd8003075a018c27c87d30a4e03344658543229e11541cb85f9055a0f4619a84c30a1d0cbe3ee81f90fba0fac03182dd00660f4408d85271196453c3ee83ad0fa6047c08e83db00060334197854307ae1154135847c88b310cc5a543d18fba31dc16e80330fa60e5c21b83ad03f207ec1f5832e872f0e341e8432f80c60cbc29341f18fba07c41cb83ad05ba00cc1ed84ff06be116490682e5030608b4135830f08fa1f4a22cc1f105ba00cc27f835f03f2000c08d80630b5a13e417f84588a7b08b492f830689ff0fac16e803303e2046c001839288fb0e34169833505550e5e0f781f183f60e5c0f8835f05ba00cc0fc8003075a018c27c83db039213fc2f08e13270211f407791570bf21f4c34893f30b020ab4287d2f1297a0cd227fc35f075a0b3c77e87a7055a09bc908875088fb018c27c82ff05ba00cc0f8835f03f2000c2d684598f9e11642e4434b8c9a097a0f8c3eb072e0b7401983ad039207c43e992710b6e0ab20f8c1f100c613e416e803300060eb41a594b3037607e48e28f6f0b5a0f6c03e82a91fb653441c685c9065f044446541f180c613e416e803300060eb41a594b31ede427400181f9075a0f6c15481f1071a1f4c25c847d08ba14e4088832e88fb52844864111879a23740888acc879b30cc61681cd18490446417811086970fac1a583978ba61f4a1a5c06305ba00cc00184f905fe156c1d683db03f20d2c16791e124d60dac9508fef15150d2e2f0938124d50bf6417942311ba2dca088d42311ba333205bc35f04bd026639994c715a9018e3ee81fb072e1c6c03487dd05ba00cc0fc82fd00c6044408e811f0696168c26085c303921f4c0c3846f013202dc1af81ef0e5648343a2873f0a1e0b942fa8318816f026c32f8305158e342c6158c27198902662e180b7117a18fca2340638fba0eb416e8033079a018c3e985a309820f6c7e781c9030e11c43968183020a22ec04c87070dfe11b619a8dfa879b1f740fc846c822307e408842fd8fba07e403482dd00660bf408e811f097204441a5c55123e204141e642fd8fba0eb40fc82dd006611b425c806389820f6c7e781a9035e170c0e4855105fa454c08285dd22ae1bfc016834b00c511b603481118222173422cc8cb229e115623e8aa5019a2a7423d908e883311c439643cd82f60092088c8fb05162164a0f81108727084c54543678552463c8c6863d04290a8e0b491ce84f309a41d9937e846b39bc1544221978207ce1618b6c817701cc05d411784de42aa088d47b16390416260925880b70f6c08b80e905ca481c396403f85722dca019c065026200cc01f805b0fa20d842d68111025a07cc1e682cf03fa111c08284cf04420f1c1b3818f8b5a172a082c44709f2063c11a83ad020a1d5c00e84190bc504164d18b210ac6041211acc11293600720c7c5ad167a2cfc5828b35031e3d0a0f9c5ad03fa111c0f982210856151c15185390a820eac11a851f2a0a09ca11acbd91e962e9a110c44704f22cfa0f9c23503a214ec464854712323d0c59f41118fa20d842d6811108aa0f3416781f3119207441108393088e) (ReplayFast.packedGroup 6 0x177c2d484cd0b1500de031800300920d8400980368093004c01e837f071a0b74019811b007607dc13b85d2807b0b74019806302d200ee0fd8037805e14740fb80cc80172f9c0298c108007018c001836305ba00cc1ed800b006e09a411391730f7e4bd432a8258806f002c009802f0a3a018c001836305ba00cc1ed803b0f7e00dc116803d0fa201f408e8403041100f6031800306c6002c009802f0a3a00ec01b822d05ba00cc1ed87bf096e00f408e92c9080603740608e5d00ae082201ec2dd00660f6c01d82a8806f000c009806305ba00cc370888f0b9623244658919229e00dc1b187a7031617c43bc85ee8077002c009802f0a3a12dc031800306c60b74019838d06fe09bc138803b1cde0c4c11782530d2600f40248e0f0fa20dbc104403d815a00f2024c2dd006609c4009800300c60d8c017851d007639bc005825306fe0e34189826f055a1ad431d879f0a7215642e6808911960dbc07a403b85ba00cc138801300c61b8419e888f0b9623244658919229e00de0b48013005e1c6c44782a5006e53240fc81ba8017004c031800306c60b7401983db039201240058269044e22cc240809b0c8e035c025811f07dd002e16e803303920f6c0318013005e000c25b804906c6011c01d809b272a49fc00580990caa1e5c3e887e7011e43cc8129109209e10cc09a8a968133018c001836304bd002e00982dd006607241ed8063005e000c25b804906c600ec04d8047272a1474005865500121f6402bc013005e07240fc81a10e36037411180c10131002e01780570e2a0c1422d800a81370b74019807d87b60aa202bc5890f3d00ee16e803303920f6c0318013000612dc024836304e208e4737822f00760b941c5825e80770b74019806300060d8c023827103920f6c009802f009239bc11784bd04de08e4079807d00762a6454f8a9d03f21f44060853b013101261b180470e061bf401687af06161e2c13040478c96097a01bc02f0fce16b444785cb1196453ca648aa505822f1a001c013005e018c16e803300060d843f380470976026c2ac808f006e047c3cc91db29062d2a023c013005e018c001835705ba00cc1ed8049096e015c08f8fd325fe011c05b947902e61e6c3cc8456816f018c3c7800280af3d4c25b83db0552174c13881f1055a463c324879b08ad0126009806300060b740198037023e00bc25b879b284900de031800306ae0d84009802f05ba00cc1ed84b70f1e00dc154803b84d209bc079807d083a2a5201bc3db0bc20aa40fa838d06fe15bc104817d1b960c5a001c013005e0b7401980030976026c2ac8037023e476c38d808f21e6409422c9108806f00bc2ac809b0e36023ca3a90f315322a741fe8a968007004c017806305ba00cc1ed8049023a047c25b80031fa60f5c01b840324ea0d3c1c940378dfa02dca1281730075000e009802f05ba00cc024851d096e047c001805725fe00dc0ac807b0dc2223c34a85cb2946232c5b38b73229e093c924400380260b740198049096e047c017806307b6000c11c942502e61e5c22d4173a3ae4e52001c013005e0b7401980490a3a12dc03186fd111e172c46488cb114a453c05b80030f1605ca001c0031f5208220b9c695053a00f407d869b05ee2d3205bc26904e202b434a86490079012616e803307b605cc0248e1701261efc1c6837f04d2466c05b8f9a80930b7401983db0092011c18382a882e7004c16e803307b605cc25b82a904d209bc079807d151505ce16e803307b605cc157c239055105ce009802f05ba00cc031851d096e0f6c0e487030dfa0dac15982cf02e60cf410a87af22ae0abc0d083b50d6203321b5c6fd07b6178415485d304e207c4324845a86171bf4185836a88370854155441784be0bf60a594d88353046c1ed8fcf035e06a439682a381be045a121c08b22a108e61c6837f24cd06ee2a78b1e82d31c0c37e877708d9056697f8f508027018c00981fb02b210943ec415982b20b740198013023612b42e98063029e07ec0fb83db054605a434891911c7e106c154838d06fe39bc18b879b1dc24a0c07c9317008e05342578417299652b45a5415985ba00cc25689050026046c2e981f700c608e41b182430efe1e2c3258651071600b41698f2d1cc617840dd815905620c4a121c3630236174c20d82431bf60cd437e8f2d05b21e7c0dd82b105f9106e1b18f0718e2011c07c423985ba00cc009811b095a174c0a781f700c60f6c154837f04720e343cc878b04ef499c935423985ba00cc1ed8013023612b42e981f700c6053c0fd82390bc202ec709839701f209dc9658559086e2ee41618b6484ef12bc22d81450552023413b837f29323ca211cc9050ba60f6c796855d035e06a435983350836025411c44ad8b4a004a11fc5e101f208fc18b4483895e115a21bd4ad0a821f82005cbd1179a2f3c0058bd887171dfc32582d90059004e03182dd0066004c1c587d1095a08240f780e9104d0e2e05b8357059e07241ed8209075a455c19e849d24ce03e424142a596c222bc5ba405b8b0a2f22018cffd20be00c4822401380c60b7401980130f561f4410482a5072e10dc02d42a581d20ed43d583db023a047c1b7838b07ae23641528dfa80b70b74019806300261f44104805b0e3616b41fac41d080d0bf61b183970ba6156446d81ff2699004e05b8012811f))) (q (ReplayFast.packedGroup 6 0x75c3da8c4e80c7000c0318c211826073460d406380062cf459286851dc9015e38482e91d22510c188404b8fba00140fe80030f9e2c8c2d983150b9101261ee87c70e7e106a023c6b30e8a0cfa004c0df0101001600480030402060416e8033040e3c4c3e980470e3616b4002945f0a8653c4606400585ba00cc0048003040e3c4c1008df9030231dc1d683cf07d61f4c02380d901d2073c26782990092015c02584b90abe09fc88490bd210a0f9c42888f50009015e012820b241a0da40dc404b8112097c1a5865308fa0ba437f8e8280930b7401980090006081c789820103020eb41f587d3008e1c6c07480630095011e2d184c1030e4fa423787070dfe137401bc335067d00263e982dd00663c4c001820707d60eb410080e9006e001c004803185160b1447d400787ba0b3c1b4927103160fec137800727b90026023800900061c6c07d804900620802024c8eb009248eca0940318b9a23248a580571a660b145b040098006080416e8033240e011c0dc871b0ab600dc07487d3040e0fac1d683dd055a0aa4978838d001200c4044806d097214f2018c02506de100c0b086d51d21002616e80330fa60ab435887cb008e4bc400181b90e36156c01b8201039e081c1f583ad1e2611dc425825f085a06b400481db1fde48ec018400985ba00cc3e983dd05520e34156869b0b5a169c00181e306261b84919846309120024a3a88eb0b922a3446488cb2296453c69994c915dd011e3e9803700060804074820707d63c4c16e8033008e026404d85db25e6122a023c0470fa600dc001820101d2169c10383eb075a3c4c16e8033240e170416e803307ba000c15682a90d621f1c1c6808f00ee01f4044806d00d501f6001807c811f1f1c34d85c11096097c32981ad098e084491985310a5a1b842318191088a0024a3a85b3011d011e3e980370006081c1f58f1305ba00cc2b08047013702643298ac881330eb41ee87ab08fa455c1cc84dd015a0cfa023c00304020b7401992070ac200dc07485a70fa6081c1f583ad07ba0ab415487c7071a011c03b808900fb0dbc201802503c61b84a0280b30322026412e88eb00fa012204cc0990b66173407888c9119604048a5914f046607a412883710f6a36ca04cc2c51649011e16e80330fa60ab4358869b0ac210b42e084f90b4e000c12f8653089e11240d68da30922131c10884630a6e1b840c880090b66011c047c8eb00fb1724a3f88cb06e20f0c8a7809c808f16cc2e688c92296079c0f481330786406c47490028013011c02485cd030a16bc46488a509560024099902f063e400a01bc003040203a410383ad07d63c4c3e982dd0066018c0da803680c70b3c938919b04de16dc1fc405780060dca025c5ad028e172446488cb2296453c0098d33168d012614f8ac0808f04ac65640378006173446488cb2296453c00985b3151600dc0f583c31986032c67c4037820233242cb8d1c8027141c6374009858a31ea001c06300120b740198003029e1e540e482690e0a0f6c21a811d023e004c10b8209121e0fba009c11f023a082448784028013004c031800903f607dc01b85ad008e0d8c447804a808f000c031870500ae0c64009800903ee00bc16e80330236011c2e981a71c2603dc1ed85c500fa13cc0bd81ff0092044a03ec11b034e174c38283db0aae12c40a6808500fa0dfc0514057802600240fb888f03f600dc2d6804b8b96232c41784c2803720c4465401380c6006c3cc806300361e0c001800905ba00cc08d80470ba6018c00980bb00361e6c241835706c61c140ae8f6f03f63b840fb88b9066a13cc181861f0cee012c029d4ad064e08340de840080970f342ec86651a15011e2d28008807716c4194401b85ba00cc03180030012004c0fb81fb02361c141ed82af003616942e983971c2600ec1ed870502360abc2d18047004a13140bd84f4808f0ac472385f9066a1f1c990403b85ba00cc154837f0626058c0a383cd0bb234dca0d81d48037046c167851b23c20a8c01240138aa604140d44009801200bc447871b0b5a172c465914f0036004c14e401b801200bc38d85ad03f20fd2004c00305ba00cc00480e90036179c172401b80c60b7401980030012320c25c801b030207e41da85a30e0a1f64770839727d21ac418b85812322124200dc0e903f21c1426f90a705ca0e5c3ec40098412018c001870505ba00cc1d68361008e012c0318003075a0b740198361008e014c004801b0fa200ea023c2d10a3100ee02983db05ca4e04029870507b607242fc915706260c4434881d904de03bc01293f31c8e15ec35a86b71ede011a004c70507b607242e185530eb6057400482e50832441a00dc06300060d8402982dd00660f6c1d694b30036147422385cb119600f401d40538e0a22b40c1912d0aae12e48b4404b875a0f6c0e482cf23c212741889267083d00f617293808077018c1b083ad0221006e1b083ad0e0a0f6c2a9810505ca1cb400d8546806f00bc1104013911e172c465889f01ba030412794288017002c5ba400385ba00cc001814f05ba00cc001811b07b60aa416e803306fe0e34001811b0026018c01b8363007a08e4189803b03ee03e42e94049a69a12c201ec1fb02d21f6201bc2dd006609bc138801308ea0e541bf838d0006046c0178063039200f40248357006e17140fb85d3047e) (q (ReplayFast.packedGroup 6 0x1416e803300b20ecc0018087006e00bc447851d0b962324465914b00da0d9422586b1069901b68a7888f005e0204036807d0b9e34cc042847e810f01343ec408597521bac5da40819806432458c407d966204dc59e406d87da2c445e390c9107501660018207009b001416e860f006500de3d583dd1d760ecc07280370702039a01bc0e5009209e401b802480132cdc2a08b2e800b000c002807d010e01342d68407073e0b0c3024005810a16cc040807d0012101c0018199077a11342c7800505ba00cc16187ff16da173c0708191059e0d5c9474009810201f4042800505ba00cc173800905ba00cc042807d000602040cc8087000a3cb4044808d16c6016427d83dd0aba0cd45a0836300d902360e6837c8113164c2d994f105d61144546408796e60b0c5e3407d800a0204042807d010e102c04482dd00660d842d982cf0fa20b8438a928f03224a7c045d4f116e902262c985b3011253c41288b60811316cc0ce94f116c1021e20582dd00660f3c04388c90b9a526c2a08c8317ad021e1b0914b1a662ed416787d10a6a304203ec081010a00143e8909700fa164c2d994f10b962dd4465914f0196016203ecbfb1822163c03e408580061052040c0030406000c00287d1088e10540408b75138a2da2040c003082a020460881cd17e5020622382dd00660f3c4e2808108f6032c485914f0eae3dac5d54081888e01f64e28bf080ef00bc1398bde80b32dac5b4858f1389002e4e28bbc800b000c002888f009a16b402588cb229e002c20382c316e604dc5b3400b800a223c001804d0096232c8a788c92296015c6998059059e0b7401983d50b5a0d4c29a800b000a223c001804d0096232c8a788c92296015c699805906a616b416e8387006501665d48b6127922ed202bc287166101360178b3717be2db402c8c02809716b40e5401396820b0c5a44009877a0f0c5d24007805e2f7c2998b18800b001400384d918ee000c16e8033040600243e982cf07d60f3c1d6801303160fec1b485f9053600ae08c802a80270b3c1e783ad009252cc17087c70e821d1c8d580df0102009413582e88013000c002800709b2080c1f582dd00660f3c1d68049002614e40048a0903721f4c257920d011a139c230813b05520ab41c694a107a1002626087d30bba0022024c26f022a11c406a80b0806f04649c04013800a001c26c800305ba00cc10183cf07d601340dc920d0fa6004c01b806d07a100de270830901be00940c1808b2919004e0018005000e136402680130e0e00dc2af804b09e500de00380130e0e176c001804d000a0b7401984d904060eb41e783eb0372018c90684af00ae00dc30991f9092a058c059804900ee15942c985950842313c2dc8c6c80ef172446488cb229620bc0e9807700fa30dc0e68c4c80fb34cc58c407798d634cc627404984f6012492540638b5a201202bc13f010e151a01bc4af0006136410183eb05ba00cc1e783ad08b64e5401b814d0552058c28740138006001400384d904060b7401983ad079e0fac02687d300ae000c26c86e10bb20f340a385c91192232c8a5914f0026134c6948d3319f1015e23e8e5a809b000c002800709b2080c1f582dd00660f3c63b87d300ae0134036804700c6195a026c047079e0eb4121825f027e02140a2804d022e0f0401282f509fd018e02383cf22a61bfc19a841a80af0b740198003000a001c26c82030fa6168c00487071176012e0b180368093453c417827b0752161c0ea83a718fd00de1e68147006e232c2e485b30b5e31d201bc82f0b0e4ef2004c047009222e401b4007800e002417f87d30e920b843ee40098006001ca39828b033e0bfc63b800505ba00cc0da80910fa621643ee83ad03fa0fac02387cf04be194c02583c300120e341698335207603ec175400985fe170416e803307ba000ca39853900ae002439f84c71361012e0e68bb480131f3c12840078012001400182dd00661f4c1ee8063059e012c0c583fb06aa4bc409193ef235601340034063800a0b7401987d307ba012c3ee83eb00c601b6117825904ae185409f823480c7000c004800505ba00cc3e9804b0fba07f43e7806d119620bc1f583ad07ba31dc23e806301f604640a1813f027600ac12f839922ae38fc056849724324f740b18077289e0dc41e181d5161d01de00180a880c70b7401987d307ba0014025847d000600243ee81fd0f9e01b446583eb075a0ab43599199082e195c25980b300c601dc58e8b0f162e101458c4077905e2374a638b7280db0a9c40285c880d7048c8cd4063a29e20bc1d487331679002663b800505ba00cc3e987dd075a0fac03183790eba16dc0d581b300120dda031c2dd00661f4c3ee804707d600140fe83ad0b82000c02580630ac201ac32b8613294247e41688619250647a406f88e080d7011c0fe83ad0b82090c12f813f010a0514415811707ae0094264852d0a5e18649ee406380960b7401987d30fba00141f583dd0122097c329847d00960b74019800518ee1f4c3ee83eb0122097c32984af008e07f43e783ad0b820f7402b85ed0e7e131c10888130dc201ac031853080d7012c16e8033000a31dc3e987dd07d6024412f865307ba0eb402380570bda0844370873f067e204c26384af03fa1f3c22480d100c712540c880b300c616cca3f85c906e20f0c465882f229e) (ReplayFast.packedGroup 6 0x7348a180b11cce2c2446a867701ca4704440829100822c3c39b8351257e08dc19a4121818a16b4090853b08f1048606281510242049615e8b8282430e942c985ad0052049415e81cd2286399c5ae88cb0cee0394417914f1e8e3c9408ec1630bad028e0fb80a301a303440fd80c5019a0e942c98029177a2efc8a185a3119620bc8a78f470f6a058c37085f709e903460fd8b10814703142c985ad01a2028c1ed811b023a03cc5f9411d8b2607343c4924f16e9028e2c983e10146172a068cb210f122c5204cc4f9013103160fb80c501a2111c5f8914311aa220406a81158082036e15e8bb51716056c5ac40d181a203560fd8bc681a32c7c6068447265e235444083a3023a01041618b8b176a0e845b940c583ee07ec5e38c11088e02263c48bf080fb2cf403e8c0c80bb070c3d1826480972ecc2808bb4805300bc04485b300520174025822900962f94082805d011216cc0628b7f0b9653c446594eb16cd0316025810503c20222025c00300ba02242d9804b174254140fe84728097008c02e87d100ba07f404485b30fae303403e8bb5020a012c46488a501a203143d08bf081a302242d9815302421f5c5f840238112008c2d9802f0053000c08a8b9a8047000c082805d011216cc01183cf00522e545d1859d079604bc49e8b8f173e23241ad931e805302242d9816100ba008c0fe805d011204b40148be51626007498d8b66805316cc01487d7018b05cc58f4023800603145ca8ba3004604c2062c0890b66058402e80890b66056406281fd026503160448105025a008c4bf8be50d4e500c12a8e51123a066c3c280d4816f30442808c0e80bb02242d9800300ba2eec0b48b9080bb000c04485b300ba01de5ca80db17410176082807701120ef402e85b307360454068806d065e02dc5d4815b169902de04485b30736045403680b70fae2ed205bc0890b660e6c08283bd022a0344197807700ba056c3eb8b5880ef01dc15e813080ef02242d9815c80bb02242d9802f0006017403b8be7180a2f245d18591077a0e6c0368bb705860bac1798b7480ef022403b8bbb0b22002a03bc05d000602242d9802f020a03145ca8bdf00ee0e6c24f8be3016e23242e48541071102de05b944b06820182062c08900ba000c2c880c5020727145cb40c5811216cc017839b018a24f416188c9125e2db47738bae818b02241cd8f4b0b220f2c3d285b3038a172c3ed88c9229602dc2e780610a120d0496a944b08ca2eaa02ec08902060224062805c82072f9c5c6812117e501760a381030046164409b80890b6604b409889650736271449e82c305d60ccc3ed88c91196233c361869d0d421b148a580b70b9e01740304089805e000c0bd81fb011105860b08be6822b00bc0b881148113000c017808902f72cc459b8b290b5a1f5c59e408983ee02220a7cbbf022f03345e340898406000c04483db0236045c5c882c3249e2d7a08bc117005e053c0f9814f06ce14842d687d702e717545b941718fae300a0b0c7d7182102260448161022f2eec08b85ad02d31f5c5e34161805e14740ae415f857a2e120aec2bd02b32dfc0a9c7d71715054615e8b0a828f2eec0118b7a826f00bc5c28023022904ce5898b0b00462c82095cb85171614045c440a39192232c46a8919110204cc0518bc9164204ac60840a3831a132c58a8bbd01462fc2099c8d51102232c0c68b7b16162e340518b8a81332e345c08b8905ae0262044c03300ca2ca2043c8cb105e4504464914b0b9e453c1de839d0b66165408f84d3010e136c04440878b2a021a095c3bb023f0e8c46593b911a904761dd80d082131f1c298410787e61284084810710ea1fc428486d1097d043e9ce9161280d01763d2805d038a14240ca872110b611a4087881704ce1fbc3f287e907fe086c16f861082330e7c2c985b30f22399a08bc02f178104560178bde8227177c11d4111833e152a062c3bd01890416447800e80670b7401940f982be0b6a07bc3dd0f8103d635f818881e716543c940f183de03f2077c5cb0197232c417914f019503a67fd825a81c3038458040d7868a0b341789132819717dc221401d8196035c00e40d987460362070d41f1bad03662c7816d0035035e05b890a803716cc00d85c881ab0f2ca278503142d01862d8806081a316b42a18348819b10a40e84061877e0182062c3cb078e35da042cdbb010a34f205dc2cd068a0cb2040c157119500762d985950b92007404040b98b2a16cc2e488cb105e11540b294c70172031446687f7119e23bc1e18251068a0bac02e86630ee620043f686f10dce1c7425387f50cfa1b22040c8c92296496c465882f0b2a0e9c22a94c7018a05448a581c50f4a0f2c1078080816f452c48c86f924b501b61a1806c81631ddc1958dfa815b19cc2e540a9a91216b462d809718b1028e96883228133150c04c40a184fa436204ed2e3105e232c2a485690511026e4f9890a81331a941504091859a0d14254408f8a822f02046c90b122a452c3fd81e90113452c3d181c503d6083c0b8407d8a8601f2043c3bd07561e8c2d981c50b925054a3f88cb00ba20bc18681d701421dea042c1cd1b7102064e2925b07e6381a03ec3c3033a16e42b2947e80db06740a9404d8b66235a002c5930b2a31b2001c00505ba00cc02c8003009a1d4c10183d504d2071c17d404d809a)))) (q (q (ReplayFast.packedGroup 6 0x16b42c98071077a1ffc06281e90e6e064438083bd0b5a164c014839b06ea052450386e10a72150443f81dd0c062f3203ec063019a16b402580290b4e01c416e87ab00fa0f642268125010b0edc08b874c80c7012c01480710736011c04281f7002e2cf4601806300da036a042c04b03ee01c41988071167a1104a3782bd01f615dc5c5407d87362cd40368bac8097012c20e8070809701c4163807d010a01a42d6804b00e21f5c54c82bd007a2a3a042c04b00d216b403e80cd010a01c416e82bd02562e0a042c7d717b901f655282c700e301c40fb807c802f1cd42e081c70f56130488385530a5a11bc238859b002e069431e837b09a101f6002807d010a03e203ec00500e200a407183b7028203e41d2807c810b2ef40e68b6280fb2cb45de877d1cce461c5bd4071838e011c3d5804b0b8a01f439a8609005e0214883848d0aa611c49c484eb00e1021603e8011000a527c04280f9140624543018bbc807b0f7c724844b121e05e401e407d800a1f9c2d6807d01f253c45b1407d800a011c3f385ad01a201f407680f90b260e9407085ca81f300145e340e19cce232c33b914f0f6a1b8408e407d800a1f9c02580050b5a01f416e80d101c203e4095c3df0f560edc724811784d2239c07a40f9822e0212070c00501c2033415f8d7281c3001415f8d7481a305a45dd407d95e603345784079905e01e202ccb6328422c42025c005040d011e00287dc807f0014104402d8406001601f8005005207ec0fe8059075e03941348037052619dc3e8802d16522e842d984731ccd00b601f80050052016407280b907020ebc1e987ab04d20e64165828d04320a4c33b81fd088e00b458e8b1f161e0d141d286ef0d9500b6002802903fa00fc02c81fb01ca09a41d782930cee02e4025838107a61eac1cc803709261b5c07c82cb051a086434583a300fa011c2c6802d05b20384068884927ae0c7407e40d18746111c068816327d2057442986ca81c32ed4a768b2a80fb018c7338c02809716b40a3804b0cca01f205cc3d300de1acc12440598fa20164041c00316be2e840e68b9680b300140fd84150b66020c0028029007e07ec20a85b303fa111c2e588cb105e23248a5805907a605745b9899b181a2fc458f845502c647c45eb854d0c8a02e45ac8bb506b21d2419b405980b202a65b68c03039a2faa02cc00503f6018c002803f03fa07ec20a84470b96020c464807d229605cc0254005807e02a4307805903f200fc00280a900221c6c2d683af0a2a172c4658ba121922c3202cc059000a02a401f8269152203845d08b29172e04040aa86770d0635045ca40e1807e001405480110e3616b428a85cb1192232c8a58ba1075e432460b8d331886104c61440a9815200140b3800317422d7c61381f9161902a6002800317422d7c3008b28812f03846ab40058fa205640fc817b00d216b40ac803f075e025c0029489031e232c417812b181a0e94a8290c9015104ae280812b028d00162d6803f075e05f400285cb119630348648b1c82fb00fc1348eff03920ebc07385c505ba0f4c3d585012272232c4178447028e05747b988150b46058c059849300de1b5c07c860c82f7025c0ac81f9088e054c0bb817b17de507c5b8417ba2ea1bbc48a8ea91146450c5b4417796e6507c5f8417183620fac05740978fa2025c0b3ca8d02ce2a920acc7d102b201a42d68171020a172c464914b02ee0e94280832e82ef16b401f8b3d00fa2ed40b9c41316b105c6100803f07a60564008806901da018c8d486770fa22654037804b084601f20acc7d102b2020c2d984148107164ca7885cb01062dc20b3c1cd153505661c18b72825715f45f2406f84d20ebc8d48381113900fe03781fb007e004403781590fa2019415f812a82b301bc032803f0fa2025e00881590e3501be01f806f03fa004404b81310fa204aa04bc03f00de07f4008871b0b5a00cc0b3859302e2092c59480970fa22cea0b8c1fd0a462a220b3c03f00de07f4008871b167a2a94756914b119244e43e88c0c80df111c03781670fa204c45c49407122a180c5c0416780de00cc3e8844702ce2ca43be8b9682cf059c59d877d17dd059ea0389151146450c59985b30b9501be2238b8b08be2cf201fc03f03f200fc0b3806f16162d7461381fb151d01be01f81fb00de0afc546406f82ce07340378c271535059e01f8b73058a07ec552403f882a058401f86010efa2da20b0c1771715057658f8c0d013a2fea0accaa50a022a8a0a9c447163e2c742bf8b14828f2c7c2808b1c826f01645484133a8224b8c6a84121905e205208ed3f3281e155ca6e40d185da3dca037c06f161503166998bab109e2de201cc1f7018a000c06880c500062e5c062806500062c345d084730f4616540e1896b023616b401481cd22861e247338b5f1192232c5d186770cf21a0445a882f229e174c3998f471e4a064401c86e1023a2e640b3846708121ba42358410823b20bc7a3816301ca494a068c1fb172103160fb80d101460f7c06281210236033408e8be9039a493c5b5411d8b5a03140518121019a1404097811b0ba60b7427c811d17de02c409984e3175636241dc8bcd023e15d2099c15b169d047606283a50b2616b401491431cce232c33b882f229e1ccc7a38f2501660472097c11b0ba600a402483df074a164c58a8b17163a) (q (ReplayFast.packedGroup 6 0x2cc03e8295037e4b44620867700422dac8d482ee8113002c0228089162d022e0e483d504d20ebc8d4839901d60b5417280fc8113002c3e785b10b92232c417848f00f901160198023008a20dc48b8005118a3042042c91900f322bc587407180162a1a030c3bf0736005c21f806125621c541a0869b0ccd019649f833a80470014011405780160822022c069001601140028133154d00ce005806c804700cc5fe4007801601a400340118046002e00582c700e2004403285b100ae164ca788b61048a1a945b4405780ca002c2d88071080e07e402b407180220194001800b025a01a40388ba1171e164c1e2850a80e3002c096806900ca16c400b800500e203b403c8593074a399c2e58677119246a448c805a80f3002c0968069000a2f1c215828480e316c408285cb119224644578bb50fae2ea2008c071001601942d88011080e07e420a812916d253c45f8405788722cf2008c0570006002c09680170022013c03c8b90809f0f541db82691c9203b48d4828d0926000402782a904820924473887306b20a0203cc0571c9203b4005812d00d2005c1ea80650b6201e45e38207121e05e41d282e51cce481c33b83511ef64fca02bc00b058e041403285b10b96232c8a7808500ae160c5e34057810a041403285b10016172c465914f00ae04142d885cb1196453c094829c810b04140328003002e02245c887f30109022600b8269020a01942d885cb11920f5406893c703f22cf43eb8b3080af07e402b40878f122e5a042c1f9165101960028065167e1a5c038c2c7001501962d980051822022c0028003174630441d28065002e09a46a0867729d901962d9800500062392005c065010a002c2c981f71679002e0328085010e002c3c48070810f07dc599408580e2002c1df85b10006005c04285670b262e841cd8bf10dea0b0c35280fb16e605d42e88856810b002c03881190111002e038806503fa2f1c2c981f700162cb2041c11917ad01e6001814f172101c603281fd000a2f2460884fb000a005c0fb8b3f0b66000c5d181fd17920e6c01482690be501960028aa700ca07e45448aa50b26271454d4065952a00145538aa50b2624c200fc6e109d9005e00f8065002e01e40fc8005171a16c40fd807100d2020a03cc017003e2dec5c08005171a1e242ca8b0b03ee030a032c087010a005c01c85ad003e019400286bb171a2c2c03c81ed0b2a0e8c12280990b962de41ad88cb171620bc8a792d10f6a3dcc86d86e102c6362425c4087802e07e4042c0170072007c063408396ba50745854079803e005c0328b0b00662e0a038ca8f003f007c0388079032e0fdc58a407980f201c400f801703f60f24a688621153501f658f92e317f501e600f8071057a0f245de8b110d5e16541994071802e07e400f8071032e0aec5de4071802e07e400b807103ee01a45694071802e00e415e8a9480c701a4115401f800a007c03880050af2005a00fc063000a005c0328077003e2c849dd8bfd0b46164c1dd810f023e303c03c803b0b9501e600b8065074a0b7400284c102ae154c43e943b118e0f8a03bc005182101c615f8aa680c7007c00b802300c900ce03c92e2804700cc0028023005e2c845f38aa7007602b2019c0050b2a164462e401f802e001400f82bb03ee2a9a00fc1cf03ca00148d64017802e2c9c00f801700660f240318b050b2a1884599406383fa06da00fc03d002f007c00b80630b26064a031c01f1715005e00b801f80c60fdc0318595000a007c5f9406380e2018c229407180c601b60028b2080c700cc15e81fd000a0fc2025c00518222e8ca038c0e808f001405b4045800a16542c78c68806701140198047051e2c9a023c033007b001459f40338066011c094803d1701011e00b803d806600f425a88411242065c0028528807b00cc25a883f0ff203fc2d987ad0ace4dd40028bf280672a3c01685b3078e2874490884103be07aa016c005154d005e5c680058006005c0418047005a0f74218804704ea04b400b80050a2a00cc5d08b29161a2e5c0439142800b005c0168005005200fc0414005802e020c019802d07ba005c00287ab00d209a41db85ad00ee39244738207007a03d2023c033002e0b1c548403f87ba1eac2d380cd010900ce0028017172100b600b8131057a005c00280331721005e016804700c601b40258593007e00a401c811b0ba6005c9dd80712286232c08f882f229e0ee403e85a30a222d4c0ad8bae80fb2fd40d88bac80e317140e487ab17d62fa405891070aa6537200bc03f00da012c2c98063005a005c0238759162a16bc8a18429025d01b6031802d008e00fc0148039009601b49dd81250b46164c15e8b81170a02048a1406d80c6005c0a8404b807e012c031403f802e00fa031c017000a082400b8005162200b42e28047005200e45e087350c122f1c9dd8bbf091a154c2b884c1035e0a0a025c017008e111c5f88fbb022900b60168017809607dc025802900e2011c0368063002e02a4066815e80c7018c2c9804b0052169c03882dd0f5601f41ee8085082a16cc493844c80fb164c0928a03122a228c15e853e80db012c0148071073616b403e80c5019a105403682c30096011c5b0815b168103361ee85a70e9a09a40bf82a8818b018c03e8071018a0af40b040c580e20ce402580290b4e1d340b1804701c6) (ReplayFast.packedGroup 6 0xc007400b89ca07a2004c5c10211001e08080ba800b1cc4001c0030022001c0fd8004800f00240038b29000e002c2ca8102800b001c00580050b2a021c5c840118036002c00b8011000e309c5af401b8012002c00b80110cde015c0038069016e00cc5ca4017800e2e82008c007026d002e003800b161900160028ba2801300145d180078036009c2ca80110052001c29c80230b46147c00484c10886232c09e800522862fca004c029002e001401d802d00121504a78866501e62db433b804d011d0026016812d002e2f4401c8009010600745dc931b16c900b600294cc8047006c01393bb00222fa40028bfd0b6216540148017039a1e243328b6b00462efa013c01b002216540028c1117e227143c480d51679008e33b804c80370044045800500162c842d883a50b2600a400b94f11cce2c2433b8b15009a1e245884011800e006c00885b1005a00bc2ca8031004e008c38d803d0b46055c372403d804601a49dd8b6b283e2fa2011c5b10a7200cc01e8022806716c429c8033007b168c2ca80ee806713e42ca85b1002e0b1c14b82f90b95009e0178007003600440168031277616c42ca8539004e2a72018caa5006201a40bb4031954a13e42a0949b17ae16542d8800b002e50741638b73178e172c46488cb123220bc4578f73176a058c1ad8d8901fa1ddc032402f802216c40458071005e01a400594f1161100be1d285930b62002ca7882c71cce2c242e58b11119201f4042402d802200b40188675005e04142d8800b002e03742e582c7119653ac0684031802200b401785b10fae2a62017cbe50cea2a92016c5b100162c7c3eb8b128023001c0028011006601dc01680630b2a14e400285ad0ac6009e2d180ee8037001c29c803d0b2a006c2d88027005e0104034871b0062168c260809708861b92020c5950a7213e417f8c0d0b46032c293402f807a006c013809d0a861534034871b005e01042b886ef291e3aa45b2404182ee2a92017c00b02ba2a745b588531d51009e01780270e35006e01e800510ca3fcc00d80110a4a1c6a01ec00b02a5009e7ed85430cea2f8a011c53b16d6507454e401b800a150c6074007802e001c011801b007a1e942d88041038616541d185c91192009c02283c5059a4ac40d1869b04c6043403040278b6216542e488cb105e4b8c8a78029000a026402c888325a2028c0138bbf1782145c5e2404583f62caa020c01b000e0104011803d0b62011c1e2800b163e011458840478b62002c6278c49077e01162178148807b001c011801b00660e8c2ca8005176e2cfc5f981fb0b5e2f2446387228037008c003803d025a006c1e585b30016005c5878447163e1724958944f074a2324497869b01f60c9458882632075006e2d981c5002e0a642ca83a301b2006c2e4816b02ca23244658047024100f62d980070052002c002806d0b2a03642e488cb18222ff48a7803d0b46012c0ab8c048047001c09680170532008c2d88045038616541d185c91192232c41788151ee64b8c0b58165008e016c0fd80618052005c59e81bf0cee013420a405b802e0a6409685b1038616541d188c9119620bc40a92e31ee605ac0b28047000a0164051838f1782144c6014059965a144c59e40479232452c3d283cb1c0e496ca0088f1041e041a022c007008a011c020404d81ca46a2020c00b0081011e00b8045004616c400580470112008a023c35b2896232422385c8808b008c005844700c101060fd8b048047001c01980230052168c2ca8017000a304401e8c050ae20e3c5f98bd9009a182c2e48081181d00f62ca8017000a206401c88cb167e20bc8a78487102a379c4558bc9016619dc8d48b74804700cc0038017004600145fe8c0501b20e3c59f4007808a00f402385b100f216542e488c911962464417914f0082016405b888300b61c6c00385a302ae02c4551405b800a22bc1529423152501662d885950b92232448c8aa5176a5084457806916e501062d885950b92232c46a888111922464005800500820264968802700b2016c0344099978e2ed41a1802680f3011c2d880450116164c1d285c9119620bc8a787b50dc201e438d8007098202242a9914c811316c40458593013101e601e80470116164c2d885c9119224640058078808f011400280570066165403b8047016e022438d802f0982154c2d18443119623042e4403d808a002c02b80a90b2a0e8c056803d0b621724465882f229e20547b980b302c602fc05b81bf09a6030433b86e1018650849298b668187453c2f240bf8b2a16c42e488cb105e2054059835b002e0f540058aa50cea50845f28b7304d201bc39d8065055100f60228057015202b42ca8077016e022438d802f0982154c2d1943b0886530401e40b7802e01a41d787b3103102b61d18595002e02b402385b1037e172433b88cb105e453c40a888301662a8c8d480b1a8422dc2023c04700d200145538c0f23122dd2056c595002e01dc2d885c91192232c48c882f102a2a9460680bf16e601a43e188be8153015c04583a5006606fc03e800b0bd101f633b800b002e01f43418b1281331724465914f1106002c58e408b80162c7a03ec40f00f9010654a8041152501860308b10811300142d68aa728422dd203ec08b0401011600587cf002e01142d885c911962354417888101120e8c40a8f7325c6))) (q (q (ReplayFast.packedGroup 6 0x11c1d7802700b6003c3d1800700ae004c0fe80e50096070c1d5802300b2000403c84cb0792247448c914f1bce19dc14982630fd2029c17180648047003c0fe804b00ae22bc48e914f1bce19dc0268079006a07ec0404013804e001c02b80130052003c3e98023015601cc01d40238052001c02b8027002607e4025805925ae2474a7580aa802700a40948080800f09d402d80270b6a003c3dd800b0006008c0148097000e006c04080130096013c055401b87a607e42e281f5003602d2003c7bb0016011402c871f00520ebc00780650dde0b341a28007010207240fc804b01221dc48c080b500da14e40b1933301cd008e3dd800b008a009c02d81fd0162012c040802300b20224015806522ea21a4282402b8162020400780e5005601e4274883b229e379c33b8f170075008e058808103fa012c0008079004601941a981390db1008e0008079016202040fe88090095004e0e78065008e1f4c00980148007016c001802680273894765800b107645fc02240038006004c014808f0006004c01180f10006004c05a40238052064404081010046002c0228047006e01e427486a900ea20ec2b3914f1106025201bc191010200a4080802300ae07040dc8299070a005c13a844b0029005e04780288027064400780b103fa12bc0dc80810096011c000805500f213a415c883b00fa453c0728de7029a19dc17e400380de000c0468191002606e404080450016008c0388101000200a2009c0b1093612e4022802900161f44352910f0d760b14078807c800701bc24d8191002602c400b84b90abe002c3c087d10d4a444c88780030d763bf401d4017816212e400b401380de126c0c881b9006e000402a807120de004c038906c806f01bc24d81c1010212e42fe80288027157c04084b90016000403880228017015c00587d100a601a2005c0570176181c009800f008e004402d808100c204b401f802b0fa2012c0328069004e002c48183bd103e0d04024883b006d02ee02b80b100521f4405bc2c700d102d601480ab857e01e2054c2c5005101ce1ae85d100e617c49d985ef0c9623f204ec3eb0fb9025604b8064808310f4020408d8a8a0102041c6450081013e3a9804e80eb16f4054405f80be02ea039c5ed022500962d0808c802301d400882c700510046009801102b600ea008c7d1002201cc0128047016204b40348049010e1e8c04183e310f6083c04080270016012a039c0130aba1ac43e8806900a600fc1b24011812e00441ab807500e6425c0588083008e0e7c1a083e310fa453c04a9441058619dc03e8df3001d02562cc806c80e71f44039809680eb1f440344011812e0044009c7d1013900462e080110aba1ac404a8f2d066a1cd43e880ab0f3e004c11780748157194400940a39072351a009c7d9019200ac00940738162080a037c40d008101ae0fe802880c7402c09a904880a301a4024c0590686019201cc3e507d20e62005c2c310f621f48a585bd077a002c6a1403799ba4d0c6a34031809601940b6806c802b00c403e808100f2005407e4031825a1da200ec01d01d100be12a80ac805700dc0074025831a018c1ce80308037188c00ac7d102e2046c0e4893f07d60fa400d8dfb243a005200dd2f1067500561e782ab044a109a000c03b06b200ac0fe8359005e005400081fb004a00e41c6928f0fa61cf418087770efe1e04091825f0c361c340a2814b09e602dc24a801a80731e9c09f825f0efe1f4a017c03b03f602041a0802b268a015a015c015079e52043a383690f8e04fc155825f04ae185c10a4025802a0f3c1d7826901fa464c09d863b2352124c03790a2802b0fac00a40238b7e4e4a00ac66706da008c1f4801480470f549b5401586da003c3d38023002a037c01281fd0002050c09f802b092a095c33b80510072028c017402b847a097c6d18494804b07ec34d83d504d2034c249924f016a03ec040911b00ad008e83f82d5004a0124007400185c200040fd835307aa319401587c700d64a4492b80730fa61e043bf802280d71f1c39e87d280570b3c1a981fb000246ac0559290800307ec1a983ad0ea60f5417080010c760ab409f863700d500061d682cf05c20d4c18986d3214200041ea82e9042a00ac154406b859e1d2c632825f00d5008e22e8022817718b433d40b7a19a435421d90d6816302c40fd809c816302c41ed843100f902c616181fb00d102b635394031ca2446c3c3891c8153042c89d84e88147058c126409d80d20af403c409b8d4a009a03bd2d700ed026604d88aa812f0014014400187220004187408f858a01f2038c07902160202029c2c300f900ce0728246805b0014032402380a6097c016401d8b42121200dc0230066007400d84a500e100fe01b803e8007000c27b408b8006196a044c0031bbd021e0018c1c810b000c6a2408380063272040c003167101f60018b6e80f3000c5c340778006369a038c0031b8901b60018bf680d3000c5e1406580062e72031c0031b2d0186001898e80b7000c5ff405980062ec202bc0031815012e0018b1a808f000c60440458006301a020c00317a500f60018d528077000c5aa4039800634aa019c00318a900c60018c44805f000c617402d8006341a014c0031541009e0018bec8047000c6e3401d800636fa00dc0031b31005e884849b212900463a28f0e801f) (ReplayFast.packedGroup 5 0x2c40144005808e009c0038081000a04a402b4005811e02dc3e88045004e001c04085bd005a09d40098059000a012c00a917510723b2a002c005016d004e003800f005a1bbc1d28081004e44cc06b883b02c6453c72491750095001e00380b7000607e401682dd00460164013805725ae24748a780130982003c2d1804b008e1f4c2698553003d00663ec87dd0f76002a006d29900ed001600180ab025a1f4c3a4837918ee0fac00283b103f2071c2db86b10072089419a80af03660e140b7945923ba124c015801b0076006430d9495010a449c0068763058a00f2015c12d005612dc00c85a70c36126200dc12d00c64bcc04981ad0c36006a015c7d30426537c07680b90155008e00387d30046135c00187d88047001c3ec802306b60294001402383f202c402580970062011c0458eb6803704b41628207024e46a403e40198c2e008c03d801b0c26185432985db0032436487b9131217e010c9d688430d7a00d441588bd205241d4974802b260e003201ac01b0046184c00c90d90c2a44c430b807b21ee010c9d688430d7a42fc886806707ce22dc01a402b80be40ac86d92e9008244d447c91208033185c011807b0036184c30a86530bb617ec13e8257105600ac42186bd104a00fc0968037009209f401588430d7a006201bc5db1056463473d87c70f760a6401b90af218642dc862875f0c5e1b34394872706360c8427c84d5212100fe01f802880930a6442f8230807f17ec30a86130036008c30b807b04fa00ac423885d10861af42ed865304ae20ac328803f04da00663618019221d00fe73d82990e160b2201bc3e722264344888875f063e18c49b9402b8056087c86590cc806b0a6473d912e8057010c05e80a1275a09f48984023804600a40a5801b0ca619442ed848a8047194c9fa401b8ca2027200bc6ef0569004e025806d00ca4eec0234007808e1eec005800f008a02c43ee800303f2012c003809f00b2025426085a30b421bbc8ba834510ce24440b187f723e213bc04184f0800f011c3dd800b01621f740fc804b00da025c9dd80648007000c02c8047000e01f402d868500260204047802903fa012c2518de680271a140fc80b1009608140144003808e009c00183ad06a60b3c04b81fd000207ec02580790102237436c4003804e001c023805b00ca004c00580450dde000c03c801703fa07ec025808100e2134c1e380a280070004009800b008a015c0328027000e01f4023805b0b6a000c1a3801b0076242c0408359229603da009c065000e01f40238013004601e400080a880470f2415b802903fa017402540138076009c265807900b616d400180ce800f)) (q (ReplayFast.packedGroup 3 0x204014803b06be00cc03e88ab0d0a242c4888ee522961fdc05982b900f2000402c8027078616f40f481eb004a03ec26786ed096604440418662801700340258007000a00a402380610102002c2d08013000200bc03c400d8022002c00187bb00190046025800b00b2006c008807c8037011c04c80268023011c2d083ab0016001c04080110cee026c03f4011801e00140148011001a09d4023804d000e00140308081001602b403c4015800a01aa006c069008e0e7c013800500520af41618057007601e42dd800d0d4a2474491888100fa09a400a821d044e01440ba40158096432401083b300a1004e1018007800a) (ReplayFast.packedGroup 2 0xc8015000a011c025800b008a004c006806522ea242c8a580030b420eac3d1800f000e0204030808700524eec00e806d00ae15c42608083004e16f442780790002016416683450786068c00b81e903d6098c29c819101f6002481d400d85ba012c00280470756002c022800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43196 : (runProg 6 (evenMask 217) (s43196,get4 s43196 0) p43196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h40 h56 h64 h76 h80 h83 h88 h98 h103 h112 h120 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z6809 u83 83),(R u1 Z3 1)⟩,⟨(R (R u80 (R Z825 u76 76) 80) u112 112),Z4332,(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨Z1733,(R (R Z5044 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z5960,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3619,(R Z7250 u98 98),(R (R Z166 u12 12) u20 20)⟩,⟨Z1114,(R Z4708 u112 112),Z1114,Z1114⟩,⟨(R Z1945 u40 40),Z5223,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2745 56),Z6128,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z309,Z3857,(R Z7750 u98 98),Z309⟩,⟨Z1345,(R Z4901 u126 126),Z1345,Z1345⟩,⟨Z2198,(R (R Z5374 u20 20) u103 103),Z2198,Z2198⟩,⟨Z2986,(R Z6371 u40 40),Z2986,Z2986⟩⟩,⟨⟨Z504,(R (R Z4088 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1487 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z5550,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3084 128),Z6576,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,Z6851,(R u65 Z27 65)⟩,⟨(R Z906 u20 20),Z4396,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1811,(R Z5071 u126 126),Z1811,Z1811⟩,⟨Z2575,(R Z6000 u40 40),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R Z7539 u40 40),(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),(R (R (R Z4746 u12 12) u76 76) u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1993,(R Z5260 u103 103),Z1993,Z1993⟩,⟨(R u56 Z2792 56),Z6172,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z347,Z3885,(R Z7799 u40 40),Z347⟩,⟨Z1370,(R (R Z4920 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2224,(R Z5400 u20 20),Z2224,Z2224⟩,⟨Z3011,(R Z6414 u83 83),Z3011,Z3011⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4116 u12 12) u76 76) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),(R Z5644 u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R Z6612 u40 40),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R Z6909 u40 40),(R u1 Z44 1)⟩,⟨Z933,Z4528,Z933,Z933⟩,⟨Z1838,Z5105,Z1838,Z1838⟩,⟨(R Z2626 u83 83),Z6032,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z262,Z3735,(R (R Z7608 u40 40) u83 83),Z262⟩,⟨(R u24 Z1215 24),(R Z4782 u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2110 109),(R Z5314 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2841 56),Z6220,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z386,Z3994,Z386,Z386⟩,⟨Z1413,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1413,Z1413⟩,⟨Z2247,Z5466,Z2247,Z2247⟩,⟨Z3038,(R Z6496 u98 98),Z3038,Z3038⟩⟩,⟨⟨Z618,(R Z4184 u126 126),Z618,Z618⟩,⟨(R u29 Z1564 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),(R Z5767 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3234 u64 64),Z6656,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R Z7087 u40 40),(R u1 Z101 1)⟩,⟨(R Z1041 u88 88),Z4620,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1870 u98 98),(R Z5166 u103 103),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2680 u120 120),Z6076,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z287,Z3793,Z7724,Z287⟩,⟨Z1315,Z4820,Z1315,Z1315⟩,⟨Z2156,(R (R Z5338 u20 20) u126 126),Z2156,Z2156⟩,⟨Z2946,Z6270,Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z4062 u12 12) u76 76),Z455,Z455⟩,⟨Z1452,(R (R Z4954 u12 12) u76 76),Z1452,Z1452⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5519 u126 126),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3060,(R (R Z6540 u40 40) u98 98),Z3060,Z3060⟩⟩,⟨⟨Z714,(R Z4262 u20 20),Z714,Z714⟩,⟨Z1606,(R (R (R Z5024 u12 12) u76 76) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R Z5850 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z6692,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z6830,(R u1 Z9 1)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R Z4340 u103 103),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨Z1737,(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z5968,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3635,Z7285,Z177⟩,⟨Z1139,(R (R Z4734 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1954,Z5229,Z1954,Z1954⟩,⟨Z2754,Z6136,Z2754,Z2754⟩⟩,⟨⟨Z318,Z3868,(R Z7769 u40 40),Z318⟩,⟨Z1350,(R (R Z4906 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2205,(R Z5379 u20 20),Z2205,Z2205⟩,⟨(R Z2993 u126 126),Z6380,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4094 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z4976 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3088,Z6584,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R Z6858 u40 40),(R u65 Z31 65)⟩,⟨Z921,Z4420,Z921,Z921⟩,⟨Z1815,(R Z5075 u20 20),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6004,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R Z7543 u40 40),(R u65 Z226 65)⟩,⟨(R (R Z1195 u83 83) u88 88),Z4753,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z1999 u40 40),(R Z5286 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u56 Z2797 56),(R Z6194 u98 98),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z351 u103 103),Z3950,(R Z7804 u40 40),(R Z351 u103 103)⟩,⟨Z1378,(R (R Z4924 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2233,(R (R Z5406 u20 20) u126 126),Z2233,Z2233⟩,⟨Z3021,(R Z6422 u83 83),Z3021,Z3021⟩⟩,⟨⟨Z551,(R Z4126 u20 20),Z551,Z551⟩,⟨(R u29 Z1509 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2381 u112 112) u126 126),Z5663,(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6622 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R Z6984 u40 40),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4556,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1852,Z5127,Z1852,Z1852⟩,⟨Z2662,Z6046,Z2662,Z2662⟩⟩,⟨⟨Z267,Z3758,(R Z7625 u83 83),Z267⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z4792 u20 20),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u109 Z2122 109),(R (R Z5319 u20 20) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6240,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4020 u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1426,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1426,Z1426⟩,⟨Z2254,(R Z5479 u126 126),Z2254,Z2254⟩,⟨Z3044,(R Z6504 u40 40),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4212,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5800 u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3243 128),Z6664,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z7130 u98 98),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R (R Z4632 u103 103) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),Z5177,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2705,Z6084,Z2705,Z2705⟩⟩,⟨⟨Z291,Z3800,(R Z7735 u98 98),Z291⟩,⟨Z1323,Z4831,Z1323,Z1323⟩,⟨Z2175,(R Z5345 u20 20),Z2175,Z2175⟩,⟨Z2952,Z6280,Z2952,Z2952⟩⟩,⟨⟨Z469,(R (R Z4068 u12 12) u76 76),Z469,Z469⟩,⟨(R Z1462 u76 76),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2302 45),Z5526,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3067,(R Z6548 u98 98),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),(R Z4276 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2513 113),Z5879,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,Z6704,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z6839 u98 98),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4364 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1782,Z1782⟩,⟨Z2548,(R Z5980 u83 83),Z2548,Z2548⟩⟩,⟨⟨Z186,Z3642,(R (R Z7324 u40 40) u83 83),Z186⟩,⟨(R Z1144 u88 88),(R (R Z4738 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1971 u98 98),Z5241,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6146,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z325,Z3876,(R Z7773 u40 40),Z325⟩,⟨Z1355,(R (R Z4910 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2211,(R (R Z5385 u20 20) u112 112),Z2211,Z2211⟩,⟨(R Z2997 u126 126),Z6388,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z512,(R (R (R Z4103 u12 12) u76 76) u112 112),Z512,Z512⟩,⟨(R u93 Z1495 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z5585,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3092,Z6592,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z6863,(R u1 Z36 1)⟩,⟨Z925,(R Z4464 u126 126),Z925,Z925⟩,⟨Z1821,(R Z5085 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6012,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3708,(R (R Z7588 u83 83) u98 98),Z244⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4766 u126 126),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5295,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2828,(R Z6202 u40 40),Z2828,Z2828⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z3975 u12 12) u76 76),(R Z7809 u40 40),(R u24 Z356 24)⟩,⟨Z1402,(R (R Z4928 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2238,Z5420,Z2238,Z2238⟩,⟨Z3029,(R Z6430 u83 83),Z3029,Z3029⟩⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,⟨(R u93 Z1529 93),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z5671,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),Z6634,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3500,(R Z7011 u40 40),(R Z87 u98 98)⟩,⟨Z1030,Z4588,Z1030,Z1030⟩,⟨Z1862,(R Z5146 u126 126),Z1862,Z1862⟩,⟨Z2669,Z6058,Z2669,Z2669⟩⟩,⟨⟨Z275,Z3762,(R Z7697 u40 40),Z275⟩,⟨(R u93 Z1286 93),Z4801,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,(R Z5327 u20 20),Z2144,Z2144⟩,⟨(R u49 Z2907 49),(R Z6254 u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4044 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z4945 u12 12) u20 20) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2270,Z5493,Z2270,Z2270⟩,⟨Z3048,Z6514,Z3048,Z3048⟩⟩,⟨⟨Z689,(R Z4234 u112 112),Z689,Z689⟩,⟨(R u93 Z1582 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R (R Z5823 u103 103) u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3297 128),Z6676,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3586,(R Z7145 u40 40),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z4652,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z5194 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6092,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z295,Z3830,(R Z7739 u98 98),Z295⟩,⟨Z1330,Z4852,Z1330,Z1330⟩,⟨Z2185,(R Z5353 u20 20),Z2185,Z2185⟩,⟨Z2961,(R Z6350 u83 83),Z2961,Z2961⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4073 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5531,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R Z6556 u98 98),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4294 u20 20) u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z5935,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R Z6740 u40 40),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R Z6843 u98 98),(R u65 Z23 65)⟩,⟨Z883,Z4383,Z883,Z883⟩,⟨Z1789,Z5061,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z5992 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3649,(R (R Z7493 u40 40) u83 83),(R Z191 u76 76)⟩,⟨Z1148,(R (R Z4742 u12 12) u76 76),Z1148,Z1148⟩,⟨(R Z1975 u98 98),Z5249,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6154,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z332,Z3880,Z7780,Z332⟩,⟨Z1359,(R (R Z4915 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2219,(R (R (R Z5392 u20 20) u103 103) u112 112),Z2219,Z2219⟩,⟨Z3005,Z6396,Z3005,Z3005⟩⟩,⟨⟨Z529,(R (R Z4112 u12 12) u76 76),Z529,Z529⟩,⟨(R u93 Z1499 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R Z5612 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3096 128),(R Z6604 u40 40),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z6867,(R u1 Z40 1)⟩,⟨Z929,Z4504,Z929,Z929⟩,⟨Z1828,Z5093,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6020,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z3725,(R Z7598 u83 83),Z255⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4774,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5301 u126 126),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6212,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z380,(R Z3986 u20 20),Z7825,Z380⟩,⟨Z1409,(R (R (R Z4932 u12 12) u76 76) u112 112),Z1409,Z1409⟩,⟨Z2242,Z5444,Z2242,Z2242⟩,⟨Z3033,(R Z6440 u83 83),Z3033,Z3033⟩⟩,⟨⟨(R Z561 u76 76),Z4156,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z5725 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,Z6644,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,Z7029,(R u1 Z91 1)⟩,⟨(R (R Z1037 u83 83) u88 88),(R Z4602 u112 112),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R Z1866 u98 98),Z5162,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2676 u120 120),Z6068,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z282,Z3767,(R Z7707 u40 40),Z282⟩,⟨(R u93 Z1299 93),Z4815,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z5332 u20 20) u103 103),Z2151,Z2151⟩,⟨(R u113 Z2933 113),(R Z6262 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4055 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1444,(R (R (R (R Z4950 u12 12) u20 20) u76 76) u126 126),Z1444,Z1444⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5508 u126 126),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3052,Z6528,Z3052,Z3052⟩⟩,⟨⟨Z696,(R Z4254 u20 20),Z696,Z696⟩,⟨(R u93 Z1592 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R (R Z5837 u103 103) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R (R (R Z3314 u112 112) u120 120) u126 126) 128),Z6682,(R u128 (R (R (R Z3314 u112 112) u120 120) u126 126) 128),(R u128 (R (R (R Z3314 u112 112) u120 120) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3613,(R Z7149 u40 40),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1106 24),(R Z4676 u112 112),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1930,(R (R Z5206 u20 20) u126 126),Z1930,Z1930⟩,⟨(R u56 Z2736 56),Z6108,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z299,Z3852,(R (R Z7744 u40 40) u98 98),Z299⟩,⟨Z1341,(R Z4866 u126 126),Z1341,Z1341⟩,⟨Z2189,(R (R Z5361 u20 20) u126 126),Z2189,Z2189⟩,⟨Z2970,(R Z6364 u98 98),Z2970,Z2970⟩⟩,⟨⟨Z492,(R (R Z4079 u12 12) u76 76),Z492,Z492⟩,⟨(R u29 Z1483 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R Z5543 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,(R Z6564 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4308 u20 20) u126 126),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5039 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z5947,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3335,(R Z6766 u83 83),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R (R Z6810 u40 40) u83 83),(R u1 Z4 1)⟩,⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4334,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1734,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z5962,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3620,Z7258,(R (R Z167 u12 12) u20 20)⟩,⟨Z1127,(R Z4724 u126 126),Z1127,Z1127⟩,⟨(R Z1946 u40 40),Z5225,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2748 56),(R Z6130 u98 98),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z310,Z3860,(R Z7751 u98 98),Z310⟩,⟨Z1347,(R Z4903 u126 126),Z1347,Z1347⟩,⟨Z2199,(R Z5375 u20 20),Z2199,Z2199⟩,⟨Z2987,Z6374,Z2987,Z2987⟩⟩,⟨⟨Z505,(R (R (R Z4089 u12 12) u76 76) u103 103),Z505,Z505⟩,⟨(R u93 Z1488 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z5557 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3085 128),Z6578,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,Z6853,(R u65 Z28 65)⟩,⟨(R Z907 u20 20),(R Z4404 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1812 u103 103),Z5072,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z6001,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3677,(R Z7540 u40 40),(R u1 Z207 1)⟩,⟨Z1167,(R (R Z4748 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1995,Z5279,Z1995,Z1995⟩,⟨(R u56 Z2793 56),Z6180,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z348 u103 103),Z3886,(R Z7800 u40 40),(R Z348 u103 103)⟩,⟨Z1374,(R (R (R Z4921 u12 12) u20 20) u76 76),Z1374,Z1374⟩,⟨Z2225,(R (R Z5401 u20 20) u126 126),Z2225,Z2225⟩,⟨Z3015,(R Z6416 u83 83),Z3015,Z3015⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4117 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1506 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R (R Z5645 u112 112) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6614 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z6924 u40 40),(R u1 Z45 1)⟩,⟨Z934,Z4532,Z934,Z934⟩,⟨Z1849,Z5115,Z1849,Z1849⟩,⟨Z2628,Z6034,Z2628,Z2628⟩⟩,⟨⟨Z263,Z3737,(R (R Z7609 u40 40) u83 83),Z263⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4784 u20 20),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2115 109),(R Z5315 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6222,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u80 Z388 80),Z3996,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1414,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1414,Z1414⟩,⟨Z2248,Z5474,Z2248,Z2248⟩,⟨Z3041,Z6498,Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4194,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R (R (R Z5007 u12 12) u76 76) u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z5768,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3235 u64 64),Z6658,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3570,(R (R Z7099 u40 40) u83 83),(R u1 Z102 1)⟩,⟨Z1042,(R Z4624 u103 103),Z1042,Z1042⟩,⟨Z1871,(R (R Z5170 u103 103) u126 126),Z1871,Z1871⟩,⟨Z2681,Z6078,Z2681,Z2681⟩⟩,⟨⟨Z288,Z3794,Z7725,Z288⟩,⟨Z1317,(R Z4824 u126 126),Z1317,Z1317⟩,⟨Z2157,(R Z5339 u20 20),Z2157,Z2157⟩,⟨Z2947,Z6272,Z2947,Z2947⟩⟩,⟨⟨Z459,(R (R Z4064 u12 12) u76 76),Z459,Z459⟩,⟨Z1454,(R (R Z4955 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u45 Z2297 45),Z5522,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3061,(R Z6542 u98 98),Z3061,Z3061⟩⟩,⟨⟨Z722,(R Z4266 u20 20),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5026 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5852 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z6694,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R Z6831 u40 40),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4344,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R (R (R Z5050 u12 12) u76 76) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z5974,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z179,Z3637,(R Z7312 u40 40),Z179⟩,⟨Z1140,(R (R (R Z4735 u12 12) u20 20) u76 76),Z1140,Z1140⟩,⟨Z1964,(R Z5233 u126 126),Z1964,Z1964⟩,⟨Z2770,(R Z6138 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z320,Z3873,(R Z7770 u40 40),Z320⟩,⟨Z1351,(R (R Z4907 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2207,(R (R Z5380 u20 20) u126 126),Z2207,Z2207⟩,⟨(R Z2994 u126 126),Z6382,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4096 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z4977 u12 12) u76 76) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R Z5570 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3089 128),Z6586,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,(R Z6859 u40 40),(R u65 Z32 65)⟩,⟨Z922,Z4428,Z922,Z922⟩,⟨(R Z1817 u103 103),(R Z5078 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6006,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3704,(R Z7544 u40 40),(R u65 Z227 65)⟩,⟨(R (R Z1196 u83 83) u88 88),Z4755,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R Z2001 u40 40),(R Z5289 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2801,(R Z6196 u98 98),Z2801,Z2801⟩⟩,⟨⟨(R Z352 u103 103),Z3970,(R Z7805 u40 40),(R Z352 u103 103)⟩,⟨Z1380,(R (R Z4925 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2235,(R (R (R Z5410 u20 20) u112 112) u126 126),Z2235,Z2235⟩,⟨Z3023,(R Z6424 u83 83),Z3023,Z3023⟩⟩,⟨⟨Z554,(R Z4128 u20 20),Z554,Z554⟩,⟨(R u29 Z1510 29),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,(R Z5664 u103 103),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6624 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R (R Z6993 u40 40) u98 98),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),Z4564,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1853,Z5128,Z1853,Z1853⟩,⟨Z2663,Z6048,Z2663,Z2663⟩⟩,⟨⟨Z268,Z3759,(R Z7688 u98 98),Z268⟩,⟨Z1254,(R (R Z4794 u20 20) u112 112),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z5320 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z6242 u83 83),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z397 80),Z4024,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R (R Z4942 u12 12) u20 20) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2256,(R Z5482 u103 103),Z2256,Z2256⟩,⟨Z3045,Z6506,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4222 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5809 u112 112) u126 126),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3245 128),Z6666,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,(R Z7133 u98 98),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z4640 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1886 45),(R Z5181 u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2708 113),Z6086,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3803,(R Z7736 u98 98),Z292⟩,⟨Z1327,(R Z4836 u126 126),Z1327,Z1327⟩,⟨Z2178,(R (R Z5347 u20 20) u112 112),Z2178,Z2178⟩,⟨Z2953,Z6284,Z2953,Z2953⟩⟩,⟨⟨Z476,(R (R Z4069 u12 12) u76 76),Z476,Z476⟩,⟨(R Z1463 u76 76),(R (R Z4959 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2303 45),(R Z5527 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3068,(R Z6550 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R Z748 u16 16),(R Z4280 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2514 113),Z5890,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,(R Z6721 u98 98),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z6840 u40 40) u98 98),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4372,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1783,Z5058,Z1783,Z1783⟩,⟨(R u113 Z2549 113),Z5986,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3644,(R Z7355 u98 98),(R Z188 u76 76)⟩,⟨(R Z1145 u88 88),(R (R Z4739 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1972 u98 98),Z5244,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2783 u120 120),Z6148,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z328,Z3877,(R Z7774 u40 40),Z328⟩,⟨Z1356,(R (R Z4912 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2212,(R Z5387 u20 20),Z2212,Z2212⟩,⟨(R Z2998 u126 126),Z6390,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z524,(R (R (R Z4104 u12 12) u76 76) u112 112),Z524,Z524⟩,⟨(R u93 Z1496 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z5588,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3093,Z6594,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,Z6864,(R u1 Z37 1)⟩,⟨Z926,Z4476,Z926,Z926⟩,⟨Z1822,(R (R Z5086 u20 20) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6014,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3715,(R (R (R Z7589 u40 40) u83 83) u98 98),Z247⟩,⟨(R Z1200 u83 83),Z4769,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5296 u126 126),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2831,(R Z6204 u40 40),Z2831,Z2831⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z3976 u12 12) u76 76),(R Z7810 u40 40),(R u24 Z359 24)⟩,⟨Z1405,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1405,Z1405⟩,⟨Z2239,Z5434,Z2239,Z2239⟩,⟨Z3030,(R Z6432 u83 83),Z3030,Z3030⟩⟩,⟨⟨Z558,Z4140,Z558,Z558⟩,⟨(R u93 Z1531 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z5685 u103 103) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3180 u64 64),Z6636,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R Z7012 u40 40),Z88⟩,⟨Z1031,(R Z4592 u103 103),Z1031,Z1031⟩,⟨Z1863,Z5150,Z1863,Z1863⟩,⟨Z2670,(R Z6062 u98 98),Z2670,Z2670⟩⟩,⟨⟨Z276,Z3763,Z7698,Z276⟩,⟨(R u93 Z1287 93),Z4802,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,(R Z5328 u20 20),Z2145,Z2145⟩,⟨(R u113 Z2921 113),(R Z6256 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4050 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1440,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1440,Z1440⟩,⟨Z2271,(R Z5500 u112 112),Z2271,Z2271⟩,⟨Z3049,Z6518,Z3049,Z3049⟩⟩,⟨⟨(R Z693 u16 16),(R Z4246 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1583 93),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),(R (R Z5826 u103 103) u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u126 126) 128),Z6678,(R u128 (R (R (R Z3311 u112 112) u120 120) u126 126) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7146 u40 40),(R u65 Z129 65)⟩,⟨Z1091,(R Z4656 u112 112),Z1091,Z1091⟩,⟨(R u109 Z1917 109),(R Z5198 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6094,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,Z3847,(R (R Z7741 u40 40) u98 98),Z296⟩,⟨Z1332,(R Z4857 u126 126),Z1332,Z1332⟩,⟨(R Z2186 u98 98),(R Z5356 u20 20),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2962,(R Z6352 u83 83),Z2962,Z2962⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4074 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z5535,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),(R Z6558 u98 98),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z767,(R (R Z4296 u20 20) u112 112),Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z5939,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,Z6741,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R Z6848 u40 40),(R u65 Z24 65)⟩,⟨Z903,Z4384,Z903,Z903⟩,⟨Z1791,(R Z5065 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2555 113),Z5994,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3651,(R Z7514 u40 40),(R Z192 u76 76)⟩,⟨(R u24 Z1149 24),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1976 u98 98),Z5252,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2787,Z6156,Z2787,Z2787⟩⟩,⟨⟨Z334,Z3881,Z7789,Z334⟩,⟨Z1360,(R (R (R Z4916 u12 12) u76 76) u112 112),Z1360,Z1360⟩,⟨Z2220,(R (R Z5394 u20 20) u103 103),Z2220,Z2220⟩,⟨Z3006,(R Z6408 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z530,(R (R (R Z4113 u12 12) u76 76) u126 126),Z530,Z530⟩,⟨(R u29 Z1501 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R Z5623 u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3097 128),(R Z6606 u40 40),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z6876,(R u1 Z41 1)⟩,⟨Z930,(R Z4508 u126 126),Z930,Z930⟩,⟨Z1832,Z5096,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6022,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z3726,(R Z7599 u83 83),Z256⟩,⟨(R u24 Z1209 24),(R Z4776 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5310 u126 126),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6214,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z381 80),(R Z3988 u20 20),Z7835,(R u80 Z381 80)⟩,⟨(R Z1410 u83 83),(R (R Z4934 u12 12) u76 76),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2243,(R Z5452 u126 126),Z2243,Z2243⟩,⟨Z3034,(R Z6442 u83 83),Z3034,Z3034⟩⟩,⟨⟨(R Z562 u76 76),(R Z4160 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),(R Z5736 u126 126),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3211,Z6646,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R Z7045 u40 40),(R u1 Z92 1)⟩,⟨(R (R Z1038 u83 83) u88 88),(R Z4604 u112 112),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R Z1867 u98 98),(R Z5163 u126 126),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2677 u120 120),(R Z6070 u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z283,Z3773,(R Z7708 u40 40),Z283⟩,⟨Z1304,Z4816,Z1304,Z1304⟩,⟨Z2152,(R Z5333 u20 20),Z2152,Z2152⟩,⟨(R u113 Z2934 113),(R Z6264 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4056 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1446,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1446,Z1446⟩,⟨(R (R Z2291 u76 76) u112 112),Z5509,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3054,(R Z6534 u98 98),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z708 80),(R Z4258 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z5840,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R (R Z3315 u112 112) u120 120) 128),Z6683,(R u128 (R (R Z3315 u112 112) u120 120) 128),(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3614,(R Z7150 u40 40),(R Z163 u12 12)⟩,⟨(R u24 Z1107 24),(R Z4688 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1931,Z5210,Z1931,Z1931⟩,⟨(R u56 Z2737 56),Z6114,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z300,Z3854,(R (R Z7745 u40 40) u98 98),Z300⟩,⟨Z1342,(R Z4874 u126 126),Z1342,Z1342⟩,⟨Z2191,(R Z5362 u20 20),Z2191,Z2191⟩,⟨Z2975,Z6366,Z2975,Z2975⟩⟩,⟨⟨Z495,(R (R Z4080 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1484 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5544,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3081,(R Z6570 u40 40),Z3081,Z3081⟩⟩,⟨⟨(R u80 Z811 80),(R Z4310 u20 20),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z5954,Z2522,Z2522⟩,⟨Z3337,Z6770,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z6811 u83 83),(R u1 Z5 1)⟩,⟨(R (R u80 Z827 80) u112 112),Z4336,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1735,(R (R Z5046 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z5964,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z173,Z3632,(R Z7265 u40 40),Z173⟩,⟨Z1128,(R Z4732 u126 126),Z1128,Z1128⟩,⟨(R Z1948 u40 40),(R Z5227 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2749 56),(R Z6132 u98 98),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z314,Z3861,(R Z7752 u98 98),Z314⟩,⟨Z1348,(R (R Z4904 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2203,(R Z5376 u20 20),Z2203,Z2203⟩,⟨Z2988,Z6376,Z2988,Z2988⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z5560 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3086,Z6580,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,(R Z6856 u40 40),(R u65 Z29 65)⟩,⟨Z908,Z4412,Z908,Z908⟩,⟨(R Z1813 u103 103),(R Z5073 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z6002,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z218,Z3680,(R Z7541 u40 40),Z218⟩,⟨Z1190,(R (R (R Z4749 u12 12) u76 76) u126 126),Z1190,Z1190⟩,⟨Z1996,(R Z5283 u126 126),Z1996,Z1996⟩,⟨(R u56 Z2795 56),(R Z6184 u83 83),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3942 u103 103),(R Z7801 u40 40),(R Z349 u103 103)⟩,⟨Z1376,(R (R Z4922 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2230,(R Z5402 u20 20),Z2230,Z2230⟩,⟨Z3018,(R (R Z6418 u40 40) u83 83),Z3018,Z3018⟩⟩,⟨⟨Z538,(R (R Z4120 u12 12) u76 76),Z538,Z538⟩,⟨(R u29 Z1507 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),(R Z5652 u126 126),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6616 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z6925,(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R Z4548 u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1850,(R Z5122 u112 112),Z1850,Z1850⟩,⟨(R u56 Z2645 56),Z6036,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z264,Z3738,(R (R Z7610 u40 40) u83 83),Z264⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4785 u20 20),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2116 109),(R Z5317 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6224,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u80 Z390 80),Z4012,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1417,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1417,Z1417⟩,⟨Z2250,(R Z5476 u112 112),Z2250,Z2250⟩,⟨Z3042,Z6500,Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4196,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5009 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),(R Z5769 u112 112),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,Z6660,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R Z7120 u40 40),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R Z4625 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R Z5173 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z6080,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3797,(R (R Z7733 u40 40) u98 98),Z289⟩,⟨Z1321,Z4826,Z1321,Z1321⟩,⟨Z2159,(R Z5340 u20 20),Z2159,Z2159⟩,⟨Z2949,Z6274,Z2949,Z2949⟩⟩,⟨⟨Z465,(R (R Z4065 u12 12) u76 76),Z465,Z465⟩,⟨Z1457,(R (R Z4956 u12 12) u76 76),Z1457,Z1457⟩,⟨(R u45 Z2298 45),(R Z5524 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3062,(R Z6544 u98 98),Z3062,Z3062⟩⟩,⟨⟨Z724,(R Z4268 u20 20),Z724,Z724⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2511 113),(R (R Z5866 u112 112) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6696,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3366,Z6832,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4360,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R (R (R Z5054 u12 12) u76 76) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z5976,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z180,Z3639,Z7318,Z180⟩,⟨(R Z1142 u88 88),(R (R Z4736 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,Z5238,Z1966,Z1966⟩,⟨Z2779,(R Z6140 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z321,Z3874,(R Z7771 u40 40),Z321⟩,⟨Z1353,(R (R Z4908 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2209,(R Z5381 u20 20),Z2209,Z2209⟩,⟨(R Z2995 u126 126),Z6384,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z510,(R (R Z4100 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1493 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5574,Z2329,Z2329⟩,⟨(R u128 Z3090 128),Z6588,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R Z6860 u40 40),(R u65 Z34 65)⟩,⟨Z923,Z4444,Z923,Z923⟩,⟨Z1818,(R (R Z5080 u20 20) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6008,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,Z7559,(R u65 Z232 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z4760 u103 103),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R Z2002 u40 40),(R (R Z5290 u103 103) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2803,Z6198,Z2803,Z2803⟩⟩,⟨⟨Z353,(R (R Z3973 u12 12) u76 76),(R Z7806 u40 40),Z353⟩,⟨Z1383,(R (R Z4926 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2236,(R (R Z5415 u20 20) u126 126),Z2236,Z2236⟩,⟨Z3026,(R Z6426 u83 83),Z3026,Z3026⟩⟩,⟨⟨Z555,Z4130,Z555,Z555⟩,⟨(R u93 Z1527 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5665,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6630,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R Z6994 u98 98),(R u65 Z67 65)⟩,⟨Z962,Z4568,Z962,Z962⟩,⟨Z1854,(R Z5130 u103 103),Z1854,Z1854⟩,⟨Z2664,(R Z6050 u83 83),Z2664,Z2664⟩⟩,⟨⟨Z269,Z3760,(R (R Z7689 u40 40) u98 98),Z269⟩,⟨(R u29 Z1255 29),(R (R Z4797 u20 20) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R (R Z5325 u20 20) u126 126),Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R Z6244 u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4032 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1435 u20 20),(R (R (R Z4943 u12 12) u20 20) u76 76),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2259,(R (R Z5486 u103 103) u126 126),Z2259,Z2259⟩,⟨Z3046,Z6508,Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4224 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5821 u103 103) u126 126),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3246 128),Z6668,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R Z7137 u40 40),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R (R Z4644 u103 103) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1894,(R Z5190 u126 126),Z1894,Z1894⟩,⟨(R u113 Z2713 113),Z6088,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,Z3823,(R Z7737 u98 98),Z293⟩,⟨Z1328,Z4842,Z1328,Z1328⟩,⟨(R Z2183 u98 98),(R (R Z5350 u20 20) u126 126),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2958,Z6286,Z2958,Z2958⟩⟩,⟨⟨Z478,(R (R Z4070 u12 12) u76 76),Z478,Z478⟩,⟨(R Z1464 u76 76),(R (R Z4960 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2312 45),Z5529,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3072,(R Z6552 u98 98),Z3072,Z3072⟩⟩,⟨⟨Z750,(R Z4288 u20 20),Z750,Z750⟩,⟨Z1659,(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z5899,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R Z6723 u40 40),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R Z6841 u98 98),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4381,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z5059,Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z5988,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3645,(R Z7370 u40 40),(R Z189 u76 76)⟩,⟨Z1146,(R (R Z4740 u12 12) u76 76),Z1146,Z1146⟩,⟨(R Z1973 u98 98),(R Z5245 u126 126),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6150,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z329,Z3878,Z7776,Z329⟩,⟨Z1357,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1357,Z1357⟩,⟨Z2217,(R (R Z5388 u20 20) u126 126),Z2217,Z2217⟩,⟨Z2999,Z6392,Z2999,Z2999⟩⟩,⟨⟨Z525,(R (R Z4109 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1497 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z5592,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3094,Z6596,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,Z6865,(R u1 Z38 1)⟩,⟨Z927,Z4492,Z927,Z927⟩,⟨Z1826,(R Z5087 u20 20),Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6016,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z249,Z3716,(R (R Z7590 u83 83) u98 98),Z249⟩,⟨(R u24 Z1203 24),Z4770,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5298 u112 112),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6208,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z365 24),Z3980,(R Z7813 u40 40),(R u24 Z365 24)⟩,⟨(R Z1407 u83 83),(R (R Z4930 u12 12) u76 76),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2240,Z5436,Z2240,Z2240⟩,⟨Z3031,(R Z6434 u83 83),Z3031,Z3031⟩⟩,⟨⟨(R Z559 u76 76),Z4148,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1532 93),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),(R Z5691 u126 126),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3181 u64 64),Z6638,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R Z7013 u40 40),(R u1 Z89 1)⟩,⟨Z1035,Z4596,Z1035,Z1035⟩,⟨Z1864,(R Z5152 u112 112),Z1864,Z1864⟩,⟨Z2674,(R Z6064 u98 98),Z2674,Z2674⟩⟩,⟨⟨Z277,Z3764,(R Z7705 u40 40),Z277⟩,⟨(R u93 Z1292 93),(R Z4811 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,(R Z5330 u20 20),Z2146,Z2146⟩,⟨(R u113 Z2927 113),Z6258,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4051 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1441,(R (R (R (R Z4947 u12 12) u20 20) u76 76) u112 112),Z1441,Z1441⟩,⟨Z2276,(R (R Z5501 u112 112) u126 126),Z2276,Z2276⟩,⟨Z3050,Z6520,Z3050,Z3050⟩⟩,⟨⟨(R Z694 u16 16),(R Z4248 u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),(R Z5827 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 (R (R Z3312 u120 120) u126 126) 128),Z6680,(R u128 (R (R Z3312 u120 120) u126 126) 128),(R u128 (R (R Z3312 u120 120) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3591,(R Z7147 u40 40),(R Z139 u83 83)⟩,⟨Z1095,(R Z4668 u126 126),Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R (R Z5200 u20 20) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6096,Z2731,Z2731⟩⟩,⟨⟨Z297,Z3848,(R (R Z7742 u40 40) u98 98),Z297⟩,⟨Z1335,Z4859,Z1335,Z1335⟩,⟨(R Z2187 u98 98),(R (R Z5358 u20 20) u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2963,Z6360,Z2963,Z2963⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4076 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z5540 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),(R Z6560 u98 98),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z776,(R Z4302 u20 20),Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5036 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z5942,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3331,(R Z6756 u40 40),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,Z6849,(R u65 Z25 65)⟩,⟨(R Z904 u20 20),Z4388,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1799,(R Z5068 u112 112),Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z5996,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3668,(R (R Z7523 u40 40) u98 98),(R Z193 u76 76)⟩,⟨(R u24 Z1154 24),(R (R Z4744 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1989,(R Z5253 u112 112),Z1989,Z1989⟩,⟨(R u56 Z2789 56),Z6160,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z340,Z3882,(R Z7797 u40 40),Z340⟩,⟨Z1368,(R (R Z4918 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2222,(R (R (R Z5395 u20 20) u103 103) u126 126),Z2222,Z2222⟩,⟨Z3008,(R (R Z6410 u83 83) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z531,(R (R (R Z4114 u12 12) u76 76) u126 126),Z531,Z531⟩,⟨(R u29 Z1503 29),(R (R (R Z4986 u12 12) u76 76) u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),(R Z5633 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3098,(R Z6608 u40 40),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R Z6893 u40 40),(R u1 Z42 1)⟩,⟨Z931,Z4512,Z931,Z931⟩,⟨Z1833,(R Z5100 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6024,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z257,Z3729,(R (R Z7605 u40 40) u83 83),Z257⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4777,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u45 Z2084 45),(R Z5312 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6216,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z383,Z3990,Z7844,Z383⟩,⟨(R Z1411 u83 83),(R (R (R Z4935 u12 12) u76 76) u126 126),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2244,Z5457,Z2244,Z2244⟩,⟨Z3035,(R Z6444 u83 83),Z3035,Z3035⟩⟩,⟨⟨(R Z563 u76 76),Z4164,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),(R Z5752 u126 126),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3232 u64 64),Z6648,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R Z7060 u40 40),(R u1 Z99 1)⟩,⟨(R Z1039 u83 83),Z4612,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R Z1868 u98 98),Z5164,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2678,(R Z6072 u40 40),Z2678,Z2678⟩⟩,⟨⟨Z285,Z3774,(R Z7709 u40 40),Z285⟩,⟨Z1307,Z4817,Z1307,Z1307⟩,⟨Z2153,(R Z5334 u20 20),Z2153,Z2153⟩,⟨(R u113 Z2939 113),Z6266,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1448,(R (R Z4952 u12 12) u76 76),Z1448,Z1448⟩,⟨(R Z2292 u76 76),Z5512,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3055,(R Z6536 u98 98),Z3055,Z3055⟩⟩,⟨⟨(R u80 Z710 80),(R Z4260 u20 20),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1594 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R Z5844 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u120 120) u126 126) 128),Z6684,(R u128 (R (R (R Z3316 u112 112) u120 120) u126 126) 128),(R u128 (R (R (R Z3316 u112 112) u120 120) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3615,Z7165,(R Z164 u20 20)⟩,⟨(R u24 Z1108 24),Z4692,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1934,(R Z5214 u103 103),Z1934,Z1934⟩,⟨(R u56 Z2738 56),(R Z6118 u83 83),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z307,Z3855,(R (R Z7746 u40 40) u98 98),Z307⟩,⟨Z1343,(R (R Z4881 u103 103) u126 126),Z1343,Z1343⟩,⟨Z2194,(R Z5363 u20 20),Z2194,Z2194⟩,⟨Z2976,Z6368,Z2976,Z2976⟩⟩,⟨⟨Z502,(R (R Z4084 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z5546 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3082,(R Z6572 u40 40),Z3082,Z3082⟩⟩,⟨⟨(R u80 Z817 80),Z4314,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1723,(R (R Z5041 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z5956,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3339,Z6772,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R Z6829 u98 98),(R u1 Z8 1)⟩,⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R Z4338 u103 103),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨Z1736,(R (R (R Z5048 u12 12) u76 76) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z5966,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z174,Z3633,(R Z7269 u40 40),Z174⟩,⟨Z1131,(R (R Z4733 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1953,Z5228,Z1953,Z1953⟩,⟨(R u56 Z2750 56),Z6134,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z315,Z3866,(R Z7761 u98 98),Z315⟩,⟨Z1349,(R (R (R Z4905 u12 12) u20 20) u76 76),Z1349,Z1349⟩,⟨Z2204,(R (R Z5377 u20 20) u112 112),Z2204,Z2204⟩,⟨Z2992,Z6378,Z2992,Z2992⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R (R Z5564 u103 103) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,Z6582,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,(R Z6857 u40 40),(R u65 Z30 65)⟩,⟨Z920,(R Z4416 u126 126),Z920,Z920⟩,⟨(R Z1814 u103 103),(R Z5074 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6003,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R Z7542 u40 40),(R u65 Z221 65)⟩,⟨Z1194,(R (R Z4750 u12 12) u76 76),Z1194,Z1194⟩,⟨(R Z1998 u40 40),Z5284,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2796 56),Z6192,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z350 u103 103),Z3946,(R Z7803 u40 40),(R Z350 u103 103)⟩,⟨Z1377,(R (R Z4923 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2231,(R Z5405 u20 20),Z2231,Z2231⟩,⟨Z3020,(R (R Z6420 u40 40) u83 83),Z3020,Z3020⟩⟩,⟨⟨Z550,Z4124,Z550,Z550⟩,⟨(R u29 Z1508 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R Z5658 u112 112),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6620 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z6951 u40 40),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4552,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1851,(R Z5125 u126 126),Z1851,Z1851⟩,⟨(R Z2652 u20 20),Z6038,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z265,Z3756,(R Z7614 u83 83),Z265⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4789 u20 20),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u109 Z2121 109),(R Z5318 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6228,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z392,Z4016,Z392,Z392⟩,⟨Z1420,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1420,Z1420⟩,⟨Z2253,Z5478,Z2253,Z2253⟩,⟨Z3043,(R Z6502 u40 40),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4200,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5781 u112 112) u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u128 Z3242 128),Z6662,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z7129 u40 40) u98 98),(R u1 Z104 1)⟩,⟨Z1065,(R Z4628 u103 103),Z1065,Z1065⟩,⟨(R u45 Z1879 45),(R Z5176 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2687 49),Z6082,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z290,Z3799,(R Z7734 u98 98),Z290⟩,⟨Z1322,Z4827,Z1322,Z1322⟩,⟨Z2166,(R Z5342 u20 20),Z2166,Z2166⟩,⟨Z2950,Z6278,Z2950,Z2950⟩⟩,⟨⟨Z466,(R (R Z4066 u12 12) u76 76),Z466,Z466⟩,⟨(R Z1460 u76 76),(R (R Z4957 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2299 45),Z5525,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3066,(R Z6546 u98 98),Z3066,Z3066⟩⟩,⟨⟨(R Z746 u16 16),(R Z4272 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1645 128),(R (R Z5028 u12 12) u76 76),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2512 113),Z5875,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,Z6702,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z6833,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4362 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R (R Z5055 u12 12) u76 76),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z5978 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z3641,(R Z7323 u83 83),Z183⟩,⟨(R Z1143 u88 88),(R (R Z4737 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1970,Z5240,Z1970,Z1970⟩,⟨(R (R Z2781 u120 120) u126 126),Z6144,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z323,Z3875,(R Z7772 u40 40),Z323⟩,⟨Z1354,(R (R Z4909 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2210,(R Z5383 u20 20),Z2210,Z2210⟩,⟨Z2996,Z6386,Z2996,Z2996⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4101 u12 12) u76 76) u112 112),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z5575 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3091 128),Z6590,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R Z6861 u40 40),Z35⟩,⟨Z924,(R Z4452 u112 112),Z924,Z924⟩,⟨Z1820,(R (R Z5083 u20 20) u112 112),Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6010,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R (R Z7580 u40 40) u83 83),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z4761,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2069,(R Z5291 u103 103),Z2069,Z2069⟩,⟨Z2807,Z6200,Z2807,Z2807⟩⟩,⟨⟨Z354,(R (R Z3974 u12 12) u76 76),(R Z7808 u40 40),Z354⟩,⟨Z1396,(R (R Z4927 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2237,(R Z5416 u20 20),Z2237,Z2237⟩,⟨Z3028,(R Z6428 u83 83),Z3028,Z3028⟩⟩,⟨⟨Z556,Z4132,Z556,Z556⟩,⟨(R u93 Z1528 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z5670 u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6632,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z7009 u40 40),(R u65 Z69 65)⟩,⟨Z1029,(R Z4584 u126 126),Z1029,Z1029⟩,⟨Z1861,(R Z5136 u126 126),Z1861,Z1861⟩,⟨Z2668,(R Z6052 u83 83),Z2668,Z2668⟩⟩,⟨⟨Z270,Z3761,(R Z7690 u98 98),Z270⟩,⟨(R u93 Z1281 93),Z4799,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z5326 u20 20),Z2136,Z2136⟩,⟨(R u49 Z2901 49),Z6252,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2266 u12 12),(R Z5492 u126 126),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3047,Z6512,Z3047,Z3047⟩⟩,⟨⟨Z671,Z4228,Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5822 u103 103),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3263,Z6674,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,Z7138,(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z4648 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R Z5193 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6090,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z294,Z3829,(R Z7738 u98 98),Z294⟩,⟨Z1329,(R Z4847 u126 126),Z1329,Z1329⟩,⟨(R Z2184 u98 98),(R Z5351 u20 20),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2959,Z6288,Z2959,Z2959⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4072 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1465 u76 76),(R (R (R Z4961 u12 12) u76 76) u112 112),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2313 109),(R Z5530 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),(R Z6554 u98 98),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4292 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z5926,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,Z6724,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R Z6842 u98 98),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4382,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1788,Z5060,Z1788,Z1788⟩,⟨(R u113 Z2552 113),(R Z5990 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z190,Z3647,Z7390,Z190⟩,⟨(R Z1147 u88 88),(R (R Z4741 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z5246,Z1974,Z1974⟩,⟨(R Z2785 u126 126),Z6152,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z331,Z3879,Z7779,Z331⟩,⟨Z1358,(R (R Z4914 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2218,(R (R Z5391 u20 20) u103 103),Z2218,Z2218⟩,⟨Z3002,Z6394,Z3002,Z3002⟩⟩,⟨⟨Z528,(R (R Z4110 u12 12) u76 76),Z528,Z528⟩,⟨(R u93 Z1498 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R Z5603 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3095 128),(R Z6602 u40 40),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,Z6866,(R u1 Z39 1)⟩,⟨Z928,Z4503,Z928,Z928⟩,⟨Z1827,Z5090,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6018,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z251,Z3719,(R (R Z7597 u40 40) u83 83),Z251⟩,⟨(R u24 Z1204 24),Z4771,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5300,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R Z2835 u120 120),Z6210,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3984,(R Z7815 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1408 u83 83),(R (R Z4931 u12 12) u76 76),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2241,(R Z5441 u126 126),Z2241,Z2241⟩,⟨Z3032,(R Z6436 u83 83),Z3032,Z3032⟩⟩,⟨⟨(R Z560 u76 76),Z4152,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),(R Z5707 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3182 u64 64),Z6640,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R Z7014 u40 40),(R u1 Z90 1)⟩,⟨(R (R Z1036 u83 83) u88 88),Z4600,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R Z1865 u98 98),Z5158,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2675 u120 120),Z6066,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z281,Z3765,(R Z7706 u40 40),Z281⟩,⟨(R u93 Z1293 93),Z4814,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R Z5331 u20 20),Z2150,Z2150⟩,⟨(R u113 Z2928 113),Z6260,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4052 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1443,(R (R (R Z4949 u12 12) u20 20) u76 76),Z1443,Z1443⟩,⟨Z2282,(R Z5506 u126 126),Z2282,Z2282⟩,⟨Z3051,Z6524,Z3051,Z3051⟩⟩,⟨⟨(R Z695 u16 16),Z4252,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R (R Z5835 u103 103) u126 126),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 (R (R Z3313 u112 112) u126 126) 128),Z6681,(R u128 (R (R Z3313 u112 112) u126 126) 128),(R u128 (R (R Z3313 u112 112) u126 126) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3594,(R Z7148 u40 40),Z141⟩,⟨(R u24 Z1096 24),Z4672,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1924,(R (R Z5203 u20 20) u112 112),Z1924,Z1924⟩,⟨Z2734,Z6102,Z2734,Z2734⟩⟩,⟨⟨Z298,Z3850,(R (R Z7743 u40 40) u98 98),Z298⟩,⟨Z1336,(R Z4860 u103 103),Z1336,Z1336⟩,⟨(R Z2188 u98 98),(R Z5360 u20 20),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2965,(R Z6362 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z491,(R (R Z4078 u12 12) u76 76),Z491,Z491⟩,⟨(R u29 Z1475 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z5541,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3079 128),(R Z6562 u98 98),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4306 u20 20) u126 126),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),Z5946,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3333,Z6757,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,Z6850,(R u65 Z26 65)⟩,⟨(R Z905 u20 20),(R Z4392 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1800,Z5070,Z1800,Z1800⟩,⟨(R Z2574 u98 98),(R Z5998 u40 40),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z194,Z3672,(R Z7531 u40 40),Z194⟩,⟨(R u24 Z1155 24),(R (R Z4745 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1990,(R Z5256 u126 126),Z1990,Z1990⟩,⟨(R u56 Z2790 56),Z6164,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z343,Z3884,(R Z7798 u40 40),Z343⟩,⟨Z1369,(R (R (R Z4919 u12 12) u76 76) u126 126),Z1369,Z1369⟩,⟨Z2223,(R Z5397 u20 20),Z2223,Z2223⟩,⟨Z3009,(R (R Z6412 u83 83) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4115 u12 12) u76 76) u126 126),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z5635,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3102,(R Z6610 u40 40),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z6894,(R u1 Z43 1)⟩,⟨Z932,(R Z4524 u103 103),Z932,Z932⟩,⟨Z1834,Z5103,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6030,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,Z3733,(R (R Z7607 u40 40) u83 83),Z261⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4781,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2107,(R Z5313 u20 20),Z2107,Z2107⟩,⟨(R Z2839 u103 103),Z6218,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z384 80),Z3992,Z7846,(R u80 Z384 80)⟩,⟨(R Z1412 u83 83),(R (R Z4936 u12 12) u76 76),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2245,(R Z5462 u126 126),Z2245,Z2245⟩,⟨Z3037,(R Z6494 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z564,Z4180,Z564,Z564⟩,⟨(R u29 Z1557 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R Z5756 u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),Z6654,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7061,(R u1 Z100 1)⟩,⟨(R (R Z1040 u83 83) u88 88),(R Z4616 u126 126),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1869,(R Z5165 u103 103),Z1869,Z1869⟩,⟨(R Z2679 u120 120),Z6074,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z286,Z3780,(R Z7710 u40 40),Z286⟩,⟨Z1311,(R Z4818 u103 103),Z1311,Z1311⟩,⟨Z2154,(R (R Z5335 u20 20) u112 112),Z2154,Z2154⟩,⟨Z2942,Z6268,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1450,(R (R Z4953 u12 12) u76 76),Z1450,Z1450⟩,⟨(R (R Z2293 u76 76) u112 112),Z5518,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3056,(R (R Z6538 u40 40) u98 98),Z3056,Z3056⟩⟩,⟨⟨(R u80 Z712 80),(R Z4261 u20 20),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1595 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),(R (R Z5845 u112 112) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,Z6690,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3618,(R Z7207 u40 40),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1111 24),(R (R Z4704 u112 112) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,(R Z5220 u126 126),Z1943,Z1943⟩,⟨Z2742,(R Z6120 u83 83),Z2742,Z2742⟩⟩,⟨⟨Z308,Z3856,(R Z7748 u98 98),Z308⟩,⟨Z1344,(R Z4887 u126 126),Z1344,Z1344⟩,⟨Z2197,(R Z5373 u20 20),Z2197,Z2197⟩,⟨Z2982,(R Z6369 u40 40),Z2982,Z2982⟩⟩,⟨⟨Z503,(R (R Z4085 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1486 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z5548,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3083 128),Z6574,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4316,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1731,(R (R (R Z5042 u12 12) u76 76) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z5958,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,(R Z6798 u40 40),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43196 ok43196)
