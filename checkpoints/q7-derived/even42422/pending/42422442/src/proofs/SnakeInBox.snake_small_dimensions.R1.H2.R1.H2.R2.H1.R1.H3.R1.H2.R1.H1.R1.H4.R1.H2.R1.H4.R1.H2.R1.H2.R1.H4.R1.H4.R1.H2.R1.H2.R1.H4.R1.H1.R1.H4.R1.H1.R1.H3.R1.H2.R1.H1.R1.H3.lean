import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 963865988238262300) (lf 1417261) (lf 1417261)) (node (lf 1468229558381068294) (lf 1130533257969762312) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057823917) (lf 7674737337554715590692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140924421) (lf 8456265758) (lf 1140924421) (lf 1140924421)) (node (lf 1080969475564880044) (lf 131956428636190) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13624729743) (lf 1130533259983028262) (lf 13624729743) (lf 13624729743)) (lf 7852679221)) (node (node (lf 3422740499) (lf 112163609141324) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 1008905284254859310) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 6789140484234552836104) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 303139) (lf 864785690750451728) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 918844288031883328) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 8560117990604973473806) (lf 16443580645) (lf 16443580645)) (lf 3473723))) (node (node (node (lf 1335443) (lf 112163272884240) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 963882480912924700) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 1130504671069667342) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324271) (lf 8560118003799113007142) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7453250302387237781643) (lf 109962705862691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 117660629598248) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 138004548419692) (lf 15101206733) (lf 15101206733)) (lf 69826975260727)) (node (node (lf 12147925125) (lf 15034138691) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 1135024765519495214) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 6051171644292049518604) (lf 15101304989) (lf 15101304989)) (lf 3375377)) (node (node (lf 99517413499013) (lf 109963377033232) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 15034138824) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 8781388850795878055956) (lf 7986798663) (lf 7986798663)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 864776894858919964) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 1135001672419213342) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162635) (lf 828747553654112278) (lf 59928820162635) (lf 59928820162635)) (node (lf 1657386792662171752) (lf 7674728341350577111096) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 95118293049477) (lf 1135002774548742190) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 131949851967528) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1130538758749208632) (lf 14430134419) (lf 14430134419)) (lf 860217)) (node (node (lf 188437) (lf 131949851967555) (lf 188437) (lf 188437)) (node (lf 516139) (lf 109963243405364) (lf 516139) (lf 516139)) (node (lf 876645) (lf 9076536751577721241612) (lf 876645) (lf 876645)) (lf 3473695)) (node (node (lf 127005875364007) (lf 117661435002896) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557171377) (lf 1080976069211586636) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584161833) (lf 828759098526203926) (lf 7584161833) (lf 7584161833)) (lf 3228003))) (node (node (node (lf 4764852231) (lf 105564055535646) (lf 4764852231) (lf 4764852231)) (node (lf 131404458746023) (lf 1135007169977434142) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 1062939682415673380) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177905) (lf 9076897092324469669996) (lf 16175177905) (lf 16175177905))) (node (node (lf 81604190059559036492267526) (lf 117659958534198) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93694038668630720082395158) (lf 1080973873275338796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108003719927611542) (lf 1108015261108060268) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093884496544902529086)) (node (node (lf 10478020865789331144716) (lf 100059182252048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 117661167435830) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 792723703900438542) (lf 1925283) (lf 1925283)) (lf 3375405)) (node (node (lf 57728185999369) (lf 810733698323562524) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 1130484879457419272) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 936845490522816548) (lf 1941613) (lf 1941613)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 10938990608) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 8855247889082935050268) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023060679) (lf 1107970729612066824) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497500845) (lf 8560226089090658467876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 109960357789828) (lf 105564055535656) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 918828887084204072) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159878) (lf 101166881374235) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16980549875)) (node (node (lf 14161436819) (lf 15034024003) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 963875885051019310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 6789149491433807593480) (lf 2056403) (lf 2056403)) (lf 3482023)) (node (node (lf 1351843) (lf 123156845395984) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 1135017070146060352) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 9076861011850404134926) (lf 15906676933) (lf 15906676933)) (lf 3408193))) (node (node (node (lf 872488965) (lf 15033720848) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 1135024764311535644) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 747682760227078164) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090799) (lf 936849889374634040) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42332338626565) (lf 123158389948460) (lf 42332338626565) (lf 42332338626565)) (node (lf 93089501971846011145191444) (lf 138551887888424) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 138005085290612) (lf 16175079633) (lf 16175079633)) (lf 135805928259766)) (node (node (lf 2080563207) (lf 138552827412547) (lf 2080563207) (lf 2080563207)) (node (lf 4362543145) (lf 123156980285486) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 792714907673067532) (lf 16980353229) (lf 16980353229)) (lf 3490065)) (node (node (lf 1026915284114751620) (lf 1080963973643681808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105565935550638) (lf 138553499123836) (lf 105565935550638) (lf 105565935550638)) (node (lf 16577798375) (lf 8560117993903508357140) (lf 16577798375) (lf 16577798375)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 918841536836894748) (lf 13221601413) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 864790088797028382) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 747687708499165220) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192107241) (lf 8707800052675719594040) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 774704907278172292) (lf 864790088998453300) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134155184259268) (lf 1130534361642156102) (lf 134155184259268) (lf 134155184259268)) (lf 1040507)) (node (node (lf 3825377289) (lf 774704900767711248) (lf 3825377289) (lf 3825377289)) (node (lf 1548459) (lf 9298077846437966217268) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 936845488912203788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 1035923583015338118) (lf 15034138640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953526449) (lf 15034138750) (lf 12953526449) (lf 12953526449)) (node (lf 131957033582820) (lf 9076861016248450646038) (lf 131957033582820) (lf 131957033582820)) (lf 3178857))) (node (node (node (lf 9597689991) (lf 112161125400606) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 14362935326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 1098968479434702884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16174948529)) (node (node (lf 95667109314694) (lf 109964048228416) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091751) (lf 1008918478260371500) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1130538762373087342) (lf 761931) (lf 761931)) (lf 16980517057)) (node (node (lf 10537312397) (lf 14361542672) (lf 10537312397) (lf 10537312397)) (node (lf 4362575901) (lf 109963377623094) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 7674584203072756809742) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 10920940896786378424328) (lf 117658213400604) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1459221259480481796) (lf 1130493675550572552) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930637) (lf 1107982276363206692) (lf 68727060930637) (lf 68727060930637)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 95668450738192) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 900825489059872796) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503777927) (lf 1130494775330652172) (lf 15503777927) (lf 15503777927)) (node (lf 8855504637150434525356) (lf 9076734923155465437220) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13422895236) (lf 15033983016) (lf 13422895236) (lf 13422895236)) (node (lf 16308936883) (lf 117659421491240) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 107763951951940) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16980549813)) (node (node (lf 3557007381) (lf 13423108222) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 1135017068938100782) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1044931879700856840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529)) (node (node (lf 1351717) (lf 117659421491216) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 1080981571198910528) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 7305586274501646270484) (lf 15369543845) (lf 15369543845)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 138549404860432) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 100059182333982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 828747553519894548) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943791) (lf 1098979475960266808) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932933) (lf 864786796906020910) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716973740197) (lf 1080976068271767592) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 1130517868027969592) (lf 132506252353737) (lf 132506252353737)) (lf 7986913385)) (node (node (lf 118209782145159) (lf 131956429316208) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 963875885453672500) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523603999) (lf 6789140486433576091660) (lf 8523603999) (lf 8523603999)) (lf 3391773)) (node (node (lf 30239724216359) (lf 117660629598224) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 138551887904892) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 7231862349700968775702) (lf 16040911047) (lf 16040911047)) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 123158389817372) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015240155303) (lf 123157382332446) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 828752501791981604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192074417) (lf 9076861034940148318264) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7527046286980775231620) (lf 123157382455348) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 963870387358580780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 1130538760359821392) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2072701)) (node (node (lf 1261038683465875464) (lf 117658213384208) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564843) (lf 1135024765922148404) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 8707691942095406694412) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 22542605918217) (lf 131956428636176) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 131956428750960) (lf 565315) (lf 565315)) (node (lf 131957033566408) (lf 7305658340891777351716) (lf 131957033566408) (lf 131957033566408)) (lf 3342697))) (node (node (node (lf 10134610055) (lf 15033720862) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 13422805022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730827) (lf 138000521805862) (lf 16040730827) (lf 16040730827)) (lf 7986896979)) (node (node (lf 44531361882121) (lf 117660629598243) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 1080981569856733228) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 6789041405042750504968) (lf 778267) (lf 778267)) (lf 16913400000)) (node (node (lf 10551960982613777399822) (lf 8455962640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 123159665098806) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 9076536752677232869390) (lf 7047258149) (lf 7047258149)) (lf 3375413)) (node (node (lf 7181017131) (lf 85770363011100) (lf 7181017131) (lf 7181017131)) (node (lf 13490495621) (lf 138000521560072) (lf 13490495621) (lf 13490495621)) (node (lf 68726792429613) (lf 8560118002699601379364) (lf 68726792429613) (lf 68726792429613)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 13423108112) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 123158725361692) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 1062934733606715404) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 828759099599945766) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 783720904101576748) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 123157382332456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 184725470322764) (lf 138002669371472) (lf 184725470322764) (lf 184725470322764)) (lf 8523800691)) (node (node (lf 12147925139) (lf 123158993141827) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 9298077843139431333934) (lf 3825655849) (lf 3825655849)) (node (lf 8389369885) (lf 8560172030501967134728) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 55528894341157) (lf 918833285130780688) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309023) (lf 123158994157644) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 7231862348601457147924) (lf 7047274535) (lf 7047274535)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 85766403506204) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 109962705862686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1130537656821645332) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946281) (lf 1099008063262589036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81000834017446539126980612) (lf 117659421663278) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 14362329128) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761491) (lf 1130533261190987832) (lf 1761491) (lf 1761491)) (lf 974905)) (node (node (lf 963870385950048390) (lf 15033720958) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12886417590) (lf 117661167419444) (lf 12886417590) (lf 12886417590)) (node (lf 1843423) (lf 8560027917512914272268) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 88859811084653856798556166) (lf 14362935312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691389105) (lf 117661435412556) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 8707601875600417259542) (lf 15503777959) (lf 15503777959)) (lf 3539291))) (node (node (node (lf 2617319431) (lf 94568939094046) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 918834384642424862) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 936838892849070116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177961) (lf 9076843033735778336848) (lf 16175177961) (lf 16175177961))) (node (node (lf 17043571204103) (lf 864791194952532022) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424767508503) (lf 963875884916801580) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1130538761970434152) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050138345532)) (node (node (lf 1286299) (lf 2684600336) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 1080962875072053300) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 6051198666989325418510) (lf 1892547) (lf 1892547)) (lf 3408169)) (node (node (lf 57727112241161) (lf 131949851967504) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 129752774959212) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 9076545771971115532324) (lf 15906726091) (lf 15906726091)) (lf 3309935))) (node (node (node (lf 13355901063) (lf 131948912074782) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 15034138654) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027382927) (lf 1130517866820010022) (lf 14027382927) (lf 14027382927)) (lf 16577880243)) (node (node (lf 1225023080250834952) (lf 1080969474624847936) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968418967) (lf 123156846067756) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 792716006916276232) (lf 1810635) (lf 1810635)) (lf 3162371)) (node (node (lf 15033958556) (lf 15032713232) (lf 15033958556) (lf 15033958556)) (node (lf 12953559221) (lf 1080987068085960758) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 1044931880103510030) (lf 7852564549) (lf 7852564549)) (lf 3408183)) (node (node (lf 15772000427) (lf 1008900885000323100) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1130517864806744072) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 7674728330355460833316) (lf 139104127639757) (lf 139104127639757)) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 1008901984511967260) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430052551) (lf 1130534357481406472) (lf 14430052551) (lf 14430052551)) (node (lf 132507057627309) (lf 8560181053094384680996) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2751602697) (lf 94568939094056) (lf 2751602697) (lf 2751602697)) (node (lf 131954281685166) (lf 138553498501150) (lf 131954281685166) (lf 131954281685166)) (node (lf 16040845511) (lf 1071947981182058534) (lf 16040845511) (lf 16040845511)) (lf 68727329415221)) (node (node (lf 10134659219) (lf 112163608428611) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 963870387492798510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 7674584199774221926408) (lf 2056415) (lf 2056415)) (lf 3326211)) (node (node (lf 319523) (lf 109962705862672) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 117661167517760) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 9002839848374808018958) (lf 15638241477) (lf 15638241477)) (lf 3506491))) (node (node (node (lf 1597587) (lf 14361583632) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8855355975473992138780) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 1062934733740933134) (lf 128106595131529) (lf 128106595131529)) (node (lf 110621361578709332567834670) (lf 9076861025044543668262) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1155085) (lf 918828892922937388) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 112163608428584) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 130853696135278) (lf 16174948557) (lf 16174948557)) (lf 135805995245751)) (node (node (lf 810733704834072708) (lf 15034138819) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639465) (lf 117659422146606) (lf 3825639465) (lf 3825639465)) (node (lf 1810637) (lf 792711609138135052) (lf 1810637) (lf 1810637)) (lf 3408145)) (node (node (lf 125906229502117) (lf 918834384642424848) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 131955758268528) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 9076536755975767752724) (lf 7986798631) (lf 7986798631)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 109961632309276) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 109962840096798) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 1044920335768289302) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171728) (lf 8707746009480191049784) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 112710479093893) (lf 95668451393582) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 963865989312004140) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161584277) (lf 1062957274601717828) (lf 14161584277) (lf 14161584277)) (lf 1693418338862825528)) (node (node (lf 3825393673) (lf 138549404876924) (lf 3825393673) (lf 3825393673)) (node (lf 417835) (lf 963882482523537460) (lf 417835) (lf 417835)) (node (lf 827459) (lf 792724803277864972) (lf 827459) (lf 827459)) (lf 3490079)) (node (node (lf 127005338427527) (lf 123158993141776) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559225) (lf 1135019264740130892) (lf 12953559225) (lf 12953559225)) (node (lf 13282160193960349040680) (lf 1107982275423682582) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260771))) (node (node (node (lf 2617434119) (lf 105557613084702) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 109964048203806) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130533259848810532) (lf 130305886822541) (lf 130305886822541)) (lf 16175145169)) (node (node (lf 9961448974183116652550) (lf 1135007172595253302) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 1135017068803883052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 1130538762238869612) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093884496544902398014)) (node (node (lf 10478164980977407000588) (lf 105557411479568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 123158725574710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 6789140487533087719438) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 10920724715757726105608) (lf 819740897712521244) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1459221259950268482) (lf 698140414741495816) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 68726792478797) (lf 1044931881579905060) (lf 68726792478797) (lf 68726792478797)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 4496539664) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 810733703289798684) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 1130538755527983112) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127393965) (lf 8707800041680603316260) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 109960357789828) (lf 112161125400616) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 123156845396008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999913480043151502) (lf 101166882185272) (lf 999913480043151502) (lf 999913480043151502)) (lf 139104664576181)) (node (node (lf 7748434236364146507923) (lf 131954818023491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1008911881324724270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 8560036922513145774088) (lf 1728667) (lf 1728667)) (lf 3514795)) (node (node (lf 1368227) (lf 1135001672419213328) (lf 1368227) (lf 1368227)) (node (lf 16980091037) (lf 109964048711744) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 6051207677487115059220) (lf 15906676901) (lf 15906676901)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 15032934416) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 117658214187036) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 1130494775867523092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194343) (lf 1044936280431722552) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 1135001675037114412) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337380) (lf 13422805032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 135251742646390) (lf 123709085556937) (lf 123709085556937)) (lf 135805928128694)) (node (node (lf 3691241495) (lf 14362632318) (lf 3691241495) (lf 3691241495)) (node (lf 4362543145) (lf 1080959576537169966) (lf 4362543145) (lf 4362543145)) (node (lf 14832738461) (lf 6051207673089068548108) (lf 14832738461) (lf 14832738461)) (lf 3375385)) (node (node (lf 1026919682161262724) (lf 100064014286864) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 15034024062) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 9076861015148939018260) (lf 15638257863) (lf 15638257863)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 117658213441564) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 109963242799134) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132458639373) (lf 1130494776941264932) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194349) (lf 8781587028970692018232) (lf 16175194349) (lf 16175194349))) (node (node (lf 918820095354028164) (lf 109963242799139) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759956) (lf 1008905284120641580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120960373522580) (lf 1130531063778312272) (lf 120960373522580) (lf 120960373522580)) (lf 2072827)) (node (node (lf 172041) (lf 819740897712504848) (lf 172041) (lf 172041)) (node (lf 1548443) (lf 918833288486420532) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1062946278478807052) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 1035927981061849222) (lf 131955757547536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953526449) (lf 1135039061855010928) (lf 12953526449) (lf 12953526449)) (node (lf 1080992019110461640) (lf 792724804888477732) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 112155286855710) (lf 10134560903) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 15034023966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 1130537657895387172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8892402629997261095088)) (node (node (lf 9346855575561) (lf 109964250579008) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091735) (lf 9298077842039919706156) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007709) (lf 792710509358055432) (lf 1007709) (lf 1007709)) (lf 16980385985)) (node (node (lf 8117414155484147122316) (lf 15032631312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 963882482657755190) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 8560027918612425900046) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 1400875) (lf 123155771539484) (lf 1400875) (lf 1400875)) (node (lf 13758963909) (lf 747682759421771784) (lf 13758963909) (lf 13758963909)) (node (lf 68727060930605) (lf 7231952429390097743908) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 100066497314832) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 963875883843059740) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8486466154191170060422) (lf 96767426265100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368015970476) (lf 9076843009546522525732) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1006739467) (lf 131952334995496) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 123156979630120) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 108863463579718) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16443547829)) (node (node (lf 29139004465157) (lf 13422805059) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825655861) (lf 109962840752174) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 7674674271766769500168) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 29140078370853) (lf 123156979630096) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 1135024766727454784) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 6125057704176870785044) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 10939777040) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 13422100510) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1130504671472320532) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1107986675215024184) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 918829992434565166) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740181) (lf 15034138664) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898653896) (lf 1044936279022436408) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 974965)) (node (node (lf 100065692762246) (lf 138553498820732) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565532897460) (lf 8855301945472603127860) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 7231862344203410636812) (lf 15101321431) (lf 15101321431)) (lf 3440925)) (node (node (lf 30239724199943) (lf 1080969471201902608) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 123159665279052) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 7305649325995941199894) (lf 16040911015) (lf 16040911015)) (lf 3277139))) (node (node (node (lf 1105927) (lf 89620667678748) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 1080962874132037662) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 1130504672546062372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194321) (lf 7674737355146901635140) (lf 16175194321) (lf 16175194321))) (node (node (lf 918828892453707908) (lf 123158390014004) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 1008906383632285740) (lf 1499191) (lf 1499191)) (node (lf 134155184144532) (lf 1062977065811017832) (lf 134155184144532) (lf 134155184144532)) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 123155771523088) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 1080987067951743028) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 8707800028486463782924) (lf 1876131) (lf 1876131)) (lf 3309863)) (node (node (lf 57727112241189) (lf 138553498501136) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 138553498517628) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 7674593222366639472676) (lf 7449976939) (lf 7449976939)) (lf 3162479))) (node (node (node (lf 11208351879) (lf 15032934430) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 117661435002910) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027415695) (lf 828753601303609382) (lf 14027415695) (lf 14027415695)) (lf 7986896947)) (node (node (lf 1224988445433233416) (lf 117660630409280) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669463) (lf 1135024765385277484) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 5534689829625983565832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16913268928)) (node (node (lf 15101075613) (lf 13422100496) (lf 15101075613) (lf 15101075613)) (node (lf 4094009373) (lf 1080981570527821878) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 792724803412082702) (lf 7852630117) (lf 7852630117)) (lf 3391797)) (node (node (lf 90068884478223274941366282) (lf 900814493943431196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369609413) (lf 828747552714588168) (lf 15369609413) (lf 15369609413)) (node (lf 68726792233005) (lf 8707691955289546227748) (lf 68726792233005) (lf 68726792233005)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 13422321680) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1080973872201596956) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 1130533258238197772) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574827) (lf 1044931881714122790) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476787339) (lf 878297596391964716) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 123157516566568) (lf 1482805) (lf 1482805)) (node (lf 184723389906960) (lf 127555161251944) (lf 184723389906960) (lf 184723389906960)) (lf 7986896951)) (node (node (lf 99516339626117) (lf 112161125810252) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655849) (lf 918829989951537198) (lf 3825655849) (lf 3825655849)) (node (lf 1843421) (lf 8560226073697495678984) (lf 1843421) (lf 1843421)) (lf 3162383)) (node (node (lf 88255274378863047984037892) (lf 117659824193552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 1080976074177642572) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 7305649324896429572116) (lf 7986864231) (lf 7986864231)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 89620666974236) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 918828887084204062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 738675561106538518) (lf 1925323) (lf 1925323)) (node (lf 62129856946257) (lf 1108015262517346412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95118293049483) (lf 123156980588590) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447589) (lf 131956428636200) (lf 103916265447589) (lf 103916265447589)) (node (lf 1990867) (lf 1071957876786708536) (lf 1990867) (lf 1990867)) (lf 958569)) (node (node (lf 117659959222406) (lf 15033417795) (lf 117659959222406) (lf 117659959222406)) (node (lf 12886417588) (lf 123158725558324) (lf 12886417588) (lf 12886417588)) (node (lf 1843421) (lf 8707601870102859120652) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 88859811120682653817520134) (lf 15034023952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 1080987069562355788) (lf 12953575609) (lf 12953575609)) (node (lf 9076870068535266164902) (lf 8781388851895389683734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 95668450738206) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 117659958427678) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 1130517866685792292) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 9076861048134287851600) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 25840603766799) (lf 109963377926198) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258007) (lf 918844286689706028) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 1071986464089030764) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852565098911132447113276)) (node (node (lf 1269907) (lf 94560953024528) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 900825490804703286) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 6051207674188580175886) (lf 1892515) (lf 1892515)) (lf 3424553)) (node (node (lf 31338833158153) (lf 138546921832464) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 1130480481410842632) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 828759099465728036) (lf 16040943819) (lf 16040943819)) (lf 3375473))) (node (node (node (lf 13356032135) (lf 138549404860446) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961004) (lf 131955757547550) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845521) (lf 1044926383417786406) (lf 16040845521) (lf 16040845521)) (lf 9224480056519836713138)) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 1080958477025542188) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 6789077433839769534472) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 15033958556) (lf 131948911853584) (lf 15033958556) (lf 15033958556)) (node (lf 12953559213) (lf 1135030263614505014) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 1098975075632054286) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 11745452171) (lf 8855211860285916020764) (lf 11745452171) (lf 11745452171)) (node (lf 179227241013314) (lf 1044920334828765192) (lf 179227241013314) (lf 179227241013314)) (node (lf 139104127639725) (lf 8560172045895129923620) (lf 139104127639725) (lf 139104127639725)) (lf 3359103))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 59926403964965) (lf 900818891990007836) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 1098963530357309448) (lf 15503794375) (lf 15503794375)) (node (lf 139104127590605) (lf 9002902910864219226148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9740061023700435124228) (lf 95668450738216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131954281685164) (lf 15033417758) (lf 131954281685164) (lf 131954281685164)) (node (lf 14966907023) (lf 1130534359494672422) (lf 14966907023) (lf 14966907023)) (lf 8389566517)) (node (node (lf 12013723795) (lf 14362935331) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1008906383766503470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 8560027915313891016712) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 352291) (lf 918828887084204048) (lf 352291) (lf 352291)) (node (lf 16980091061) (lf 123158725656640) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 9076626824669780443150) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 14362632208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 918820094346887196) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 738675560972320788) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503521126143666995246) (lf 882806693846089784) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 24740152582155) (lf 918841537910636588) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325255864341) (lf 15034023976) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 138004682637422) (lf 15101206729) (lf 15101206729)) (lf 135805189939383)) (node (node (lf 1237015) (lf 131955757547587) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 1080987067549089838) (lf 3825639465) (lf 3825639465)) (node (lf 2072797) (lf 6789041407241773760524) (lf 2072797) (lf 2072797)) (lf 3440913)) (node (node (lf 810742502000967812) (lf 117659958427664) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575599) (lf 138552828035196) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 828759098391986196) (lf 6912794663) (lf 6912794663)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 109964250284060) (lf 10000375941) (lf 10000375941)) (node (lf 34637770711055) (lf 117659421491230) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 1062934734277804054) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657386792662138960) (lf 7674737348549831868472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112711552835717) (lf 95665967882286) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 1008901985585709100) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832672917) (lf 1062958374113345606) (lf 14832672917) (lf 14832672917)) (lf 2056315)) (node (node (lf 188425) (lf 138546921832515) (lf 188425) (lf 188425)) (node (lf 94905178124558540946620442) (lf 1008918478797242420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 827427) (lf 8707610877302113878028) (lf 827427) (lf 827427)) (lf 3178789)) (node (node (lf 819750800901554310) (lf 1135019264605519888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559217) (lf 131956429471856) (lf 12953559217) (lf 12953559217)) (node (lf 132506789404873) (lf 7674674279463350894614) (lf 132506789404873) (lf 132506789404873)) (lf 3309923))) (node (node (node (lf 4764917767) (lf 13422321694) (lf 4764917767) (lf 4764917767)) (node (lf 131404458745999) (lf 117660629598238) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 1071946881670430756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175145137)) (node (node (lf 11745222795) (lf 100066497904694) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 109962706534444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1099009161364930670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544365527102)) (node (node (lf 10478164998020038606868) (lf 13422018576) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 1080973873946427446) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 7231862345302922264590) (lf 1990819) (lf 1990819)) (lf 3457325)) (node (node (lf 10920940896786378440740) (lf 864776894657314844) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1459208065340948484) (lf 1130485978969063432) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 68726792478765) (lf 1071953479344177188) (lf 68726792478765) (lf 68726792478765)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 10939072528) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 900819991501651996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503909063) (lf 738675560435449868) (lf 15503909063) (lf 15503909063)) (node (lf 9298240007368016167116) (lf 8781587017975575740452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 109960357789828) (lf 14361845800) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 810743593928343592) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 101166881923128) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16980549861)) (node (node (lf 1220629) (lf 138551887888451) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 123158725509166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 828759097586679816) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 1400995) (lf 94566456066064) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 963882483328843840) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 792716007721582612) (lf 16443547845) (lf 16443547845)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 15033982992) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 1080949680932519964) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 96767426330644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192058031) (lf 1062950678941237304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143965709) (lf 94568939765804) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593337364) (lf 117661435002920) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 138005219508342) (lf 132505178579145) (lf 132505178579145)) (lf 1112522164304265398)) (node (node (lf 30238650327059) (lf 14362329155) (lf 30238650327059) (lf 30238650327059)) (node (lf 532537) (lf 1008906384169156660) (lf 532537) (lf 532537)) (node (lf 16980353181) (lf 6125057699778824273932) (lf 16980353181) (lf 16980353181)) (lf 3408153)) (node (node (lf 8412526040113556504708) (lf 109964048203792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 1135039060915486832) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 6125057705276382412822) (lf 15638257831) (lf 15638257831)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 117658213703708) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 918833285130780702) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 96768030367780) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 9076734934150581715000) (lf 16175194345) (lf 16175194345))) (node (node (lf 918828891447050372) (lf 117659824193571) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 8855247897879028072492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184259220) (lf 1062963871671484496) (lf 134155184259220) (lf 134155184259220)) (lf 2056435)) (node (node (lf 466965) (lf 109961631989776) (lf 466965) (lf 466965)) (node (lf 2056381) (lf 123159665082420) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 7231952416195958210572) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 8486322024707295297670) (lf 138552827412496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581241) (lf 131955757662320) (lf 1581241) (lf 1581241)) (node (lf 128108541542600) (lf 6789149506826970382372) (lf 128108541542600) (lf 128108541542600)) (lf 3228009))) (node (node (node (lf 11208302727) (lf 14362632222) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 131954818023454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 1130538757407031332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913395)) (node (node (lf 44531361898509) (lf 918839888039215168) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505339063) (lf 918828890439909420) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 6789032397843495747592) (lf 761883) (lf 761883)) (lf 16175079617)) (node (node (lf 10551816850382935736334) (lf 131948911771664) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 1008918478931460150) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 8781388847497343172622) (lf 7852597349) (lf 7852597349)) (lf 3309875)) (node (node (lf 3154485291) (lf 109961632088092) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 1130494775062216712) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129722466349) (lf 7305739405685070168100) (lf 62129722466349) (lf 62129722466349)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 105564055535632) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 918844285615964188) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 138000521592844) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298226494919463764140) (lf 9076861023945032040484) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2885804043) (lf 138549404860456) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 864790088797028392) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 138001998282822) (lf 1712209) (lf 1712209)) (lf 1135041812513980596)) (node (node (lf 99516339626131) (lf 13423370366) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 963882482120884270) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 8560117987306438590472) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 24741763391493) (lf 819754091852234768) (lf 24741763391493) (lf 24741763391493)) (node (lf 8523358271) (lf 117660630106176) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 792723704303091732) (lf 7449944167) (lf 7449944167)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 8456265744) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 14361624606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 1044920335634071572) (lf 1679563) (lf 1679563)) (node (lf 1080995317913796782) (lf 1062963873080770640) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 80999653353768227677749252) (lf 117659421491235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 131955757547560) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 1130531062167699512) (lf 1728595) (lf 1728595)) (lf 974953)) (node (node (lf 117657878806662) (lf 138553498501187) (lf 117657878806662) (lf 117657878806662)) (node (lf 105565532897460) (lf 864790092957876276) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843423) (lf 7305649320498383061004) (lf 1843423) (lf 1843423)) (lf 3473693)) (node (node (lf 88858040197222780681601030) (lf 105561572507664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028280) (lf 1080981572004216908) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781959) (lf 7674584207470803320854) (lf 16577781959) (lf 16577781959)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 85770363232284) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 1135006070465789982) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 882795697320525860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194289) (lf 9076861041537218084932) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171471) (lf 98966986276916) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 900825490133614636) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1130533264412213352) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675347516)) (node (node (lf 237595) (lf 1080949679992307728) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 123157382938676) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 8707908114877520871436) (lf 1925351) (lf 1925351)) (lf 3326247)) (node (node (lf 31338833174537) (lf 15033417744) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 1135039055949430896) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 8560036937906308562980) (lf 7449960491) (lf 7449960491)) (lf 3244399))) (node (node (node (lf 13355835527) (lf 15033983006) (lf 13355835527) (lf 13355835527)) (node (lf 132503030849709) (lf 123158993141790) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966988999) (lf 1130504672680280102) (lf 14966988999) (lf 14966988999)) (lf 16577896691)) (node (node (lf 1225023080250851340) (lf 117660629622848) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 100617327796375) (lf 117659287928876) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 792714907404632072) (lf 1827037) (lf 1827037)) (lf 138554573062336)) (node (node (lf 1573020) (lf 112155286634512) (lf 1573020) (lf 1573020)) (node (lf 8389107757) (lf 1135024766056366134) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 828759097989333006) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 13758931077) (lf 1130504670667014152) (lf 13758931077) (lf 13758931077)) (node (lf 132507057873101) (lf 9002839860469435924516) (lf 132507057873101) (lf 132507057873101)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 13423370256) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 1135017067730141212) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 96767426281486) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574823) (lf 1107982276497424422) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13624270987) (lf 819749701120606252) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 1080963973643681832) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513271052884082704) (lf 138004279984232) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 8523800679)) (node (node (lf 10537312389) (lf 112158642372675) (lf 10537312389) (lf 10537312389)) (node (lf 466999) (lf 123159665033262) (lf 466999) (lf 466999)) (node (lf 15101305037) (lf 8707800026287440527368) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 88255274414891845003001860) (lf 123157382332432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 1135019269706186828) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 7674584206371291693076) (lf 7449927751) (lf 7449927751)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 774708756574732316) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 117659287257118) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 747682760361295894) (lf 1663115) (lf 1663115)) (node (lf 62129856913489) (lf 1099009162774216814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479093899) (lf 123158389964846) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447573) (lf 138553498501160) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728659) (lf 1130534360702631992) (lf 1728659) (lf 1728659)) (lf 7852597305)) (node (node (lf 1543675913) (lf 1135039055815114819) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 1080973873812209716) (lf 516157) (lf 516157)) (node (lf 1843409) (lf 8781388846397831544844) (lf 1843409) (lf 1843409)) (lf 3408159)) (node (node (lf 88859811120685952352403462) (lf 138551887888400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575601) (lf 123158993551436) (lf 12953575601) (lf 12953575601)) (node (lf 1908841) (lf 9002749780780306956310) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 98960543219742) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 123157516566558) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 1044925283906158628) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 9076861061328427384936) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 25840603750411) (lf 918834390481076278) (lf 25840603750411) (lf 25840603750411)) (node (lf 65425170161703) (lf 117661167353900) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917328870719638) (lf 1130534364192292972) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549869)) (node (node (lf 1269899) (lf 95660598870032) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 963875885587890230) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 792716007318929422) (lf 1990891) (lf 1990891)) (lf 3457321)) (node (node (lf 57728185999397) (lf 85764591566876) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 1130481580922486792) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 882802294994272292) (lf 16040943787) (lf 16040943787)) (lf 3408241))) (node (node (node (lf 1122313) (lf 138546787147806) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880044) (lf 138552827412510) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040730767) (lf 1130531060959739942) (lf 16040730767) (lf 16040730767)) (lf 2007157)) (node (node (lf 1543675923) (lf 105564056043584) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 1135001672554086444) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 6125057697579801018376) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 1835200) (lf 8456044560) (lf 1835200) (lf 1835200)) (node (lf 12953559197) (lf 123157517156406) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 1107982274886811662) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 15772016811) (lf 774704906270769180) (lf 15772016811) (lf 15772016811)) (node (lf 179225160597510) (lf 1130531058946473992) (lf 179225160597510) (lf 179225160597510)) (node (lf 130307900154029) (lf 9002893903664964468772) (lf 130307900154029) (lf 130307900154029)) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 963869286773194780) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512007) (lf 1130537656016338952) (lf 13490512007) (lf 13490512007)) (node (lf 139104127590573) (lf 9076689887159191650340) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9195012228) (lf 98966985670696) (lf 9195012228) (lf 9195012228)) (node (lf 1466419) (lf 109962705862696) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 1130538757541249062) (lf 16040648847) (lf 16040648847)) (lf 68727329300533)) (node (node (lf 14161207443) (lf 14362935363) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 900825490267832366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 792724803009429512) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 417827) (lf 117659287257104) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 1080973874617516096) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 8707800029585975410702) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 1089541) (lf 14361845776) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 1080981568782991388) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 1130493676355878932) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194347) (lf 891813893100847160) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 117659287257123) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987297813) (lf 131954818023464) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 134152231018612) (lf 16174948553) (lf 16174948553)) (lf 135805928259798)) (node (node (lf 2080563219) (lf 138552827412515) (lf 2080563219) (lf 2080563219)) (node (lf 466997) (lf 1135030263077634094) (lf 466997) (lf 466997)) (node (lf 1810589) (lf 6051198665889813790732) (lf 1810589) (lf 1810589)) (lf 3457297)) (node (node (lf 1026919682631049378) (lf 123157516566544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 14362935422) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1062946279015677972) (lf 16040927463) (lf 16040927463)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 918820090991370268) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 123156979630110) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1130534358420930582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792527921232) (lf 8560226100085774745656) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 112711552966797) (lf 864790095440904244) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 900818893063749676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 1130533262130511942) (lf 16443285653) (lf 16443285653)) (lf 1024123)) (node (node (lf 466967) (lf 85763920461840) (lf 466967) (lf 466967)) (node (lf 1548467) (lf 8855355988668131672116) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 828759097855115276) (lf 843843) (lf 843843)) (lf 3195173)) (node (node (lf 1035927981531652258) (lf 112158642372624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581245) (lf 138553499238524) (lf 1581245) (lf 1581245)) (node (lf 1080992019110461640) (lf 8781478923887937257494) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342691))) (node (node (node (lf 4765048839) (lf 13423370270) (lf 4765048839) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 112163608428574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1130534359360454692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132506789224625)) (node (node (lf 11745222791) (lf 100064014393398) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 963882481986666540) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1108016360619688046) (lf 778333) (lf 778333)) (lf 16980517089)) (node (node (lf 10478164998020038606860) (lf 112155286552592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 1135017069474971702) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 7305649321597894688782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 10920940896786378440712) (lf 109961632006172) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11953940561512599404548) (lf 738675560167014408) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129722662989) (lf 1098975077108449316) (lf 62129722662989) (lf 62129722662989)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 94568939094032) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 963870386284838940) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430036103) (lf 1130493675819008012) (lf 14430036103) (lf 14430036103)) (node (lf 9298240007368016167084) (lf 9002947946860493013028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13422895238) (lf 15033720872) (lf 13422895238) (lf 13422895238)) (node (lf 12148170899) (lf 109962840096808) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 138001058758712) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 139104664461493)) (node (node (lf 29139004465171) (lf 138551888470140) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1080973873409556526) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 936845488643768328) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 1466531) (lf 918829986595848208) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 8855355995265201438784) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 6789077440436839301140) (lf 16443547813) (lf 16443547813)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 131952334995472) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1134992876461064220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 138000521658388) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175194287) (lf 1071957878195994680) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217707533) (lf 810743601377476654) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593222676) (lf 123158993141800) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353741) (lf 1130511270958104632) (lf 132506252353741) (lf 132506252353741)) (lf 135805122822326)) (node (node (lf 118209782145171) (lf 131956429054064) (lf 118209782145171) (lf 118209782145171)) (node (lf 466985) (lf 900825490670485556) (lf 466985) (lf 466985)) (node (lf 1826911) (lf 792723703766220812) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 1368103) (lf 918839882200645648) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 131954818138224) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 792723704437309462) (lf 16577847527) (lf 16577847527)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 123155771842588) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510375) (lf 117659824193566) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 138000521789476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192074449) (lf 8781713129760258621496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 918828892453707914) (lf 123157383241780) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 9297969755648862617644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154513055892) (lf 1130537660848177232) (lf 134154513055892) (lf 134154513055892)) (lf 2056427)) (node (node (lf 466953) (lf 918820090991050768) (lf 466953) (lf 466953)) (node (lf 1564851) (lf 1080981570393604148) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 7674674273965792755724) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 31338833174565) (lf 14362329104) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581233) (lf 138552827428988) (lf 1581233) (lf 1581233)) (node (lf 131957033582792) (lf 7231871364596804927524) (lf 131957033582792) (lf 131957033582792)) (lf 3309929))) (node (node (node (lf 13355786375) (lf 14361845790) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 138551887888414) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415751) (lf 96768164585510) (lf 14027415751) (lf 14027415751)) (lf 7852679219)) (node (node (lf 44531361898505) (lf 918839882200670272) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107859607) (lf 123159665016876) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 792711608869699592) (lf 778315) (lf 778315)) (lf 16913400032)) (node (node (lf 10551960982613777399830) (lf 138546786844688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 8855355989767643299894) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 9002749776382260445198) (lf 7047258181) (lf 7047258181)) (lf 3326259)) (node (node (lf 3020251147) (lf 117658213482524) (lf 3020251147) (lf 3020251147)) (node (lf 15369576645) (lf 96767426232328) (lf 15369576645) (lf 15369576645)) (node (lf 68726792429645) (lf 7674674287159932289060) (lf 68726792429645) (lf 68726792429645)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 13422059536) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 117661167222812) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 1130504670935449612) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007367613317292) (lf 9003083054849314373668) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9597722763) (lf 10939777064) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 109963242799144) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418129) (lf 114361021718608) (lf 62127843418129) (lf 62127843418129)) (lf 2023543)) (node (node (lf 10537312403) (lf 117661435002947) (lf 10537312403) (lf 10537312403)) (node (lf 4362543159) (lf 1008918478394589230) (lf 4362543159) (lf 4362543159)) (node (lf 6241755165) (lf 7674728314962298044424) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 29140078338053) (lf 109963242799120) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309039) (lf 1080969472141819968) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 6789140490831622602772) (lf 7047274567) (lf 7047274567)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 89620666892316) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 15032713246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1062934734143586324) (lf 15772262603) (lf 15772262603)) (node (lf 1974385) (lf 1107999869354557520) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 117659422449710) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322573477) (lf 138552827412520) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522279351784587282) (lf 1062950677531951160) (lf 1522279351784587282) (lf 1522279351784587282)) (lf 7986815033)) (node (node (lf 117659959222418) (lf 138553499082876) (lf 117659959222418) (lf 117659959222418)) (node (lf 12416630964) (lf 918844287226576948) (lf 12416630964) (lf 12416630964)) (node (lf 1827031) (lf 7674584201973245181964) (lf 1827031) (lf 1827031)) (lf 3490077)) (node (node (lf 88859811120685952419553314) (lf 112163608428560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223011896) (lf 1135024767532761164) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781927) (lf 8560027923010472411158) (lf 16577781927) (lf 16577781927)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 10939072542) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155279) (lf 109963377033246) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939107644646129676) (lf 1130512369127571492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507191877809) (lf 9076861042636729712710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 17043571204107) (lf 98964502765620) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508519) (lf 7527136367765052981292) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 1130534363923857512) (lf 122609976533143) (lf 122609976533143)) (lf 14020088513050675216444)) (node (node (lf 253979) (lf 85770362912784) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 9298239976024551850036) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 9076861010750892507148) (lf 1990887) (lf 1990887)) (lf 3375401)) (node (node (lf 57728185999399) (lf 1135039055815114768) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 137997836312584) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 9002758795676143108132) (lf 16040960235) (lf 16040960235)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 131952334995486) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607919) (lf 1080976068271767582) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040730823) (lf 1130512369261789222) (lf 16040730823) (lf 16040730823)) (lf 16577880275)) (node (node (lf 1225023080250851336) (lf 123158188548160) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968418983) (lf 1080987067414872108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 6789068426640514777096) (lf 1810643) (lf 1810643)) (lf 16107962560)) (node (node (lf 1835164) (lf 14361624592) (lf 1835164) (lf 1835164)) (node (lf 8389107741) (lf 117659959017526) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 936845489046421518) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 11611234443) (lf 963864888726618140) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 1130512367248523272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873069) (lf 9076626836764408348708) (lf 132507057873069) (lf 132507057873069)) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 112161125400592) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 109961632792604) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 138000521609230) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 7674674288259443916838) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624500363) (lf 864785697394393132) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 109964048203816) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 129754184507500) (lf 14027432137) (lf 14027432137)) (lf 8523800631)) (node (node (lf 12147990677) (lf 15034138787) (lf 12147990677) (lf 12147990677)) (node (lf 4362543157) (lf 1080981569990950958) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 9076861008551869251592) (lf 16980386013) (lf 16980386013)) (lf 3244303)) (node (node (lf 88255274414894044026257412) (lf 98964502642704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 112163608838220) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 8560027921910960783380) (lf 7449927719) (lf 7449927719)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 864780749122306076) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 123156845395998) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 96767426347030) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 1108016362028974190) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835723) (lf 1080959579020197934) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 15033417768) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1130537659237564472) (lf 16309215443) (lf 16309215443)) (lf 958521)) (node (node (lf 3825393685) (lf 131952335110256) (lf 3825393685) (lf 3825393685)) (node (lf 499755) (lf 1135017069340753972) (lf 499755) (lf 499755)) (node (lf 843877) (lf 9002749775282748817420) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 100617059360903) (lf 13422805008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 9298239989218691383372) (lf 1581247) (lf 1581247)) (node (lf 7584161893) (lf 9076536757075279380502) (lf 7584161893) (lf 7584161893)) (lf 3195235))) (node (node (node (lf 2617368583) (lf 100066497314846) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 1080963973643681822) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 1130531060825522212) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177937) (lf 9076870070726705397868) (lf 16175177937) (lf 16175177937))) (node (node (lf 25840603750407) (lf 117659959320630) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633159703) (lf 123158725492780) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1099008061853302892) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9335178535360133824700)) (node (node (lf 1286173) (lf 98959536406544) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 918844287360794678) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 6125057700878335901710) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 57727112224777) (lf 774704900767727644) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 698139315229851656) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 891809494249029668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457393))) (node (node (node (lf 1140924423) (lf 10939777054) (lf 1140924423) (lf 1140924423)) (node (lf 131953275027628) (lf 14362329118) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040681671) (lf 1062940781927301158) (lf 16040681671) (lf 16040681671)) (lf 8389566579)) (node (node (lf 5570207763) (lf 105561572532288) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322647) (lf 900818893197967406) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827027) (lf 792723703497785352) (lf 1827027) (lf 1827027)) (lf 3227907)) (node (node (lf 15033958556) (lf 810742494416699408) (lf 15033958556) (lf 15033958556)) (node (lf 16980123837) (lf 1080963974583681078) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 7674674275065304383502) (lf 15906709733) (lf 15906709733)) (lf 3391803)) (node (node (lf 8633859947400709554314) (lf 900815593455075356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468229558381068294) (lf 1062934733338279944) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057823949) (lf 9076680879959936892964) (lf 132507057823949) (lf 132507057823949)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26602281690132086406443ff9c02016c1e9807d03aa374c6f0818b0b5a07247b4823d1c1a174c2ce83ff0f4a1f663dd87d90c4a18dc2e485cf0b0610a27c8c3cf02f93e3e32c85ab1f1b15fc2e44f8b882a171a7c3c2f103953e0e2bf8f778cb2172226bce091eee3e0c6e9805909ae1c443f587971f1610547c38df89f1716ac7c38df91f13160c2e64f8787a23e1226bc5ab07b6316c62c8085028a052c013802f1e8e36d46ce8df9082a160c1fb84130972131422d84d70a213e1601783e89f0716ac7b7c14f1ede37ba7c0c1fd06c53dde7bb8e089eff19942e44f7d830616940dd4f7b8b5a3bba7bcc18b03953dde0a78def1eee374c2d68f6e9eef3dcc7bacf6d029e37bc1798f5b1bc13dce70085a50306016c70887130f4a1eec3a981bb05a60b7c0a58db51d8e36727b8c7a51eb206e27b7ceef1edb05146da4f6b829e37ba389c3d30e253da612a8eec9ecf12e42724f6585a60ce27b1c3c91ec30bcc19c4227844e08641b14f5f829636727aecec10f413d6e1e483389eb31eec3a9455d8b5e1fec2ae86349eaf3bec3e44f5587a215e41f444e38f0a1e9c78a43fd87a60ff2270c4e109fe138a7a9c4b909bd3d4633a858d0acd3d3e02281691e3d3d3616f82d09e970f240ba4f498d821aec6f782c31c1d3d1e01680291a6d1c4e2d0840086171eec389430986120d3c1854f458b021732069c18101a50b460c182d09e8701bc04647518ea21c7e3f1871e9e830034004813285a3166403181ba859b0b441a382cc9e7f14dc20184da9d7f01ec75f413b807a021c00980cc826f04ec00a81369e7b062402381a49e7710d424546178206048a309c6170a9a184a79cc4ab0a3a11b279bc6c70a2a02bc27485f304261fd43b2c7e10ec93cd62488489013a03a2799c5910359130e26185109e63025c0644f2f8cea163434a4f2d820604d2795c54b1e53153431a4e479c8e392c31c8e489cfb09343648e7c8fa31e143e8479f8fd21e7c78a419b830200cc105819a9e4f19d43fd4f25823e0b2a791c09701d11abe04b80cc8d571b2c37945578d56155c3574459874a11623bdc7e70ef53c8635486a70602137278fc09701953c760ae815901950ace159812283ef06340fb8024980b1acc6024f1b80b63c1a78cc0170acd3c5e2d28f1587a60ffa12cc2590c693c4e14683629e23062c2d985669e1f1d343874f0d8a6a122a785c5b300da07223a3c0850e8e1fac3884f098e9a1f223d7cefb0f5d3c1e1e983ff1e0b02143cf87e90e1d3c0e0fa8266987332fc1508c388cef159c36686770a213c062d385c88fcb0c741968b5a8e0f1c1c3f24eff86d61b5277ec3d107cd0fee1e983fa9df71fa43cf4ef989fa143c2334ef78302066a36ac6c70da93bd603580888da71b1c3694ef387a215bc1f340d3854215c401b819c813707d404d80e8819f033c00580d29dd7148c1f584669dc7055c1cc812b02dd36161c88ee29b071a34344856689d30dd42f986d888b307d4139826c88a7114c27484588fbb14542f487dc8dfb0624020858f058206aa048c0910012023a37dc0070dfa1bea6c0c5bd1b0216e436086bb1b0a360c26c8eea9de315c40cd4eef83160bbc0e54eed831616b40e44eeb86021ab2774c09b04ba03a2773c17d0a4205d2772c29506c53b8677080e89dc70dac1d94e599cb2391c35a8e4c9cb31b0435c8e589dc3006c09a4edf820604e26c0c6b90d6a360276ec3cf0a7a05f21e2c3c506c53b6e1ec8189009e00923e9c4b90a211356291851088eb1fa43e9446f88de11d426a85109db3164402783f68f371eec3cd4ed78266006c0744ebd8fd61d1a356c6750d591d2e14d83348e0b1c143a540a182ba0282127c251049e0d8a39dcebd0e753b562d885b904d13b4e28e84350942119a767c4791d9d3b4630c826c9d9f11dc1364ecd879a3702765c5b7039507360c581cc9d9304140994ec7820604ca762c11d022e0092761c52309953b063f587969d7f16e40e547638fe21d8a75ec7fd0fd93aee3cd87bb0e913ae6294846a9d6f0dec75047338eea1f9c3994eb58f2e1fac3e54eb38d0a0dc436b4eb18bae183a757c7df0c853ab60fa82688ba3152c35445cf8b9e152c2e84eab8e461fda754c0a30bc23a823fdc5af0d511f7e3fd87fd0fb51c2638487de9d230dcc7484ea79cda1fb274ec36f1d393a96186835704e13a8e0c6818f06c53a860fa82369d3f1b2c1c4860b0dbd3a0e3638e829d3b1b1c28c86850dad3a6e384872701e91cc63c487298fe21cc21d7ce85075d1c2e38587289d330dac1b38ae28ee71fc43b9481d87ba0f7c2884819903a20640124e9785623a2a74ac10d0cfa1332749c5eb04253a4628c85eb0db13a3e1468e8a9d1b0dac1b48a1c9d1707d41c083629d13055428c81649d0f1b1c1908685075e1b54742c7ef0f113a0e28c86d69d031d143a6c7e90e9939fe733833c8f23201c1d7870d8e1a1e4273ec6e510061da63f087689cf70e9437847678ffa1d9a73cc103004939de25c84cc8fbb190c36c87dd0fdf1fc43f74e7582ae0e4c1d981711ce71e1c738c7fd0e7539be40287438f7a1d0a736c7fd0ff539ae05182369cd30e041194e678ff61ff43c3473786d205541d980ab0f1e059c391c70b0e6d0ede0aa80ab02ce03d41dac7310fe21c8a19ec3b7067a0ed2732c315071e0ed2731c43b0911) (q (ReplayFast.packedGroup 6 0x104e1ed84128533063c14c41a58312069236fc6cb0dbd3a0e1bb8e8287ef0f641fb430180ee0c02704c5b51c113dee03b8f7a9eff01cc7bf4ed987b23b6274fc5291d3d3d5e03080671abd367622f83f68d5b0d5c1a88304811f00942ac81c880ff023c6ce806b010e01fc7ab86ad011e16f402184269c1f01ac70780869c2312e426d4e0f801a04d26f7c71b0f2915062a086248d5b367403f86c10d6a1aec6f78e111c1e136626c83498b6a0bcc356423b80da062c12981c8846b08d41a4823a9eb718bc3354f578122023a7a4c09301c53c2e01c83e89bc305a4091801b019136d62eb860c9b3b36d46f081411b3937866f0807f0d823d247318dee9e1301b40434e8f8b123d6a130c283050a097e1d38e8e839701b40c58f0b0b66097c13081ca9dbf010c0434ecb80da1e5a3aac7850ea9398e1e5833a8397072c173836287cf00d405783e69c1b0f340be4dd3886a11a2353c5af0d4d340e78485c298b7175c731430183160c047654c599eae170a200c6fb0f410f0628384e4811f340c03f808f03c237bc6f08c5918b607646e9840100f616e46fc83c11ebe36d409e82bd1b39380621a84889bf3062c0e581c905ce093a3cbc18b1f0d023e200808f1f7a340a1f4c3d10ade0fa2200cd0300fe38041e9859700b610043d087eb0f2e1aec707814b1b3a01fc2638f851bf135a639883ac811f023c681807f0d6a1aec7088e0f0cea3f246e9859900b205146da82f30d5a1fec2da8e0d1c023dc46b480711dbd3f262db82f10d59130e26284c29f0b15bc7c241bb830606ea7b8c1830a86091c7b84fc781d602127e2c5971e293ef603f81451b6a136435a8e109ebf062c7de4edf9dbe3d7a7e1c0e500493afe0c583011d7d3f061618fbf879a0cea7dec2ef1d7d3e1e2db8f869f73176428847d18e2a1f442e14f6d8eaa15243c287c6890b12142884e0987b601e426c84128fb3148c26647d58ca2172a280c15f09230eac0ba448d891a1404248471b8fd21c6a3bec7e30fa911b63fe877d06890ace291846c80ff01fc159806f1a0601e47b6475387920a12269c5ab1f150ace03f80531c1238041e984d3056601b40348dd31ad216946f084010f4a1eec3a9818307920ce416981bd047a091c3ec82829f6b10fc3a742b39c120acc03f4e0b87020b3a159c4d31c1638046e985a503060f4c0298de107920ce416984010f4a1eec3a981bd047a0aca7d8c6750d4d382e68180771ed934de7d8854289a7023c6f7806b028e36d2047cdef029e340a03fce0900fe340c7dc807f1a06382470083d31f6a023c0438423004e00f46fc8d371f7a3dec6e980670b4a10046f087a10fd61e5c26983e507d2383c21f844d0ad2382c32e85c90aaa1b743064fbd80fe340c043803f1b3a05046da4fb59f6a37ba7ddc18b1d7d3ee620e809089a7009c0218f551bf1133e26784f709a51c4e04987129f6f0dec1184fb5829a36747d9c03f010d1c4e3898fb181c63ebe38f87a29f5b19947d5c5811f5316a42e44f9d8a0e140426d42198f2e1fac03382189f2f00f40434f898b4a019c2714f75807a02221ffc4231f1101fe704807f07fd15162a2853f05aa06ea7b5c50709b53d6e1ec80491f390af615e833a9e8f10d424747d98ca238323a7c16901950ace332828280ff020c03f87d91c023dd47088f6b1ba60acc69b8f4701d637846b481451b6a3d6c3a787eb0f2e053c0a58def1b3a0f247cd833b1bf20b0c7cb4f5b8b46060c0dc8f5b03753e9e33285ce8567316c62c8de11f4e053c0a58def1b3a0f2402281690206026419c833b05660bac15e83629f4f36d409e81431b3a37bc7d2c1691e953e8e0b481749ed71f6470085ab1f463bbc7b54fa39b6a062c3ec8e010b56316c62c8de11dda072c09e81431b3a37bc1e482e706760af41274f7f84a63bb27bbc5590ab600923eccf7f0fb215fc2d68f771bc11f6670587d91efd3d6e169823d1dad3d667ac87a48fb33dd470885a100b60fe403e85ad1bc23bb47b4823d1eb638343d285d30fb13e862bf8f769f3f0f6c2bf8049082a3e7623183f69f17160c7c54f7f9ba6378402c814f1bde0f247bf83389f2b14dc2884f7f8b4a135e1e982d31efa135c3aa4f6f87a20fa27adcf691c1a150e2ce8f1487ff38241ff85691bc2150c2d58f9b0b9237e432e85751c15150e7bf85431ede374c6f081d51bde3d6c70044e389c61d527adce1100b2151429f87130f4a1eec3a98f5b0cca3e527adc2d31eb53e6616183369eff37842b485a91efd3dbe2d68f6e9f27016c3894f738dba1bc22a1c5431f1e3dca7bbc65d0b910bf617b82fd06c53dce7b98f830a87382c2ba8df91f36150c7004f738b5a16a47b98dd28a87016c70585731c1e150c042814f028a052c0138f471bde36d46ce81690586185a2a1c5430a7e1c5426bc7850f4e10021ffce0909ae0ffc2bf8f930b563dda7c9c3ff1f263844700805b0b423e0c2d68dd303aa37bc6f0865d0e261e943dd87531eb6060c1698f95837a08f41e482828f7f1fac3df85489f2715fc2d48f7687ff0ffc2d58f991c223e542e485811f253e667cc8dd303aa37bc6f081451ec636d27ccc5ab03163e640e54f9b8b5610547c44f9985e23daa7cbcf551c1d3e563328de087ff382c1ff8def1bc23d6c0a2814b1b6a367417983c91c220cec1618f938d66383a10cc7a11e2d) (ReplayFast.packedGroup 6 0x1fc69c85a51f0a1e843d38ec10eaa364c0768d990272362c01f8087002640647c287a11d8209840b4874f019210fc11483e30aea36e47d281471be509866078c0d1a56051c1308d309b1719942d28f850f423b043d3875501da04e46cd8d8b028e05046cb8c27184a09861e4833904c20cea6cdc0ed1f0a1e847608ef08273017c0358f7d201e003401381391eaa0b4c69f81bd0b02091c80e8d3c9b3334cc7be8db1028e37ac7d28d989b2734e403f8f850f461ec42de807d2036404c707849b087e402c01e8f971b26004c3a74d938122108c20e87e31d22132a69cc091083a01f403f8d391bda0f246c980ed1a6a3df47d28d9b1b65364e2de8dbc9a731afc35c8e051f5a381a1a4c091069234e46ea83f90d6a1aec7b184271bb2375c1e484c71ec2364c0a08dac9a73024403f8f850f4e1d541fc807d084e010c8078da11b6e051c6f883c91b7a03b40a08d391f4a367a6d0c5a500c21ad435d8dd107920ce419d82d3051a06f411e824704f60e046dd81411b420b0c8088e169b4336841678fe91b4536ee6dd8dbe9ba31aec36083f91bee3fd46fa434980fe02441a48dd51ba201bc20b8fca8693017c0c1809100fe0d24701806f082e3e5c0438dfb1a72401c013803f0126111c6db90051b3d0d2603f809106921aec35a8ff31ffa3fdc7034ffd87920ce4169859900be01bc20b8f97010e00fc8008ffd0f2a1e643a687b1037a407c11e8247202234f26a0c06f010d0d2635a805f030601ac7be900f0692003409c8ff305e6400c6a04f639ec63752810ce030d8237b27f9cdf70d821aec7f98dec9f6316d47d84fd39fa612727b1c6c11b990d260928f63082e37ec36086b50d760d246f54f639c061b0435a8ded1ec6381a770cdcf1f4a34826e7c0351dc11ebe7be900f1a42009c223821907c9126e7c287af093534b66e88dcf00c2383c6d683fd0f461ec480f8d2d028e05046e68fa51b25407e0769012a01734ac0a38dbd079234c26c5cd8b00720f9421f8445027608a46dc4ef1a0163bc280ec6511e013bc66958ef11b15406e04884230b7a01f47078db1028e37ac1e48dbca03319442465017886a119280ac12b0379404e223849aa0230f2c32a8282a01f01ac0434dbd92ee26c40f4875b0f160cf26cdc1411b3536ee6dd8fe91b793f2e7cb8d2d01da3f2a806c15f02fd3f2e6e78d2d1f963f52805c1411a4d3ff67858ffca0130b0c2645007a00e34e2801c3d101263c8401a90030f29401e01a83d10126401a802c3d101fa1be48025007888e400c802c79507c9400e37c80fb026940066d88d99828236627ffc1471b6d3ff67908d269ff7146c2654ff98d763fd46b74ff79c0a3fd67f4848c9bfb18f46f28de91fd2379a1a4cdb11bfe0d246fe4c599e2a18f462c4ff38b6a3fc67d88df49fdf3bec7c24fed886a3baa6f7c0e31bde0f927f5c11902153c8601a8f209fd319d43534fe794d204ac5b04fe58282365238ec71d01c5001e00380e29fc7010c2c183f69fc30b5479b4fdf8c9a171a7eec06d011536766ce8dda800f1c7c0034fdb8996141c2334fd9886a119a7ebc06d0ff93f5601a8f2109363f4e3d887989c2716246e94df79c2637dc35a8df0887310e40504ea5874e3a927e8c4471df93f3e0768d2e9f9b1be43ca4fcb9a5a111c6e74fc99d6a3d427decf510ade00e43e58f879d823dba7b8ce7102dd3d6621e848e9ea315bc2e144138b62104a79bcf851eb23cca790c4471de53bc60188ee1888e0f9276bcde11f093ace2c483f69d2700c437d4e138d721b047094e9189fe141c245475181c61d440dc4de18f4e1d540dc4d9d9bc6075c6e547fd84aa1fc62d981c88fc713d43f147eb8a6a3cea3f4c5b908251f9e2d584128fc713e424547e18b6e3c823eec6c70fb90ede1b983b68faf01146f043e787a20f9a3eac59d1ee11f1e1ba8f368f8b01c476b47c380e23b823e0c3751d251ef61ec8d9c8f7701a404347b98b4e1f522a2c0630a891ede1ec8f5084b3195412c47b583023bc2274c6c709d105960aa816482db055c0b6417182ae05c236dc6c70db5067e0c0819e833b06040ce416782aa059a0b0c15502c1058e0aa816287c70f441f143e587a20f920b7c15702dd06f60c181bc836b060c0da41b9830606e20dbc183036d1b8636486e08dc71b2437147ad8d8e3a423c9c6c71d651b5e36386d68db31b1c36c46e58d921b9239cc7930e711e163de87ac8dff1e1437f47038f0a1c0a38ac7850e291c063dd87008f4b1eec3d247ab8fc21eaa3aec7e10eb91c9e3f087268eeb1f9c3ba475b8fce1d6a3b7c7f10edd1d7e3f8875e8f531fc43d4477f8ffa1dfa3bbc7fd0eed12de3eb84b68f631f8c3d841f38fd607ca38cc7eb0e311be63f486f88a931f1c2a447b38f8a15223c1c7c30a911e063e0854889e71ee4279477f8f6a13ca3b7c7b709e512de3d984b6868b1e0c1a2476d8f020d123afc77f06890a2e3b6828a8dff1dbc14541f38ebe07ca003c6ff000d1be637c80068e031c0400347038e06001a2a1c0610a853df60358f969e67019c7be457783123cca0cdc57703353e160338f1681a707740694eef80ee3bba774c0731dd1042e0ad810a8cf71b3433d41ff831a07fa0e4c18b0391071e0c581c682d705640b541ad831206b20d5c1890355069e0c481a6835306240d441c5831607122efc6cf0bbd))) (q (ReplayFast.packedGroup 6 0x1e8415f8719034a048c100815f0169093e1108df90a9606ac0d482b1042e093c1b182e90389088611082bb034935c620a83f69adf16e40e44d6d835606a415d821706c5153601b8d1f0a9a38540ef81d103b639747118e3b1ca23dec6e480371a3e04f46b5cfa51b55153601b8d1f1ada39442a68e2303b235aa6b6c0371a3e07846b5ce3b1cba088c6ac454d99c6338471d822b8456088c0d48f3d0a9615341588df9049e004c0e381ff05d20d8a38bc13d1b5508ae15d822a81731be438b80b89acf10fc78a8f5d1df9359677e8eb50b85358e7f78e22807300e4150819c9abf163c0d54d5b87023a826acc585035134fe25c8f949a7b148c6e94d31807615f47b782a10f471e74382819c806f00dc71d47998542394238fc4c71cc108ae11581a48e27169c7ef449b8b5a1614071cf79039206ac12f81a880cb16440d54037806e388c7eb8e5f00da01946c487131cae01842a187a10f463b0438f87991aae024c24d8e5b01da038c11e8eed1cba3c8472a80431e11126e01b8e2300da34c472a849b1b561e646ab803100ca36247eb8e5f0e26395c2a187a11d820fa47b78e5d0ad216b421286670b9534c6021842101151e660328d89006e388c7eb8e5f0e26395c2a187a11d8201b424d8dab007a022c3cc8425084239747858e548f3300dc71180651fae1c4c24647538b2206a2389c0371c4601b43898f971aad1c4e389841b01211c4e01b8e231fae397c24d8dab00ca362472d80ed0122105c20e8e551cba3c2c223863d1fa50f963cc84de806f126c6d580371cba1c4c0358d311caa00e40488425083a396c72b8f850f423b047b783e50ad215f42238e151aae010411181a88e27372424d81411b5500de24d8dab006e074c70a8041201e05046e4440181fa024c01883d308020d2201bc71300ca362424d8dab006e385437e80d38d76398201bc59900be00dc2b88d3301a61ed472882010ea61f243a681b9047a34d61e4827a8ea7170c31b87529a6716643a28ebd0e9a1f2c0dc85c3047a18dc36082831a5b0f2c7284d27833a3852690c0410349126e01f849b201e372224dc03f00ca3c247118d211cae01bc0448417083a106c24d8e5c9a4300fc7848e2300ca362402e85a51a420f241a487a70eaa3d940328d89037a08f412382830caa397a690c1471ca108ee20e808a80cb01a46968069010e019471180911a42009c0208e150afa074c6998e5c843308647b740659a4e394404880691efe08ec1298e5d0b2616e40e28c0d1cae0bbc6ab8dc900ca3c543d083c91d820a0c79084a71cb5349e6908d271c2a01a41fe4d2783ba073c72e8f7f1c4534860348d271b56348472e8f7f1c4634c472a80390f76010470a857d012234ce20e8f6f0432395a698c0430846022a690c0690d8239446908d2d9dbe3952690cd271b5630346ab80311a4215bc78587bb1f7a1e7402086370e0a385477b83cb04020a12695c0691dbd349e0348fb29a43164c2cc823b1c45303e12980e8981b01a47cb449b9cb6395424d8d89010e00f46ab82b301da1fc622389748e271b04728454180763dba24dc1d31c2a0ff6020808687c716640ec81b88397098c3f841399f923c82001c0910272000c1f18d6700da072c6ad8087007e05046ac41cb883a072c6b543e3800604e4036807f010e009c021803d1aca34842238d610ffa35b42ce83c387ca1e5477d83fa8693019478a41cb9ebe3602001c13900da024403f8349083a16b421181c9047a3e5c00180ed1f9e021c69a8d330936009c2ce85430f421e8c760877d07ca3dbc24b8540800704e41a480910846357c1f18d3d00da16b40e4823d1f2e34b403087131a56303460783fd0f421e8c760871f01c605040018d271eaa34fc0a38d310586072c1e1833a8e270184049871301c534b60308d2d0e273ebc1fe43e39abe01fc09c834900da3e5c2d681c9047a02442118f7b06021c4c79683e31a62053469343e380c20f8a389c0611a661c4c6ff4d5f82720d24048841d00da12347b48dde9a7b02441a4841d09190f8e0498035088e37ba1a4c3e3069204e21f1c3e307f204e403687fd091934e614682c69a5b36c4699805d1e911ebe0fe856689ff13fc3ccc507091d0f8e09c83e306930d246f1474f875605f21f1c13900da3ecc1f183c91f2e05d4773816b07060cea1f1c139204237dc2dc8ebf0e9e1b0435d83e28e9f3ffc6f8449d8a0a143c245449b80da1ff47cb8d3c87c73fc46fb43498d821ad46ed8ecb1bd104e609c8d610272372c048879908460d2403f8f850f423b0409c849d1bba36bc24d8fcf0282051c01e8f971b2a376c009801502d21d3c091843f0586379c2bc83e289370d2409c807f012212746d78799084637747c287a11d82373c697803d1f2e004c7f28fb509351e6609c83491bc60fe435a86bb1bd23fd46f3449d9f0a1e840c1806107a601ac7be8d2f01263cb409a8d9501f63a4a1a4c07f012204e46ef841d00de105c7cb8fcf1bc637746978f21088e1e643d886b50d7637f424e42618b4e15fc32485c88273024409c8d5f0692359c7ab80910692359c2d2807f04c2358c69684231aca1ebc6ad8f150f423b040a08ee11ab134b66b586b51ff235c21a4c41d1ad61ad435d8d711f6235ba130c6c10d7e1ae46b58d6f1f5a35c209cc09100fe0d2420e84231a5a0d240488423083a) (q (ReplayFast.packedGroup 6 0x1c447608d8105f6085c70a8f6f058a15e473042fb806e347c6c4805501a63954017817f010a1c3c3a687111d82360404c8e230c2e37242a28f6e82ff362401b8d1f01de396c29e80371a3e362471d80eb1aae36040b480371a3e053c696817e81a73604026810301a509162b8802d0b320154388870f1d7a1d343da819d07c606ec144836d047e0914174c46d0ec2084a081cd810132388c01b8d1f03a207540ec8e151ca236c472e40d385d2355c6c480371a3e040c72e8dbb1cb603bc069410385d2355c6c080991c4600dc68f8d8900aa0bec06980ef1c76396c0b4845f019e08041118e15005a34cc3da40d381a60ba46ab8d81009a00dc68f8d8900aa02140a2814f005a372472881031c290bee38f8d8081a70bec0698e5c85f71c3c77d82e91aae360402680991c4602d46718ce10b063e1472b8d7108b6120c26140d381a63602174cd8105d2034c72e42e99b1200dc68f80eb0052360402680991c460ba472b85a51e3607441dc8e1485d3160c6c0804d1ae210d46c08583009a13146b880b5014611dc23442e7808e06a213ec74b033908ae7c28e56844f161480e8e3a8443012c6d842178afa1502071c591009e038a0ffc04b0b1e0b140d54099813238ea0e6c0851f0e1c420a1c5710fa1026605a85b3006e347c6718ce104aa02640e481c7002600240a186511cba07840ef8e511c2a0ba4173822106c6085c2ee81fe828702d412a85b31e5202d412a85b3039200240e380371a3e338c67081431cba07840ef8e511c2a0ba41738d6c82873c0405a4099816a09546c481431cba194404c87111d7a3c0405a8651006e347c2b485850b023854730802d1dee067415182011ca20f2c13e41439b120f9c04cc0b504aa16cc01b8d1f00aa338c6708df91aae050c70a802d010a03bc72d86571bb2372403b8eef039a394417d82f50292089c6d5828101320f120a1c0b504aa16cc01b8d1f19c6338402381c9045601dc72881431b910f9e01b8d1f1b1201543878efb016a09542d981c900f63f1472b40b5816a374471d40b59cbe02d41f38e5d1bae38546b585710b2a170c31e8e5b006e347c02a805b1b1535ae6f58dc91ad6355c05a80371a3e1f3c1858df91b1201c46f780371a3e02d46b58d570f9e0c2c6fc8d890f92397c1f38e5d1bae38542b88ded1be6396a6e8c0371a3e397c05a83e71cba35ac6ab8dd71c2a15c46f68dd09bf300a402a8fc69bef05247284dd79bee37ac6e480371a3e375c0298def80b2388c01b8d1f0296053c6d58e5105de3b1a6ebc0371a3e35ac6ab8029016a02140788dd69bd700dc68f8def1c2a050c1278dea9bef37e46fb8e549bf31c4476080371a3e35ac6ab802907ce0fa472e4df787ce39742c8804f0d821aec7288e611beb0b040d54df39df6397c1f38e5d0b2a11e478a8e569bdf0f9c72e8e5f016a15c401b8d1f1ad6355c02b8dd71bdb00a42ca80f10c7a1f463e880849bd738ec7318e509ad735ac71d47a3808a05a430b829b0f463dba6ecc037028a347a38fc56d0e3d040e0b48103057e048a35ec6bd1cc1034e26380d298b3165462c4dd79c76374676e8e5a9b9f38542be8f6e87cf0f9c71d4dbf8afa3bf477b843f04021aba6dec79f0e8936ee2c1841f090936e61be816a8f7b00b478d448580921ef2240c481090936de0b48f309b6701140644db18b0a366615f81aa8b2715f477e42bd8b3e00a407582bc87cf3e9c2c98e151b320f9c72d4d99806e347c6b58d570052366405a8e5f01e202143888ec11b4636cc72a4da38afa3f421f3c5931c2a00dc68f8d6b1aae00a46cc80b51cbe107c20c8e551cae15f42ce8db70f3e1d143ca83e71ded164e01b8d1f1ad6355c0148d990b0a368c72a8db10b2616ac72b879f0f2a052c7aa814f1b563984728804b058606aa6d8c5851b62396c33385c89b6f397c2ce80371a3e35ac6ab8029016a3c6a6d8cda31caa00dc68f8d6b1aae02d424a897581e2111c15989749b4716146b58d57016a397c01b8d1f1b4636c472d80f112e636ce20a8e571b4316746d04db18cce36b620f85ca9b4735ac6ab80b5006e347c2c985ab1cae368472d841f1b3d368601480f11e35367e33385ce886f10dc2ef4d9b851a0c1a10cc5790431362e6c58e569b3300dc68f805900aa388c7bf8d889ad700dc68f8d991ca2052c6b54d99806e053c68f4d978b5610547a24d9380f637e22a1c59f00b203bc15ec247010a3c3c0dc40b59cbe02d471d85431cba002401b8d1f057a388c0e88e15009636066c08daa89c7138c0de4d8b88f236226c0c0370296347a15ec5ad006e347c6718ce11b0237240a1813d1ca236ac6fc83c90579360601b8d1f1ef615360a78e508a87002401b8d1f03b207840ef8e231ca238ec70a804b008e36ac6ab85431cae016c2a68dc905de071411e82531b12024c0758d368a9b00dc09e8d1e8a8700dc68f81e11ca207647118f5f093704f46e440b59cbe15346ab80371a3e02d472e83b91c2a07440ed8e231ca23dec0a28dc8877300dc68f8ce319c216140d581a90702093c6e4849b1c4607547288e3b042e0ee224dc07709350ee61278dc919c63384158836307720bac19c424f806e347c0a1813d1ca20afc6d540b5806e347c041802919c633840ec81e103be388c7288e3b1c2a093c00a807b00ee01cc72b8dc91b1204f404985431b56) (ReplayFast.packedGroup 6 0x12c5f78149829630b2028c4fd0a1e0f842358c13193e1134327834b06ba08dc028804100962fbc616819f0292322a0cfc19f185a0b044528ac8833f0f8444d405189fa143c1f0846b1826327c22685750c9e009c1a5835d046e31340cf8bef00a20bbc5f78c4d089a322c0ed8a8885df11342ba8efd0f3a1c140cd81d118de0bbc3a4c145187d067e626815913ea009c01f8c2d0222067c3cd87489bff260c4f980ad15b537f60218dfb807e132a6d6c4fd0a16132a452c159022227d244dc4fd0a161342410c41f09111e6e3cd8efc8c9f2084327484982ba03a2327c64f06960d7411b850f02b60d4c27e815d193e304c6518c4d1092082c23583d9004a062c1348c6f1136091c451c0e91839193e1a5835d046e143c0ad84fd02ba327c6098821189a082c424846908d60f64012818b18de156c2a9888303a6326c3278dac90933134105815b02ba228c224844d192e32441ec80250316154c63783f708422fbc0e888829043304c64f834b06ba08dc287815b02b213f40ae81891db600942358c91089a229442480ab104137de0ad815d035206242a880249be70e4c1d848a382b6057445188a50049226e0ad815d1136226401240e38b7201ec0714def8582069a2ffc0b302cd17d62fa85ff0acd37ae2c485870991176e36785db0a21376625c84ca9baf0b141374dd187b20f742324dcf8d161a3c2b3433f8b8a10242134215818605aa108c215067e08426e4ce6d1ce20e846b181710c32035424943c18a6e0f042494db189463d1a3e8c3730156059a1a8c3670fa109be2c781ac84d709bc1a8826a8d5b1ab413444f38e1a13ca6d5ce3104fe376a6c5c619035e0e941344d898b6e071a6c0c1ed0f8d042e260810a9ae301cc0e24d6d9f7612326b5c61f1ac70e8429886e49aaf38b436e8e30855f0db40c98325055d028621e80a09a6b028c1064d338b1606a22a6c10d0a9934b628a86d885df0bbc03b8ec69a4f0354768476b8e861daa155c3430555347e30f86e099c7069c4bac58f0b161b7a3e8c1ed04251ef62f985150db513a628a84e88f3f178436f47998e021eca2fbc6010bee159a3c2c3950dc51db630f86e48e97170471543af875e1b5a3a2c53107891cb674286d8889f0bac227471f8b1a0fda38cc293097a042a38bc1d11c351af611886578b1606aa30bc5c10c8d17761bb85190bc21b622bcc4b909b9153633e82ca8a8b06c41714541863638aa26bc0730049131675786e489370e7c1d08a4289070e8437184519cde05c21f3c11102c90f8e3f78792878b0e6c34f86e285f70bec228422b8456054217dc7ab0e690bae3c287f684ff163c0d3426587c2113a115c7290e5907e611881f90c19089e02581a48397049434b830682ff16140d341038e4e1d02069c585008206a205bc581043102d60388e78813315c401687110e1e3af43a687b5033a0f8c1b681ed0b3201641f180b7037500de04c80b5090e00da05bc289072e09343b4876c806f00dc68f81031c2a00b405a8099016e08ac06982270e8a3bdc0ce8201053605fc72d80f11aae38ec3eb825b1b5634d43cc417f845600dc68f81031c2a00b405b82270e8a3bdc10080b50132072c0bf4227844e395a069c0d31cad093e2d287bc845702d404c80371a3e040c70a85711cba38ec12d865105060f242a640d38206385405a809901a6388c2d280371a3e00b402c80b71e0d08662d3864d0b91072e05a86571c7505fe71d825b04fd040e05a80990206121c72b410382fe02d404c80d31c4600dc68f8ce319c2072c72e8585020636ac015822b049e09946e482fb05620b0415d8e61043206a41e28f551caa0f640fb836305d604ca1e2c0371a3e169402c83b98f3e1e5210cc0371a3e00ac02782191ca90bee0e58e5d0b0a06ac02780471aae395405a85a7016e00dc68f85c90c9e25d472d4265806e347c0818716849f08ac01b8d1f020636ac0e58e5d0b0a02d42d3809902fe06246718ce1001a06ac15882c10576126c011801b020e19ec2b385dd06c60994074422b806e347c0818df71b55040e0e58e5d016a05fc04c80d31c46012c6d881030b4a00dc68f8059016e135c7634227816a02640698d62839700dc68f81cb1ca205246d581ff0d79072e05a809901a6388c2d280371a3e016405b8fbf049e37240e58f3303720b4c11e87c4839702d404c80d31f12388a0bfc09900ea01c472b8dc90206093c7df4103816a02640698e231b9202dc7f08e50816f026405a80371a3e034c71181d1016e3852069c073039502de05a80371a3e07641138e5c813300dc68f80991c46360405b81d10206012c70a40b7816e00dc68f8d8900aa034c72a802f02fe0214387874d0132388c11581bb1c760b4c17d8e5d0ade0ee41e48334877302dc01b8d1f1b1201540698e55005e05fc04287111d7a360414d82bf1a4d0bee04c8e23006e347c6c4805501a63954017817f010a1c3c3a6822b03760b4c05b87111d7a36041108e15066e15f414d819c845700dc68f8d8900aa034c72a802f02fe02143888ec10a7e3dba05bce5105f600dc68f8d8900aa034c72a802f02fe02143878efb0e221c646c080991c46057c0b48d57012602dc2238e5b016a11dc11542fb806e347c6c4805501a63954017817f010a1c447608d8105f6012c6e742fb806e347c6c4805501a63954017817f010a)))) (q (q (ReplayFast.packedGroup 6 0x306420a804907b2096c61180e118c22f640a98bff005a03bc02a8c9f0a8e134c2cf8c7f010a150c1228cdb0286334a2cfc15b02ba062c03d80248a8f096c282850f092a122a269c25b01c2318424a850f0a0a074464f8c7f00f6134a20ac49509fa143c2328cc304b6308c0708c61013230641ae834b0a0a04b478e82010466002401e8bff01de015420a81d118fe134e3fe848e882b15f401d87471ded096e0708c610132306424a850f09fa057464f812d0402134c03a841501d2330c232823d04b6094c01d857d1e3a336c63f803d0b3e2ffc0e880590a7f381c77b44d3993e0384630849509a601a45ff807318fe07446628495193e134c0388c4502b23f847a58cb689a7143c282815d01d2096c24444158132306402483d9092a327c09680e118c2056c0ae807501d200943cd825b04a609d466d8c7f1f16334c0e9863d112508ee119812d8a1e056427e815d019e0324024846481c3026460c804702b2057464f82230191026624a80a301c2308c04c8c7f00e608ec0284099825a2ffc04c81d5196e327c09cc3c91cbd026604c812d17fe03c40708c23092a143c27e80a308d2056c0ae81391db61fc4661413980520164042870f1df601d478b8cc4813304b45ff802901e203845ec815318c204e466981df0ae2105463f80591bda0264042441581c2308c051815d00e6303c028423b84a601cc3fe8e808273038461180a3027231fc7bf807305dd04e6630813919860d74051834b047204b45ff81d1025a2ffc02c802901e2125428784fd014611a40ac80850e1e3bec72884151f0a331209cc12d17fe00a407880e11846368c64f879d1efe1c5463f805903a20212096c0e11846125428784fd014611a428280691d6a014412d825319b631fc24483db025a330c2698c610272334c11d812d0ae904e62cf863d03a604e2269c15b02ba38ea070c0e117fe035424a850f09fa028c234835d02b60d2c282815d09160f6c037812d1986111c29f890109a6009402082388a7f125428784fd014611a40708bff0a0a0354245812d1986111c076841d1faa334a269c4950a1e13f4051846901da056472842d18b021342096c06f0086395420b855307ed038606a84950a1e028c28280e1025a0bbc03d848a836b131c61b412d81c2035424a850f0a0a123c06a84950a1e141412a8d6f09150386014805501da024c63f8183036a311407081d51d7e074465b8c9f18c208842c28c37025a03f400383d10b46330a070cdf91e1e03820a1c65109a5038604980ed00aa31fc2a38cdb036a31140148df90e221c3c7608efb01c23e146628c9f02860b4429f8cd2828708f401482d305aa0b7c65b80370a7e334c7908cc30b4631840a186370ab9168e27e850b009e164415fcdf503560afc266453f8b6219447c585c9198615a47e841b598fe00a402a81b51bf21c443878ec11df63e14662853f0e9a06ec16986f88a7f14fc2cc85a319a6338470484151fa2330a37cc70f1df6056c7c28cc500f204ca2a3c2470b3e1d420dacc7f01aa125428785051d7e074464f8c610b0a4074247412d848e407466d40e183061c6c3a681b9036a03842a3812d0df1050e0e8859902853b4629881709d7f31fc0ec8cd29d6b057403480e89d2715ac0ec85c29d03143c2828d6f091139e628c83770db1398e73983b09adf01ec6b74e618ae2077c6f64e5f82b205d272ecc6f03b2326a72dc06f091530a629887451cde3b8a0bdc1590a7a05ea581c14117bd22960ac81768df7050461440a785de014c1ae834b02b214141a9850b1826229460e80eb01da2fbc64b806b00da01bc61f8c6f04ce324c26e81830b4a05dc05389e9015602b451e8a73046e117476940a787a6024c06d8f1514021e8409380a70df5296e6378c3f06a60d64645830305aa296c06d8b02914b01a403888a487ff1624021842107fd395e1ed84889cab056c0ae83d900860092728c9b7129a02cc4c14e3b831201040124e2386ba0d4c0ae80e9090e09a270bc50f0a0a09842444e158b5a17220bcc15902f1120e29884829c1f12840bb4e079d0206e26ebc04b1bad380e02d8f051f2534de17981329513175c78842ef85de326c54486c119152a261778c9b02b62a2409982f30d6a32aa544cc3f1a6e380c5448e0582b6056427e850b2012048a701cc3f05de326c0a08c2d098e1aec6534dfb8b120ffa69bcc3f114a00fc544c1411859229661f814517dd228e2b785711922013c626489b83c2077c6458d9918990ffe22e83f685df0144287815b09fa057417783ff004a0f6444d846707b2157c2bf84fd0a16196430686dd0991226e177879b113601421ffc2ef11462fbc1ff823b19250ffe4518bef18260624626803305de1e6c452879507fe32446d18f55192e329c2128f4487ff1e6c1ff48a583163fbc63748a398260624626818b18de0d2c1ae823102b20744441883b015620323cdc15b02ba3dda177c0510afe304c1ae834b033e2fbc3cd865b05de226c2aa86110462012c0a4489b8cb63e32177c65b0afe0bbc24f85ca85df0d741a985a70b5a16ac6518c6f04d2324c02c82ef1092307404982471a6d1e6e0288f830a1e14142d385ab0911067e0cf85748c9f155430a457589fa142c6fd42ef82ba03ac45140518c9e0144648819f809a30b4021814b17dd01466098c9f0c9e01441058c4d0082) (q (ReplayFast.packedGroup 6 0x22c2bf8fa91812050c60242d18cba13f42858dad099a050e28785051b2e173c13088208273013c02840e1807204e4045834902860384168414397e6050c5fd434981160144025834917e605345ef43498692053c659434983c2052c618417b82f62fec5f581d717e5096e1a48be717d6073c5f9424f9906074463241b584b606d45fd417b82f6093a1a4c34903b60754624434998e6074462842d19966077c62840e183c2038212dc25b18f6074462e425b83b2077c624424f9966076463941b597d6074c5f3417b83c2075463d414383ba07845f340e197f6076c62e40998b1608bc0d4408b811601ac0ac8f7d01c20bba045c099011600fc0a18091084a107470b40e1879e05d2045c17b0116108c6d6408b813206d4127857f0a1e14147ee808b00d201bc070825b18dd038607085050a16137404c835906a60c0c1ae82d505a2099c60e8a5b13490b462bf850f0a0a096e3dc849281c330f40e78c3f01c230ea0dac09904b606d4127425b801200f417782178b5a3e820dac041036a051c61d41b5839e1bec61e417b813205ec0da8217049f31040a08c30842f01040ee814d184906d66218c35027e32ca0bdc0990287050c6598c9b01c231740e78f0918f5050e04c817b028631bc0eb8c8a828701b40a1417b813203840bd81dd03a63c24639417b98a2075c7848c4882a7118478e4099813204e40a9806b187d054e09c81439f2e0bba070c04100a1026604c803d0012397c1e482ee81330264043850f0a0a01a472d409987fe024404384250836014c034806d1c0a1bec04c858b00a206a411780e1028230d2070c1830b3230746098c93080230b204cc141186a074c6124051844a34ca01cc039013233340288bff083633142128cd30b2e056c07087951df60d2435a8c4519c21b040358d37196d03860a98cc30286085c630405181c200e403e805102a610b46628cc30286318401d82d102f6093c7018c7f060233820bdc03900fa01440a9842d04b6308c038817b0369096e01c807d00a2054c21682d101d6096c60c42d1828631840e881db18fe3dec65b425b82a6330c0a18c610afa00ec3d183b882f70144662805b028631847bf8c7f03a216940bd41b5828600e404c8ccd06ba0d2c0ac823305de127c067405182a6330c0a18c610afa00ec01c8099199a056420c8cd303be052c61b8145029e311465b817500f21e8c1e480508287050c0208bff00960ee20a1c039013233340da8cd3084a2ffc12d82210285096e01c81b519a602646668425082906d60a984fd0a1613240da8bff0dfa32dc12d814d186d096e0ad8159058a048a0dac18902b605740da8cc507b6009403c80e0836b00e403e85bd02a60fe421641538132333401c841f19a6054c35d8cde82a706d404c8ccd007210840a58bfe81c305146224039993e00e402985050a1603845ff806900da01bc0358c2318fe331462284dd0b4a0d244dc8a690f4e036c3aa901481c303840a1c14f196d038604c8153199900e601c8c1901c2334c02881431986096c1688c23012615bc01a83d109fa143c235835d069605641f48bff01d639444a688170472012c0d08c37132e043c7b780551f990fa612d81430ae90b4604c8ccd02ba11f4074847919b6094c662859518fe019c0bd81d903a62ffc0208c6084b700e402880e119a60264666815d05a211e40748cc504a6165c63f806702f6076412d42d1984600e460c815b02ba2064075825b81122ffa0a1c25b17fe050c044425b81c2334c0ae815b1db631841ec8143004a062c63f81d30b3200e40288099199a016412d8c2308f205ec662425b82ba056c0a18039183203ac40c414387ea050a0bdc15d02f5050e0ae815b1db631840708cd300862ffc0ef835d00720d2c11c8051183205640a18cc50b2e016c72880eb184605ee074823d04a63c546f08c7e8287010c5ff835d00720d2c0ae815b1db608e460c8099199a056423c8c2301d6394201cc0e119a60264666825b1986050c013803d008e2ffc63081df07d20264666825b19861e743828039196e327c0a9c3c902f5050e0708cd3013233340a18cc508ee336c2ca83db04b6330c2b7815b02b20574064859f004a11e41008c7f0312308c630805f048e00ec0e9853e828703846698099199a096c661856f02b205740a182d1087e117c06482010446318401d85930f3a1c1477b81df02a5117e01e8045082b2ffc1dcc14b186d0b462cb8099199a096c661856f02b2057406580cf004e00f4023820117fe318402d81df1b7a3bda12dc04908be3c720a1c099199a091422f8cc3087e038466981530ade165c01781431df909161ae834b02b2057406580cf008e08ca0a1c05b077103860a180e102a73dd45ff40e1813233340a18dbb198600bc0708c7f00b2054c1228cc50b4a3e145198f1b0f4e1d540dc823d01b63c8c611424598fe054c04c8ccd06ba056c1a5835306b205741ed847908ee16ac6118cdb04e2091c4428025008e01147a28c61186e337c16782a71519054e0e88c9f18c2011c1118df681c3026466681431b760d741a984fd0a1616b40e480e107b63b3c2cf8667008a0b442e540e181c2327a01cc57d02b2057477b8039040236cc61b4143813233346cf805081c3143c2828f7f1ed2124a04cc50f0a0a125412d848b082a026460c804901c2105c7a140e18132) (ReplayFast.packedGroup 6 0x1ff629184648fab141c244450f84d21f54136412d89fa143c09684688fe3012421847af9d461ebc1b147e9835e079a3eac0731ef11f46398833c8f9f0a441b147bd81b605c23dcc3dd1cad1e9e7318ee28f4701b40e247a183ea0e040138e9704611e761a1824a8f2b0fac232476d85620d8a3a9c11f02d51d4625d84c88c5b17cc3164749872605c23a3c387018e08da38dc0c71a790c5e18b83b08e2b0dac27487c70ff20d04388c70d07651c163c483488dff141c23246fb8702047c063816a8df317a469646678a321f4232ec7ad0a323aac3e8465b86520cf2328c235047207d4141462d815e084a314c169058d189e313862b0acd17fe29b848e8b8f0e0413a81a303ea08ca2d1c40309c1167e314862d0acd1176293845c842f198410b45978b323a4a2c9c5b91b2515de1cf876c87d310d41f443e786de0f9a25bc3d7096d0a2e0c3828a8aeb061c37f41f3830a07ca23bc37308ed1056298841487ff14d41ff42d186ee0b4215ec51d057915be1ba87bc8a9b0dac743454787b6167a29fc04f0ea5135e2118fe289a701ec3f44479809e15da155c3a11ce239b4298841502de1a5c09284de841b0aac10644778a2e17fa22fc53d0965117604c858b0356106e08e816a88331fe43868d84882b0e84371440186ee146439487ef02ca153474143ff886a128424741b98a2e06e21f4ce1308cd0ee6034826a86a70a3c1854349865a0cf2081c171020603da185c26904da025c26b42d18a32059a15ec435094211a2127c12b02d908960b387390ff21b620d3c1a7091d07362518dd2837302b40b341a79e4601d4244419f8b0e2a220a9c523086a34fa0a4cd611ae60744677405582b6057402a40d180ce316201cc039004e08942c5834b06b20d2416581a680a3340c0dc402f893e3cea013c02717de067c01c8051005e0bba028c19f00a200e4282850b00de01ac26e8977014e00be78e8463007200bc06840e180d2122a068cc4d192200ec0a44053807615f477b402f82b2057411780c88057006478c4027805600e4068802f039a328c01380e105dd009e01c805302a6009c7478c910293014401c815902ba032c064843f040208bc626857d0291073601c815300a600bc64b802701a2324c02d805102b205742ce8da11e363c5460980ef0f423a3c0648c1d1d823af4648822f1b7e31320a9c029057a304a0a4cefd1d763bda029c02f192e00e40688c93005601f4028842900a60bbc6098da1194603862d3850f0a0a0384073848a80a700e40138052805f00e401380d1005615fc028865b029232440a9802f1926029c7018fa91955052620f8dfa81a3034403c874881a30f6c013802b00a200e40ad815d05de009415e8f9f0e9232440c48c4d0afa0bbc0688c8b1a621e8c61640d19c0a0522013c02b0072093c0e68c930012009c0158051007203446378c9705a2328c2a183e885a316ac1ae835301c2121c13341cd801200e4015805100b6093c63781cd0b4e038411e82d0839b31bc65181cd0faa3072168c5a51dad07361ae835304d22122068c5ab0afe196c20c85c6805700ac64d40558312011c012405388c63c72015c02b00a6325c02a8045029101560a980388057014c168802b01a201241dc80511922228c1858c1d00aa0732185c0510072056418543b980a200e40ac80ef19223074185c4871946165431e8f510f963b0475e83b90616033a1f4ce2318390346029802b01a200e40ac815d01920c2c75d83b881a33c74029402b80a600e40ac815d004e00bc016802b07d2118c068822f184a131c35d8c6887d3026462a42d180a60b4464943b9887e118c7798c908617014401c8201045e1ed462642bd82b2057415e42d180b600e40ac815d057a014401c815902ba0b4406580c9087e118c100822f19223bcc626879d0e0a1ed2168c59700a205640238c4d05a2012464888a30b2e359a168c0cf040236f43da42bd804e00bc0168c91189a118c11780d080a7014c6498c9b057a00a460942bd8b2e029c0288f1a81c3175c325863480a70bbc03a807b00a601440708477194631bc60e82bd182503861a982ef00ea0d7403d826700f2005c028803918de307464d8c13187e325c2cc80290a8637e465187110e1e0c2c2eb85b11d821d343e78f211e9a324465587b7194e15b42e186370c69022e22e8ed880a300e402880e1011639741dc809905de01ec070808b077202641778e5d00e60b421dccc9b03be3132168c08b0a1e141416884928117022c5f742d181c239742d9825b1dde038461f8c9b03be31342c5809905de002444d813d1859096e64d81e1191503867c185ad01c215fc04c82ef001206ac0458bef04b60b04110850b09fa133212dcc6f03aa322a04cc0470131038604580e1049f16b47c140e198de31340e88bee80a300e402880e0842f1b740a1c3cb0de1014612785051f4216ac0a186190a1e122410b80510116197412d853d07961bda028c57f044a014409c80470cba3e842aa86111df2127c2e7424f8cba15fc7d4414384c2085c0a1857f1906093c67381d5044a32ec6f786b319c9050e32e857f1c2a022c0a18be31606022c0a1865d0afe0d4c1ac834904b63ea4186808b0cba15fc7d48c091f3230120a1c08b05a2050c12d8349809601420a1c65d0afe056c282850b1f52050c7028009026a136c2d585c88287))) (q (q (ReplayFast.packedGroup 6 0x1ef22a0cf2300123c7a0bdc17b1bc61c5c688417b82f607640ef8dca89fb020c0f3447d880613720e1c0a10c6600940e1827080db01a40368266822b04540be42b181d634320e4c397189104561e68114838b0e0415881c882f733fc0e98d06822b045436581c5114a097c36d81c5074a09cc08a83810dd211f4365817b0522063c61181f502ee14b42a084fd0b663de400c874b0466181c544474b85220e040d182b715121b7a2a0c3810342328a27ec27303ea0e9422c850f0ab2309223ec1f51d5a11f427e854118aa1d2c5e844fd87023c0413081a3046511f623e8c550636297223ec31b16f905ee61181f507020d8c01380a70bc2091411980c50312068c23e817b1a662fba0bdcead1e0205ea23ec47d00da1e6c7bc447d804e178427e815d03ea3ab4133847d00d237440124cc5863a2a6a0e2c115038a2a4c55f839f0dd2331455d455d8d3e0c74719855d1c5d331665b8a36838b0f3c0e24c938b6618d218cce19048e38ba0e2c1150d960e041df86e902ee05640e2828d06c60c6469a8ee91a6634dc52d85c1065e38aa18cc28d1372324c6cb41c59a060c643d18d27038a38623d1ccc5165107163d181c49a6716b46f04c518a620e84146830513721a5c0928c5099cb16a467286a89a6302b40b14d2386ee06e2677c6191ac5337e1bb8e8899b710142464115822a05f2669cb29160a33166148a46822b0efc08a817c989b0e842988c4d1ac504561e6811504e633140c581771a6a056466f81bf0382097c37785c719b6334a66fc11504e6331469a8d970db5334e66986cd0d9e159a5f7c25b17dd15065408a5d0b82150266dc89101060cbc5fa46db8db62afa662c11504e63ab431786ee98ab0e8466249b9851a0c0a36dca3718522a6a08ac17d079a0452314c49708a90c1e0518cde844b0ddc28c822485b31fe436d41c9843a0d8a08acd311f2235bc69a81c5051a04542d68d33039201cc6de41c799de348c0788d76822b3e446988d35022a365c54941159a6a0714146811500ee0c1c6cb8d72822b05dc1c08d35038a0a3466d81591ade07242ac85b70b660c1c0e38c190c520d8c77481f7022a05ac27a84f90925071e092817702b206bc62a8a37073a05b43a08769038e307c4dc8248838f28dc0e485b31ade1f0c6d985371e6a197c55d8ce7157d07160d781c71b1207146b885ad00ee0b645498b05148e020c18c812b19f50b6616c8d7901b6368c52e4de19a6617226dec5c91abb198c326848c9a670e046994d3799de34dc6ba4c1997e2323c0f08c9c85b32a6c62a8d5d18320b646be4d0f99de33ac0768d0e9b5b10d42494d3580da34d26cfc0831a1935e66778c191a6f07846bc4d319a6e0a341818c93060a3e440bb8d731a62359e6b38c8e9a630e041468d309ae71a5c62a8a3709062afa6b3cc7103aa2fc269bcf911ae636b46cf8d671a6e28dc6ddc12b063a35d43e28dc09b67026c79182369b5b2a4c5828da381060c646864d9f9536365e041832f1a1935ce7c88d3500d601a46b98a93160a291c18c812b1b8135ce6b38d751ae60cbc54d4d739aea357416a8d729b271a7c2414d6798aa036c69b8a5c9ac3100c29b84889a6f06c418c8e189a6b0e047d98f97010e0684163835704611f5629b87d49a67068c2c082c89a6318a43a94d2d80d2021c00580e89a07340c58243b585a20ed40794d278362340e5bc8a5d16fa339e1ce8cb699cb153c2e4422b86ee08ac7444ce18eee1cba649c38100d6324c0434cdf8e460b42649c1a11925336e1c081a102360b1a669c25f1846057401380a7004a178406282449917322c6ba8ee906c53336038809a998b07d41338ead01aa1864659ccb31da1330e0368f789977036c6ba4cb78c3e1ef4659ce6f1ac5329e34f86e08df714ac37d46019e82403a2e3c6010b8d328e0608230993f04ac17247118e221fe2604c28d18111d4e2938752993714c47714c978a2a112436c438f9d22137218bc38f062d324e01f82c699230dac36b4c838eca1d0263fca3f0f7a2b12314c1590c520d8a3cfc697082900e627e879f007131ee6b4816098931a7c68f424184821b821a8c35106ce1d8c6244c73880a10a2637c58b059d31a624b8bb28bbf07f42ef47d58faa1372632c403085131865f981b898bb1b741664c5986d206e262aca9301b628da61ec40309190d4e61e8ad2869f0d3c1ab835298a31054626ce6f02dd072e20a81cb02dd31263c483b2988b063c4514c439ac6349c7684c41889a390261fc5371b6130f63a28a3e8f7b14c43de470b8e1603da52dca5b16492086063882098770d5c1654c3787061b1c3b1875f0c5a0a1c5b682c70a56064469a816a986b3a6c3a043438a321b62120c34304820b8a618c39d02e130b63f786d8984b039c7e14c2382b60a3c7454c138a320ddc6098164983b046c10a4c199aea35c470c4c139d563a0a607c1a11e3d302608f82c6980b0fac6ec46298702086c3144bff847219841184bfb822a046c0124bf38e620eca5f5c5230f292f9e73983b297bf0e0c7924bd99ce605c2581c38106ae0ad41184a8d81b605b252dc0db150126e60f5836292630a4433d492f85920b2c02581a8920324bc49885668bbf10ec2ef48a3851e009244dc3811d163a8c14885669093148c1f586ff09910ee603683b8904314ac0b5481981320b3a385c70b0f1d) (ReplayFast.packedGroup 6 0x30420d4ec980ee3b2222ec45d04613b9e0b581ff04611ef61cf87bc83970e9c0e541ef8bd63aa2052c1ef014a084a770c5eb0a993b7e29b82aa9dbb060c7b681b69db70d941d94ed786d61b621e2c0490d5d0906736824109e20f12768c5271a7d3b3e7028f748cef16d433b473f8e7e1dec1884ec387320e845be4ebf99361cfc3bd869f06213aee0f6836d0ebd3ad628a87929d5f0dc4754c6850da9327e301874686230a241888c9e855b0c441564e9b8c3e3abc0e4429f818205aa107c7630ebe0a7c10747d1863e1f441f34e9787120d8a083c1070a213a4e00e801701d10b9618882e49d1f178411a47338e660f9a703ce070a2132261bb8c889d130114091492f84e60e941bd892e9bdf0e846f74791872a1e42743c6cd052e0d8a740c01b001a032a73ac01b0195310e7388e6d188539be1b28e329cbb0da41d942418512090272dc403085d31861b48c609caf0dc437c4e558e4203e2717c3cd1c5d38ee0518bfe84831b2434f82409ae335c43c34e33872a0c841d84e239ce239b46fb8d6301aa18641384e178bc219f436f4e15879a351a709c5ab0acd30b66c28e750f12139c6164e0d87321ddc73882e102da06bc06a82669a7b028c69e4e07897a12ec14c4703821e044c3814dd1864634860c98d209aff06fc1334d798b0a06aa6b8ce711bed072e7388e6d03960d5c621492f83ea24bc3ff873d188508ae088822a8e771cec3c94d219a1a34846ed44518a32114474e4d358a320f9a687c4b91a1d24be1bb85190e521fbc4974c438742310a687c69709bd342e14487ff10021dcc3bd82ad02820b92644cd231d561be25efc7ed0f2524be1688ea90db101960278064914b160434a468f81460aca1d6cd0b075911463fb872307cd0d160068015010d0b6628c837705b20b42173c23704660ac60238d5e8493007400780ca8413011c02282c6840735c43c34115822a05f20d4cd4f1a2603ac6bf413b86ce083a08dcd47056235d208ac3cd035204541468bdf02ed04561e781a904920e941c286cb114a3a8c08a892f191a32240bb852d08a204ec36f8d79050e0d5c148828f05ce05ac6a382b5023602bc6ed820904060d143028d0e868b29d45b68bbd07320d1464d42e782d20264166413b822a06a449783cf02ee11442968249074a0e1436588a51d461a2c34786dd1c0e05a41738d3506ae0a3c09d87a31a1f374413685b30032340a09dc13b1c0a34340998d0e9c0f05ac6eb86da9ba337446124e05802600240664e038a620e840b74dfb870a1a446fcc5250dbd37de1d08ed09beb0fd40908ec28e8b39b43a24def876237867398c9a9ba3248c29b881c9ae718bc6d841a9835205f221cc1fb017a10e26acc0a31ab106a61e781a89adb100c1c7c537071d06a60be83cd03513566086816a84d735b41354cd3897233161f58ec29917161c30747918f221b920d4c1a902f930de0fd80a095a706340c58268835305dc66981a916f62a0c1cc8bd30a621a7c64d8e6f0dc506a60d486ee94b710ec69f492f865e331236dce2d1bb6082c6a34601870630da228ca3f15a604ac52d8600835309240bb81a90c5e09241d2892f06ae09a436d850f065e16b42db8450925f0e0c165811b0592045449786db1ab2153c2a5832f0d5211467188e330d6238aa0d4c2490c5e06a215ccd63074214c422841a982ee0e0c08a8dd104920e940d4835705720adc6f0826d04d201cc36d850f065e16b46a38ddb1c563e5c32fc1df1a1906a60bb81150706374412483a502b21b6c1978c8f06c607ac3e38d730f4606a40b48dd71a8e376c1058e2d0cbe19647148e2b01da074c6458e18835306a41634de1814602bc0b5852b1ae5374651f8dbd95a630a457c46019a1a18046e04dbb8d9e3e02687c13d1b81340e31886330acd31fe25c852307d61322628c5550c1d0b6e1cd8531082a0b6c0b747cf8d9a1f3a60ec045008e0b322d9c26d04ce16cc7bc47d38a461f4a52dc0831515071e68781c701d603bc6a447a38a560e0c60e476b9f663e5c0b542499c1a09222aec4c10a210926124817c86a70d9c1d942498f460d4c3748177079e0efc1248c7f1a0636ec542861f0ab909263d1811506a61ba462881ed0ed62f445408a5b0492120c34f8d028f4705dc1a987a3160a31fe1468bdf8d222f7a1a9c17d18fe0d4a669c38319a61d4a124c0db0491334e0bb811507060a3417341a98b1e06a263fc28d02ee0e0c08a8c37986e1d4a0e5c5310742072a61bc38305cf05a42c782e7058d0d4e1a98b2715062dec06d8c7e86a70f3c0bb811519a61dac1a981ed0f8e35cc2958435186e2a145be8dbb81b636ea61bc11f0ed6056461b869f063a323c7198d3f0aad30de0f6837514ba055c3de8c370e79072e7388e6d0395163e163858f059536ce34b84e49b4710ec30a4d898aea15221a2c743068935e6164858b125d35de04180f29ae72ef45b68c2914e935c673684149a7b17842518d3c9a6f0e541d94d35879e3692699c071026509061cb8e6d0eee09042364d2780923cc2685ce851d05342627386e499fb16d43544cf18b6e1aa2628caf9147e339c57b424998a21ef40d7824898ff2f4c6c98a8286a72be463f8e6f06a5328e0ee8e1a85b31ce416c476b873a0e7c54242498ed60922624cd0919fa0774685479b8a1213ec265474b81e233c238bc39f1ce2)) (q (ReplayFast.packedGroup 6 0x1042c88d9909f6142426640418f36022c20f8f7d0f36022c20f84211f260102045c79b069a164429f835f0116121411b86cb010b19a47b54041829e2ff2014c79b1eda00a42da84950b5e3c3a01bc6c1197100a601b8cc100521e6c2c884fb0a121bf47d0403780521e6c01b84230562335409c8c9c806f12543cd80290082013c286850301c20232014c2bf006e00a40428f7f1929021601b8029192a1e6c2c883d90d9e14341b0850309f6062433b8f74806f00a4158879b0b220f64367850d06c2140c27d81890272331c65c85850cee00da014c2b10f363db401482230272300460d82bf1972021466e8da11f02075466a85ad1901021665c85a70b5e00de01b8cd480530fe424a86cf0f360f6436685911f0e0ac43cd8f6d005202146508c9d0132169c60a8ca51b42359c1108c2e810b0fe424a8f8917f900a616f8bf10b7a1e6c158806500b60aec182870f0d6e021401485ba8d6f0ac407885bb9942026460a43058562320464280991b42304216fc2df1ef61e6a16fc79b1eda16bc0328c0b0d6e2fd416082de85630ac41828bf1092a01043cd804f0a1a140c3dd848a860b12543cd8f6d060a16147c44305860a11a63658a9c882f1b2c37743058f360c1424a8755009e10bc78484950f361d54182842f057e013c20b850306aa0d6c284900f06063dda20bc79b060a3db42c883d90d9a062431385ba860b1e6c24a8755056216441ec86cf0a1a0d8428184fb031219dc20b82bf19822ff2158c5e1092a1e6c7b6807d05620c143aa85c508d10c1624a879b1eda0c142c285b10cd50c163cd84951eda3e243cd84950b220f6436681890c4e19aa158c07d0bc212543cd8f6d0fb20c147bf8c19154e10bc1584c198c7632742d38ca4860b01f424a879b1eda1d5415f83050c76306421785b11f3d30662d38f98860b1e6c24a82bf0eaa1f647b6859107b206241828585154f169c6a0430580fa1b3c28683610a0613ec21785b90cee0c1466c47d980fa178424a879b1eda16f431f82b108d3101421742b18f36164428684fb0a123b643aa8aa708d230641588d990fb10afe3cd8591009e13ec28482be9f43366426642bb80fa0d7c1b08355057630627cfc63f0c76335a6a0c4951e1d094e1298f20808301046a04cb5829e32d27ccc14f19793e4e35d86c1197d3e2e35a8cac9e531434794406180c23f127c4c5a71e1d3e1e7888f0e953b0f3c37842f18d9a16dc17886a88d431a843df46f58d960f3429e86f4860b31f434b835506b632d418281d505ae2a72649c6cf04aa324a6ccc04b1b313e0665c81e118011e6e3cd850909f613223cdc1ff0f351d563aa8ed89eff161464e47558a1a13ec09c822308d10b7e3588c06837b060c33682df0a921d540de4585831216147094f7d996a1aec65f45b98d9e1b341ed85b899fb1b3467e4f7b8d7632a42638c2f829630ba387cfef0e1d384e36786cd07b6384a615c14b18552f860a68be0806f1adc01b4f7789ba155a7bacc8f0d6e32b27b7cca50c7a32627b6c6cf0d9a06241ec85910acd3dae29e86ee99831b0435a8cc080a3166402844d5886a1352158c2c105613da601f8ef48447088c29f4f658096133a7b1c51b09913d760c983231bb53d5e28384f909913d5609184ce9e9b14cc2bc4f4b8a4613227a4c52102d53d0e28d8e769ae337ac30686cf1f710d3e6b8833c85230a44681834e8bf30dac2f5872d06a510de2fc84369e77181434686de9a63145c6984c3781ca30da2efc6310bbd36fe1ae80270bc20d2c11b4ad3807636fa185cad3061508361b6820c9b9314c46e44f3387062fec62282ce9e5b0fc414780249ad30da46b44e8782b63a1a047c18b011d35a66b481669e53140c2454f259d5613a2735c40105a20d5c7354c3181b630c2790c5030a1a123a78ec11f1e321d4a78dc53709b916e62dc85669e33133426586931e2f01241fb43018602136a249c50709f2133200dcf6b0925003600d800d01993c160c48f04981f0e041198c0f046d3c5629686de857705ec15d8c9d17e207646384a318d3e28c2787c5030a1a1222287c357051a143a785c1770ea70e0c3a9428f897a0a3a783c36902cd3c160c682329a6f0dac69b4ef78bc2009a710c3671a6d386e2c08585059137c61ca8710870b0e146e786de89eb13d477b4dd592b6251c23b8966851f0a3c7f5464f8a96193a6e6c3930765341676c8d049a2b1a4c1644d0589960b142644c418b061322005c00b001203a25eccc411c911db61c98bd885770aec3b64c499a0a373468a81d303be31226e6cd0503c2075c6244d159a0207646e64d059a0a34540e781db1891345671081d11a2934166f88dd503aa3412683cf051c32386c0f08d069e0b3c1468881d71a193c160ec81d51c5526e6038807313713bf61b3836b11553be61c1815911473a8c45183628e37180c251871a9def13e4244471186d61c446484e8f9a1a052c6d2470b8e160cf211fc39d02ae08fa2bbc4770e620d4a1a1c3770e521fbc168834301463a3a170c5771d4e1be211fce710eee11b40b6823f05c13bce25c82aa9de33a9c36c4eef87321cfa18dce930636159a776c52709951e76179833485330be414c4679807a3c7a2a2c01b002a03a218dc02b003e03a214cc1050cf20a620d8c1b106361e742a24821870e2082706c12b1c193ba6293841b870e) (ReplayFast.packedGroup 6 0x6ec65e82d705aa01846748c471c1233220c1c0290366060c62941b3805207740eb8c4a808700b4000835506b6010c1818cc10a06142467e8f76808713ec2848f690086132a0cec6cd09f61b2c28486950b1a132a0cdcf2f0995060e0ee81d318e9050e0a18183159217a456641838be617ac5a3414396922b3c2f68b56805b00b436586cd0002060c45284fb0a1231040a14183869a0d6c70d81438286384c39841438ab61732068c57f0c19018e18a8dee80b700a402d8c5318d60a94613405b98720a8c1538c3280a300a46278c1504163282019c53d02ed00b60008091196a2ff2002cfd704a5000600083cd0a7a1aaa000c029061e00042b8856b09a6313c10b8c6280030004178866305f60c3c0288033000a0b4c014805b00c61f2c3e48ebd1df60f34068802d18d903460148cfd1f0a315c016c02d04f9018e2cc86cb0b8618dc37883cb1edd016e178830f00020144019869f15550016169805100521b2c6258c79190a31c40c08571005a18f403185950132001402d87cb0f9a31dc75e87b119fa1ed464382010d361efc2e98c810cc2184c21f849880a300a40ec81df189500ce000830f0cc60bc417d80290d9600cc6528c67190a0f2c2cc805903761d3437887c90c6e0262019c001061e00a4365859500a201640dd80330e9a313c03f87c9079618f42cb86f10cc2318a028c30f0b2a000417880290d9e143427d86cb189631e46388571005a18f404c87cb1d7a06743da829b04020144608819b09be3202028c2f100a20002031c029189600b42ca863d01321f2c75e87b5040215c40ce829b1cc23044028c7d7185500ce2ca81bb0e9a1f2436580990c6e18f40a18c9880030244187866305e20bec01486c517e22fe45f68c0317d22f5c2cc863d0ae2074c04c80d10f961f245fb8ebd0e9a11d41238bdd00ea00cc05180510002018c0ce87b517ca382460581830a8606da0c1c36d000a060c0d982dd05120ba4350862285d317542e982e880a300a45f481d30b3202643e58ebd006601d42b880510a8708f4791403380522fa4367850d09f61b2c5ed803303361ed4600820109bf19842c8860e848f091c02f8050861f198c187809117f90c3e3318c9d19960bc417d8cd70052317c63e81d1005a150c1e5830f153e2aac1a78a3285f7137c64e8029189e31c40e982fb192a3cdc26f8c9d0d9a0b4c3fd8f8a85f700a46278c7103a61664367835f0d9a0d5424385b104ce307c31a805f0c6e02643e486b50e9a32b417d81ba89bf1b2c1e586550de1134e01485710ada31aa178c66309a60bc432a8c9285e3327435a82f11959134e787807b09a6140c2848f5f0f2e137a129c2531add198e33185ab09f6142437e46f5805231c462781d117e1198e36586630c9a1c3a331c5030a1a122433186f48e63173c32686631e1d1c3e1e686f08087010c77a46fd9f363d1426446b797e6059a33bc4b90991116e0b584cb099a01242c6845b07ed16ee6c28e730f7916b600883a703ea0a3412f8c2302ba36fc1048025137235fa2c8c6130b12119a2bec1930421158e193832d1529157e008858b15111566008805505dd15460c0857d00761e6218bc369062d088e1b4822287930e8c1e444d1874a09cc75644b19afa38741238e3e87930cc46cd41db879e0f346f18d1103b638aa0e7cd9d0962073c651436186be0d82182c3c9189100461828010896338640e98e2a87f3064c69743df9de2358a1ecc39306a50d860148232844300a41af834d04e608ca0a4c27307f104e61c98e5c803f0dac37c40198dd205f2008c17d0aa20044110829b003e22a40d6882d0032004444880870326020c191808f9a02008e1e48cfe803f088414d84b10aa200440d58279053604e44288875105a0df401180190022007c44880870a4e0d840b4823103ea026c45e808f01b605221b0c3d907be0d8426844b18dde156442884b10a6e248a2acc13920190d862a885630dd21a5209cc59111a6057c1b0855f0ab2154401180110ac622441e68139126e0c9437489010b9217040918da88b230a6c11045859d0a37ca1b0c10d06c204341ec83df1dd90d86428811106c2234a26ec38b02d50d8626e8360889f0de422745478df217a43fa87ab08a513761ec83df0d22149426843af86d60eba258c6cb02b214b440e44858e620592227c28d06620b2a1eec36b062d0f6e146833107460c0a182c44f07ba12c422783db0c9a0c12227c55907b615442e4442184e63ada1edc3db07b20f74252842687bb0f744758173108a1bac21043dd8a7a0f6c1ee8535060a122c30c80d510ce24541c98cb2884304e4487441f8a6613721fcc3a51e050d8609c8936860b14d43dc42fb85a61aa20eac1d519bd0b96792847685bf06140c3875e858309d46ad42bf8a32113c73c42bb85120b92158c0ad05f5088e1ca83b082730f640af86d10aa2008c0088563027220b408a86951ea90886416811511a507567558e7882730f641ef851b0272132c33e810d182504e61ec83df1ec5038e051822481c300f43f840998ae2170a045cdb902f9013e2da87b68083013c014854701c500a601480410f363db4032808d19620b0466786bb0d66022a046c6b90d82022e66885a919950106046808b008207fc0a78be081171e6c0328041058207fc619808b011b1e6c21080908117052c5fa40418f36))))) (q (q (q (ReplayFast.packedGroup 6 0x145c0b243058316062418243cb8d0e1a0c2a442d78f1219f439482d6859b19f4166435f831e062470541d1815607421acc36b064216143c942d990d2358c48d42d799be0b360868f42859702ac0b042c58002054a15acd951a52082c6d3429181b61054461426d9cce38ca12dc52d09b9085e101822283b70efc0ed41f7895a1e520edc21703b6096c36581f704b6154c2b282170d961a5465441db84b6085c2a985650d961a5427d850903b6133212dc217069a1b2c1e6825b03160f2c37a425b912a063c0c482c9058e19f4086811f182620ea117c18b0312327462781d318e1085e1e3821683a3062c0c48d4319d607446974217831a063c10b83628433376c68681d11c31085e0078017003a056406482ee841306340c7837b1e0a3bdc1b141f7919e1a1449941e1802e008409a41dd91c6227438a88dc803711bc00d41db801e00840b98122839f1e240d9c7290fde0b5a0d1c82f01b622fa0d0c15f02e9060e1cd873f193502fe66281691dd502661c9839510fd01ce0ac86cb07163a8a036c78709ce3dc202fc5310abd01564438685112901463b6833c808b0e9c0fa826d02b20e1c1b18293052a11a405d80c1004900e605780ad13f900ce4ea869f134d001601c8dbf000a0e9461181f506f20d64104819d00660b2c16380b700aa01b404c81890b5a3c9c6558bef0b1e017c793861902b21414285804500a22ae202fc5050a16136a028cf2714621864282850b189a24bc09284e5156e1a2c0eb404593e22774626812509ca27ba01cc03900660114028822f18b901466fd804580720e940028e8b06f23a8c0fa80451cd2068c0238290808b00e41d281f506f21f3c0028033184608bc1668587008a031c05f80c508c611842fe81f7033a06cc03680990306169c21581cf00a101160198039045e0b342c38045074a0014745860d0aaa175c28740458072028c1d281f506f21f3c0028ea318461ba437685c700be045422c819d0182031460e8c0f13a6254c33e85e105b100e6002825f074a3a2c0fa83790462068401c821701ca16ca01dc115137500e61bc81f504620e940028d5b0b161f3c75181d708b201cc268403383ea00141bc83a500662c0c6df8362806700141d28c2303ea01140ce803b1cd2068c10c83a503ea00ec7348379000a0ad41b18055013205a40198038813301d403d8266807307d401d8e6906f20e9400282b506c6015403682c500723c142d68169085e0e940fa806d0a0a0144683825b00ee2f8c2bc8fe680a30144519403b800a1784013825f074a05a40fa803b0a9618247a7826700263de2046c1db011a077432f408d99fe07846ed405195562aa449789ec80770e9400285e1004e3a2c1bc8ea3008a0a42002c37906b600a416383a506be0014118816904120b241b08587021a19f400086cf0d9a1b2c2638119033a15ac01d86ef0a7a01440468c1310f631544a1408d906e31544294051805a0c2c2d38426800b0de41ad8029058e0434164867d0d9e0d7c28686cd0d960e9400281730a7a1bb464585710242131c08c87fd0ada014404c89fb107a25244fa802d092e0234658409998262bf44c58a4115d6310c3978d30800b0de41ad8029058e0b24367835f0a1a1b3427d86cb074a3c2c0b48005019e09b4133803b0132163423286530ddd15c61bc835b005234522b6c005033a00ec133456b80520d7c1b082310c960672009c0130012032a2b4c537080600ba2b3ce6302dd157e1c98be7186110de0fe84368a8738cc281c2ab0f0d137e2998ef2871f0e3c24681250c323132269c4e702e112661b5872d076512161c5852d023a085223ac4031e3511a60fa82671d42157c118446783ea02ec07280a087db0da4242822287bb186422c422d8e521fbc66f8e950dad087610e822d06c50f2e0078017010d0e167488f3e86ab025c0228010861f1a4473b430b8bae16c401642fb86d63732178c53105490ba639787ed05ad0b761f680c308cd0b5e1688e7901460b562f082bc854b0e847388e6d1bee1b9406a861907fd0a8e74283dc816b14cc7084011802202d2148c011052109f60088f2c84a70044799424780220e1210bc011188907de00888a283bf004477c41d980222fea0ebc0111a05070e00881c28377004431341b7802230920d9c0111135067e00887ae833b00441854055802201520c1c01115110266008819e80c300442fb405f8022167a02dc0110be9014e0088dce809f00447624043802207da01dc0111e2100de0088d82805b00442b3402580220092002c0451b6d000601680010d9e00dc0c5800519823e4c027803a800b00dc0168001000a00ee36685030a121f846604005805a000401480050d82314a002c037005a0004021818b0b7200143608569195e2fd401d81df00b6014c33086690caa32e46588cbd088a16546b240538076016c2b486cb175a324c65e85950d763d446b28cbf0f96161c75e8cb90be6014a02dc637192632f431c86bb1972161c65f40058d9602140024037806e010e016800100850166753841480871b046474037805a000401480430306016c23486370cc219a432a80370ad61b046298bf518ea32c465e8f9300be01642cb8ded098e30843e58c17195e3b0475e804515a5016e01680010052060c1a6835b058e2a5c0ce805a80bf166404c87c91df61d342b8805f048e) (q (ReplayFast.packedGroup 6 0x3c141a18387107506d602a818d03123edc0ed40999dc639cc732405f8a2a126202ac18b031a015402f827704ea08e4317809910c2205444f88fd036a10d425181d304ae388c3978667107e0b1447941d38bfe23ca0dac05500be09dc13a8099113e222440a8239036a15842a9818b001e062400e8615019a23b42f980af1a76351433281d31aa9026602a805f0132092411c836b04ea06d41d987890e52077412c88ad0cce214c49582c580be128c02a862f058907761b5809907661e243f7878703160634182831b1c460e9c3a281dc863722b438a891a860b21a4274885884b3017c02a862f09460964248886d058b056421a8d610589096602f84a3086a08e469b878700aa18bc0c5818d1c460bc412b85ff123d092602f80550c5e08e413a818b031a20cc4078d370f0e1e243f784e9103e10d425188091c46095c2ff8824847306d44a1805500be09dc0da88fb072a09d477e88ab031606341a9878710f6388c03183a711c5017e1e781b50de101562ad8553001e005c02a805f010e1724182880d110a225c4498ce710ad017e0da86f100ab017c13c81b500aa23f4461894309ba36143c487ef092213ec48d85150e22126433e85e1092a05a41af879311a9015602f827900aa08e41c38889116220540c6818910c2036c3de87410e4e020c71d80f2847309e40da88fb04b220fc1bb8519102a06340c488ed049206e40568739044a1fe42f0823907021e4c463425984f2180c41f8889036a23ec40a88f7057a028c04183b501aa19541ff4055836a096402a8895118221ec06d8329069d01560da805f04f2137412c800f002e124427d80870a0614546f884990cfa178424a816906be015419d831a8a0721a42dd88b289f7031c30184948637062c0c48665189109660da8829102220c46c287871cda15842ad85530aca14d4254831b1012358c30c882509fe0aaa02fc3cf036a017c418880f102a202440888291b0a1e1c3c487ef09d2207c178883280bf0a040da800f003a195427d805f019a140c45d811504b1140e2b285530ac2156c18d83fe89f7227c45584fb1159017e14086690cc219540da8f910a0615942a985610ab60c6c290853900be22c446087151e8e22ca02fc50511f621ec4a18efd00bd14166c085050a12073448d45099b0216ec0e688688a0b3d1c47645038922218440a88fb113e22c441f86670e5e39c43de88fc89f722642dd885889ab1a1438844b1824a36ca256c4a5091d12560c68189070e08e2141c5331a1d06d67c886e7003620341e788150656003c00b80870036205440686cb0ab6154c0c58189050a0a0c2e48389036a3a8c19e83a70f0e20244098745106511f60c58189043111be29f8f6486033eec180405d8a521b7a003c05d0126001a085c293021511a625d84d487cb09d475043bd87163c52036c39306a601b42fc41f78a4607da10ec02904390b7629582dc861f149418743a981aa071a1cbc51b0ced0d862948f3a869b0d341b0420f86da083a1c6c3131a1506c61cb81b08387156c0e14385870e3b9a1a8c39106a107be1b681ee86330e6475f41c580520712188c3750c590bfe1cc831085db0fac7ec42d9852a19ea164c4b908e907fe1c58e9f0c16031c41081ff0ca10b0e0fa8c9e8523031c248426d8d963a5a104c0ad044905e62ad85530b9101ce10481da804339fc6b5401b80361b2c039838900423a8c0bc83cf041100861df802084b3233c47b893909f621c2039c00f003a0964064807300420ef40ed42598042006c23783bd00e605da0f0c4b908f9063e1b781b8804305f400dc6e708d212b4039801b0042005c1d381330aca156c354832d071a0cf43c38e71031e078412c85a304da1a7c42f426d867a1e1c7388c9b11b509664368c2911bd07862b2855b0d52239443f812b02da24ac06a8911094a068e2018384831f0e9c196833d0f0e39c40108017026615942ad86a9071a15840c788e510fe04ac0b685351b8624ac06a853d04b20f920c7c3a7065a0cf43c38e6d0042005c09985650ab61aa420a886d0f0a14bc7a9401b88d20eac0c7867d095a01cc1c685610ab618d41d4832d03460cf43c3878b1cda1c1c00d869705da0bfc36181e1028a09b424a870b0522216c68f887e84db16f436e8e470c7e18f472741e18b7a371c36e853d0c7a391a00dc469075612b4039838d065a068c1d485610ab618d40ac851f0d96062c1368309003607820d1c93f10ee14c40d180508037049419e87871ce2006c43f8a8d1185006e19e87871cda39c429981251d26380c42d861f07fe006c16c84971c9509b62568469075615842ad86351d26063c1c5851f001e00741368283058605ac36e8f0507fe0332136c46907560cea0c7c46907560a0c2b0855b095a18d4234838b00e6062c0c781890a0a3a4c258869705da0b24196831910b6230c457841506ca09b218cc3191ae912c674984690ac2156c31a818b0a7a14e428184b10a16142443b81a30a1f0cb41a7450b90fe036c3598d7a8a13187c3598e3c8a073a4c2b0855b0c6a216c46188b7065a0cf427f85028a0b12b423483ab075201ca27dc36500bd11a637586e7095a01cc47e838d10c230a423483a711b113761ca8391118512b6375817488df06340c4837f0462076a234c8b1102a23e44308cb711f9119606d805088c304ac6e2416586d2) (ReplayFast.packedGroup 6 0x240a166c7ef0e52337c1668e82831700bc000818b120614741d583ad120d0ed62998f52875b10d472f8d3e873f0bc4174435f8d223a7a15fc1550a3214c43bf82e88317062c01782bf12150b5e1b28542857f1b9c28d818b087e00bc1af82bf1102251428a836b065a37cc496878909720b5c3f788550f263c7446b42bf805e1b2443282bf12190d7e4a08879127a1b2415fc531065a0afa1a0c5310efd0afe0ab83d707aa145427983468317062c15f8637068200bc40d434187560cb41a4834f0f0e137c1a042bf805e244a123c4971035062e0178864827f0f441ea82be805f1294017824710fa062c405886b005e04fc1d583d30a6a1b9c43c832d092e21bc2018e450af23d8405a418b805e062c365851d1072056421a8d3f10dd062e123802f101621f4440818b10d604fc1ca851f06d200bc1d987890e520d7c437418b827e00bc0c584970dce21e21cbc3f11bb10d7e1f58c0518fe043436e868f02c10d0e2e08083032207a2123c343005e2202071c3eb048e19f44248f570bc2038c7754343805e21bc09f839506d60d0c28c8515065a0ec43c487ef097204fc1b5802f107221ac1dd8cc4868704fc1ca836b005e0d0c19683b10f121fbc36b867d1e861e4c41c811f10b90d0e196839506d60fb416683ac827f04fc017880a85f719f436c85e110910ac63948d22827f129401782fb056221f409f802f0dda21e41a1886b07d6091c33e839710dd0d0e1e883d5092e0afa17dc6eb056300bc431413f805e05cc41c402f827e0bec01786eb11fd062e1e883d518b2145c158402f85f600bc4968403125a14d41c9832d067a1e1c738816d024a15e2017c2fb027e1b9c4a088350a6a12941e883d301aa00bc42a832d067a24b43c684030ad2068c384848b091a247421d86190b5e125c7298643004a17841de402f85f620d406d88c501aa04fc28f853507261294630891d086a00bc1ff84050c620fac5f5801d0c0a1d440c542fb8686129417d882686ab0cb411143438a6204fc25286eb0dce0bec1a088f5065a01421a0c5310742035406d88b911ea24941968c29069223843c3878d1ce239b43ae816f0dca105409286190d2e3a94446830b835e170427e413f827e24a429e813f128a0bee29883a105db0c2c06a817109061d0c34b880519de1294201827d9f3a358209fc13f09ce14c449684a504fa215416b8343123a0fac63f867d048d0b5e1bb86ed11fe0e4c19683ad05ae0d1a13ec17311fe0cb41a387890fde32443c9867d11ae078608f8f42827f09f40b9813f10aa0d04092884d0a66078213ec39f02ea0ed41c9836b06be05a429e81570d8e0bec13e8515024a0cb41a387871cda1484176835485f71e2417d43b5827e210447f86c702ae0ed43f7827d0a2a047c47788c906e223d41ddc3eb072e19f40b486d50bc23ce21dac3a107750e7e09f86c702ae0f5c1ea839f11fe0e841da876f07771ffc39e841502de1a5c09285a311e90ed642085210a2a23bc60288f4873f0ed41cf8174876b0e4c363815707ae0f543bf876f0f0e1cf41a3814702dd0e7e28a852107260e7c3a1816f024a051c1a387871cda0d5460282a512590e7e3c782fa86bf0cb42b343418d8e055c7018c4d0e7a186413e83410a2a06344234355923a245c141c2830f090d1e1b58df2827f1b1c0ab83d707aa14641bb877f0ede1cbc3c387ed0e7a337c1f386d71dc6043433e834706aa04fc6f98f4311e90d56701816f072623fa1a3c10d0282380c46b844f11cd0d0e1bb83d1128220d424b80ad0a8d0d06201884c863717a473c42bf8bd20afa185c403071d0c1e1bc8f1284371d4c08f83830c02086c163430583ea0d1c149823307ca011c00b42c5865e158a15dc43507160d8424281590a4a1b2c288846900c210dc25e801b00aa10e46d68411002d0a461f38ce1057509f61ea83d70edd0966152878684af12843f5425386ca044463d42478a46304c741810d0fee0c1c7ed422f8c8a1f7c6b1420780ea1f9a0edc51f0dbd07661a082070d6d075e13983cd0009074601d8b3a8377053467a41b7809635e202fc5e900bd063629a84a11c01019e03384e2801f003c1aa418b801e0c2a022c00f0089004600780108313003c709417b801e09f20bcc00f04a50326007824680e7003c0ec4061801e075a02dc00f0375015600781b680a7003c030404f801e016a01bc00f00a500b6007804e804b003c3db401d801e00da00dc00f0059005e012800f8192006c0398189031601540078017010e05ec19d855b0aa617347c18179003a07440b481da803b156c00d80c90312062c02a800f002e021c0bd8f83031a01cc19d8e69092200720e8c0c900e61d4c19d40c980360cbc007801700360154043847c803b003c00e80c90036015444f881503a220fa0edc18900aa0634734800f003a1d4c12b80cc80e7006c02a855b03b60dec0398f051f0608ba039c055077601ca12bc1f70a0e3312124c193041908e60a0814d1b8107760a0814b19f1074e1c38174836b0e7c73e401b836a006c40641b583ba225442b81b511120e4c02a818d0312223c40682391106074c1c3851504620a44445423987260dac1d987870e2a222c178889683bb06d42488888836b225402a818d0312076c0da837b014608cc2f081dd044a20ea0eec173111d074e1b58055031212641d985e10f12))) (q (q (ReplayFast.packedGroup 6 0x69a121c24315410c0e27f84bd00a9038607080cd0d5e3d6217dca65172202545848ce717290b9602d84fe841f1fbc3638ed71dfe13b410742c384ea0b0a16dc6671a462b9a0f9c1f302f90a3e0fa8275188509fe18a87a684f30bec36b42659ce2310c64d83a716b90966561855f15b1092e198828e83e707cc5e4424381b60e74041810283e705dc1be809503e62f1c08a8a79169a0dc41218bc5077e0f3c6738b1d03ea310c3f686f917663ba406386bd0e8d090e08a8b4d14f209e41218b1d03ea0e941618bb30a2a044a121c115169a29e43de873d0fde1e4c28a871b176507ce04a8115079e07ca106cb4d15de2acc0418dd083e72d345778ab301060c8c1e68d2083cb29f45908ce7179507661978ab682cf30a4568410f8bc207da080c0530609037e7778ee2812b02544b440b989ce13bc3488dfb099e17841324095939e02544c88101139635ac403870d017227240b9834913610376296860b1d3e10d40638821098e11aa05cc9cf012a264408089cb1ad6201c38683a112a202e472e89b0817302e412c89cc817302544c889cf0202272c6b588050e8637dc06e80df100e1c343ff87ef0e52187c62681e50402208c6c289b1041a00bc1bb851919be059c37c80fd006202e2080c2e5005e07944e78095132214c41d086c902ae208c08789b11a6e10641b587870f1239c47368e031bee1b8c37280df0b36090c31082db0ebe040433981d912a21c6c4e085151dae32442b985490f2615d20ecc02f1d0639e40ec85731b11043e10680951322273c29883a106ee07cc7388e6d1bee1b94121810f05b626920f9c1e504f20dec4e7872f0fda0b4466f827f1d0639e4051810d133619f42f081f3187608da087c10f03e60a3a0f2c9cf012a264429883a1130e07944d883530f0e39c47368df70dca35ac06a86191396092c172c9cd0dce2722125c3530f121fbc27489c107fe27220f2c0951322261c0f689cf0742055c17289cb1ad6187c3ff8803189a1da4092824b035e07944c889cf130e1b241d183db13363aec14383cd06050b9617286e913990b964c380951322273c17289cb0bd635ac3ff87ef1cf2083216dc3a10d92055c7388e6d05b611b2172c987041a0dd404a899103da273c29883a10d92055c17289c109460c847388e6d08da380c37182db1bee1b9414381250d2e269406a8619074612346b7830c86431cbc3f682d11a7a39e2147c379051a10041e440a18086028213fcd35041b0f544a841e5825626920d2c1730ddd06760d2827f08dd04ee0fa83a704be31543e7834d0382014a087c451133502564e78531074204ec4cd810f02b206744d8836507661e1c3c4878d1ce239b43b187730eba380c6fb86e30dca049406a86970c320a3c4e6852d07162724190869f134a3a944bb81af03ca02544c341e58326079435882af1ab20832147c99b136227241d0836507661e1c3c487ef05e23ad44e042598dd627220bfcf5d02fe38aa0cec3d5021d05961d281f50227310c5ef410f805e04ec4cd823d139e0e84411895106de27240ce89b107661e1c3c48e710e52380c6fb82f11382145c0b28f07021e044c00341d9805e0dbc1d987890e521464388849905a2337c2e980930e060f2a0cec9c912a204ec4cd84510dd6273209dc9cf0a620e840ec815907062724290819d139a1b2c61489a5074e0a3412f8dbb06c6261c0f581fb02e626c41a4832d06ce1e1c3c4834f0f22159c736876301aa186409286e30d2e3a940e081bf019200dc03985e1059e064409d419d8a620e840b989b11a6e0dac03187870f1226947388e6d0fde0e9c1468e030dc61b9409286970c320c340df8753051e02f44e084e90df2261c4e581f504ea3ba40ce41d9939e14c41d0895106be261c4e481d9139a1bac4d8857706a609644e041d986be261c14d853110460b944e081d913621bb44e587ad054a1fb20ecc02f0a320dcc29883a10d92055c1a984990e221e1c2f885e503b239c4736846d1c061b8c372810105b619bc2cd8d8886bf00bc11e83a110460f5c4d8836907661e1c3c48e710e52380c6fb835f13920bc44e08165016203f4003435f85a23c1c4e6851706be27021ebc273000a07ce19881f2812b1b9c4e586cb012907ce61489a4812b00844c881f50a621b241c9815704020d3c04c833d134a1e1c12f83a71ce239b44cd83631c061b941b282870252186c236809503e50f560b989c887931cf43ff84151c061a5c09283c8827f127c071402f827e057c017817683e707cc38e43d389723b7a1e8c4bf12610d061c88c60827f00bc49d802f124200bc0be802f1212213c09f89350316234419383d3079e0f342018e26827f00bc439802f0da21bcc48483d1079e0f34415811511a20c9c1a0813f07d638921a0cbdf02ae0f5c1ea86c9068110e622d8510886f127c5f5400f897215a421a8cc5001e3baa13ec4030dca1b8c30c869704f910461dd85c8817b02f40618016877716042bf83bc875b149c73b433f89723cfa187c153086a128c366800103ee013c1f5833e857f120427242478a5a39da0c5c11f061d04fe0178515123100be09f818b005e23a209fc173075a091c15f802f077604fc375890c877700bc4214247857e00bc12386ed12150eb6376802f12150afe017891302e60eb437586c9005e0f5c1ea886510860afc48643ad805e) (ReplayFast.packedGroup 6 0x2f2a036c02f176e02540f98a7d179e01b40b98a290a2e02b431b8497017e2bcc06786130bda07c205fc0fb01aa0e940fa827308b2310c30c87210e5e313407c813d02c501b637681e480c714c41c9805f0a2a0dac24c8711076617bc2f187871cda1e146b1859b0cda0842017c095017e07cc0da806300da038c1a987890e52199c3c381cf03e614d405f802f036a018c03680e306a61e243f787871ce2090c0a18d730c5e035413285e11dae134c0bc4265831a056421a84a10a3a0af45f580c300020c0c2404179831a039407381590942147477f854d0cfa293c3d18179060600a42404243875618dc3784143979a0bc453d406d95ea34dc0a1878680c7025405f81b503e600bc1328063072a08f41b583b30f0e1e347388e6d0eba01b431b862f04861c545398df7082a380c06a8697024a3a9455681af01060ca413cc6b503cd090e1ca836b07661e1c7368ae7114e28f428a8d63082a126438885d30b3619b42f782118c4a1df4121406d872a0dac04a83b30f1a1d743c487ef0f0e39b473880630756184c10886f915ce29cc2f5806d1bee358c20a812501aa186434b8ea5050a2ab40d780830652079c29e863d1c69018e1b582790e2a2dac0318a7284f32b440318a3c84cb2ee438a8af484b31ca438241cf94560bc44f441b583e602fc01781b5039e1242126c6cd1dc9073e06381590a3a14d425081cf07d20184107c6cd08d1073e410846707fe039c01641b5817e07cc01783ab039e06d40ba41ed94e631844f441b584ea038c0fa836b07661e1c0da8bb914e6018c62183a716d506d631784a901c60e1c13a851509321c442f083e5069a030433e85350a420564181816909261442087c30b1559038e1ca839314fd00be05f81f301c60b6c017810f148a03fc1b581b50765043e25783ab1b0a1e1c0a1810f03da05d2087c4351fda028c087835083db07b404a8d850f0e1d9c21a8535072212bc10781a70c32093406d8a68841f07b46c28789072214741b581cd0ea6178424c820f09ce157c527402f85b6038c05f81f3005e2b0c52283d9036b1e1c1788b22805f128404a802f04b206d44f489f70bd6099212cc0951b0a1e1c3b38e71086a128429a80ff15e229ec0f680db1862093427386190932069c16a41b59b0a1e243f780ff06d60eac0da8a3d15ba09e412c41b59b0a1e243b181ed0bd61f04107826503690b6e07180bf05b60eac38d817484f3139c13c42db817e073e1d586f0805f073c6c24007805e001a158c02f1db9090e0178780837b00bc3d940f7805e1c02071c1f3017e038c1d581a101ed06d60518753149d03de017809506d603dc58a8a450a2a0cb46f987870f121e347388e6d0fde1d7476b8c910bc617bc5488b23010637dc7018d63082a03642cd86b1037a079a07bc0ff012a06d404a80f713d216ec51540f79b0a1e3439387890fde1454388867d09520dac29082430b761354527811f146a020c53480f701aa133c26683ef09760b92121cd850f1a1c9c3c487ef06d629fc06d80f701062ae207bc0f7192e03ca071c0bf012a038c1088243162a2b9c2f58a7304cb0dac06d8c2c848714542f4871509320e445614211976a1c5457840e3812a038c1b580ff0422289c5da8a7b163e145406d84d507662d3c3c687530e4e028c07980831569084607f836b07661e243f786f9162a06d653985bb177103fe1c983911489038e04a80e30a3202541d58211191236143e883910f1a2d0c24c832d0eba0e042f08d6901462ab41a1865081c72ed41a08b1e817f02fc07180fe828728f41788af481c707cc0da814305d2038c0f7ca6905e22e9a0a1c1f30dda050a0b3c5e90c51050e04a81b504ca07bc121892f05b630a422887290e721fe473c81430792059c32e8b7284cb02540da821104ca07bc3de8ce70e7a0ac45da4265812a06d4121cbcd19122ee2108cb1f19122c520f7ca7b191229ca0dac1f30dda289c0f981b5012a27a451582f10e561d5c3f6824313ee0dd42f586d50cfa30a410881ef141e06bc503844f07b627bc086812501060cbc0a8424399ce28041d282f10eae09cc62a81af042327bc041832f0b82079a0daca27012a28842f489e9042206d45154211944202544fb8613019e02bc0f8c3cf1a9506d66738a01074a17a424b827303ea310c3ed861713dd04ee0f6831081ff02fc0ba40e38956038a05fc1f302e602fa07dcc351bed02fe0f986f101f603fc25785351ae610d409d82dd00aa12f405f413b8a6a35cc31780e7086a12bc29081590002144425e8303017a0fd476940ff83e61bc407d8b090e362b640f6809506ea10d429a8a6501b612bc2908b950a620bc40da87ed0c32069c0e687530bc23aa459840fb8de207cc07d802f012a29942548b950a622e3428a81570d8e14d431780ff15b213a42f980af0fda1fd47388e6d0eca1eac7018df71ac61054093812901aa035c2cd848f0866115c3bf82110f8e19c40f8855081ff29945ca8b8d0a2a05641c3827503ea09943f6879318522cc409d8b5c81f707cc3788b8d095200bc04a8b091b022b6453280db0a2a055c47886c7172a14c43de84830e7a1d0c34c869d0fde20143c98d6316621864310824317060c1436985ef08821e0c3d9876f0f4a0fec25b8ee90ea6047c07d812701fe02ec00b8407091a1f0c6c843058a6a19f43a9811f0926)) (q (ReplayFast.packedGroup 6 0x8de29b848d09163e7421d823684871a8c16c42378b5e18d20cdc19b0999004e7a08013046d073e21081cf046508de73a813283773a3c0a781ba845f051c67c41f983f208d2109c5db0c69084611b858b04610836126810e840714346b0800083e70a2408882ac83e306d402a41ef89ee1bfa0f6c4030fa903ee34980fa83cf12e426d80791ea507961fa80c50565076621a84a30911073e0238f1e837b0fc421341b582b615720d8c3931db506be0388ec6833f04c4097801682f3376479783ac82c70a34186410f8c1217f400d402b8d4a1a8c01541039af2019421640ff80ca357c26440fb87e63d2a01fc03f04b5030616181fe817702ec06040f7874e0a3a079c29304d9038e0fa82750461036634f81b081af014401786eb02ee02fe01780bf0dd2014205fc0d7005e038c12d805102e602541e680d9017e031c08a820c81b301441e6802f01ae038c12d80a302e602545e48115156629e406c80f70396020c72a40e380a2038c0b48173005e14b404a83cf079a03ec0798753041903ee02883cd079e038c0b9802f012a0ef407d820d02d21d4a07dc16906fe07d4002845c81ef2f245a68a7906322dc2079c27303ea0e12071c05102e6036404a40a1822e028401640d997922f1458e8ce714f1035e1e78050817f31a45e24051805e05f437380508173349c80b40a985e21e1c1a4408189560fac214405182ea02040be8051005e10d425083490f0e07bc1f58eeb17d61b740b484ce810305d4028817d005e02545ca8a651722339c58485350575019e75281c1033d014602880a914f603ec04a832d179a0cf43c38e6d082a03cc1968a7b179a0d3c06a833d0f0e39b420a86971ce2380c0928d630c322ad475281af0f1a1d74041827880a300bc0be80a901f60254028806714420da45dc839507661e343ae87871cda39c419681ed0a62326c2b38df7082a358c5b5812501aa035a033c095005e05f407d80a900a2019c1ca8c61109602044f44067817e28aa028c067017229cc2988c29065a0d240288b6b0f0e1e3406a8e711cda1d747018d63082a049406bc6190d2e043c75240b980ce1b241c580e30a3e125c05c84a501ae0cb419e87870f1a1e2c39387090e0e036451a8157010206140c388cd06ca11b206cc497010605e40e7833b1a26390434b84231cb1035e6fd86910ea6047c1a485e10146133c3c483e10f52114a05cca69120a0202033c51f1772125c196833d0f121e343c587a90e4e1c243838ba7094a02e406b806715ea02bc2f6845301f2191c1f0807d0b7a10c2033c3a705a62e9c1c58159047a1b2c0fa84671dd20d8c1498017080e06fc55c833b1c8a387c0e785a100cd035e53f8b77026e0cd423040b9865a0cf43c487a90ec61e1c7388497071629fc0ac86cb01ae2ddc771811f0171035e1d3825f051a2bd41b1836703d606d2054c0fb012a02a458f832d067a2f343c3871714f502a605481d9012902a607d809501fe040c0f28ce7116a02062988497065a0d241a787870f1a036406b8e711cda1c9c3848e030dca10540b181270c3a186c34c81bd01ee020405480f883cb291430f80ff092e0d243c3878d1cda1c2437086b50c89040e07f8b23012a29fc06d8497065a0cf438587871ce205140b640fb94ca0bec04a8b91171a125c0be802f02062b6405785ed01f6284c28b8477076e1cd406a87ab0e12115421985350c8618640f340fb94ca00bc0be82fb172a0e845c68b91012a040c56c85ed0a62125c2628619015e03ec06a85350a3e30a45ae8b83094a123c2468cdb087a10ec20381e516620c9c142833b1c5107961c5828d00e600dc064881904b5040e5c88b8d092e040c50980ad172a03ec06a81f503ca0e9c55085c1065e020c11780f90c321c94138875b0fd1040e233815907122e5429883a103ea2e3424b86cb03ca0e9c1b18aa105261704041822f0206186406a8271037e3ba400b41e7895a2e0a0f2cb9516ba155c34f831d0a7a0ce472641e3887600720ccc32d08c903060608016832f065c0cc809883b32ee45398ce71629073e2e086171c2e1b0a0dac0af0bda084a0cac6070bf6006a0bcc0830c2e113407c41638b7e179c323414384060c5a079cbcd0d3e2dca04cc0f7037901b63948e6a805f00bc04c8b9303e601b453e8bcf0a620a943c3833d06522ada04cc1f30dda00bc04a81f300da02645e58a7d179e14c425082a50fb603cc06a83ff0c322adc21a85c102c61902079c531054a1d5c3908df70e8620146b1861903b22adc04185c101e6079c0d7817309a228a40558af2813302640178b21012a29f40a183ab00da05d45e785310abe1c6c1b38af2813300bc04c809482c717845f58ba4828700bc5c9802f03e60254376809983ca2f3a036c02f00da2e4c53e839302ae02545db892703e63184514815902862f3c364853101322dd41d3816315e60d9c1a987870f1a39c4736875d1bee380c6b1841501aa036406b8125024e186434b8ba51d4a12940d78ab71e42020c19481e3032606545a880f707060a341b1869903d60a2c2364163805e0254298809916ea0e9c0f9839318c228a40ac838703ea2adc0418329067a0d3c3c3878d01aa310c711872704ea09540df8bcb092e03e45d280a3094a3d242468f211f66164c689414394fa2c8406d850f179d02fe12c8c5880db00bc0f9806d0dda) (ReplayFast.packedGroup 6 0x5bc0f08bad1b022b8214cc0b5053215e214fc387053d0cae59d868517510c8e05680af05dd0b860b48c3700e507e61c0823503f208c20aac37705c20552003c021000d055629886c902a90c162e48c730b9d0b8629882e085af390c72484471aa1076e2c681da83c329dc5e081e118522dba0f0cbbb05ae2e3c53b8323177e0c145e0824b03c10c8e5dd82d70dd62e3a182c2d7171e0dcc5dd86eb177e05cc2288a2285af2ed45e08a7709722eec29982ab0f0e196c55841e182e6288a0b7c96d012a07844d9816f05ae275c4e88173089d07864e8853303c1019e1d3806685af274404a8533060a26cc0f0c16f09720b5c4ec416f82de26a461489d882df0dcc4ec81e1136627440b783058dd627420b7c9d7049605ba0f0c9d90a6227440f0895506d225ec195821705ca1a5c09283b5012907860f08373060a27444ec80950a660cb41a38ef30f0d07864e881e106e50c1634889d683c3078404a416f82e625520aac1550bd205ba177c9df13fa27cc4fb83a113f20bb625282ec85d7045458040b98942147405c82bc848b152c628414d848a053c0a68cf2848b33ec0a58d8e8097012c12285ed07e509161828bc08013056c1e78055004e17840ac800905de08ec707824484770bbc2ac835d0696009c2f0823a858f0d6c01482c685b704545428b5506460b6c01f87bb03060bac0238af9079a3e447ae42eb82920f3c1e68cbb16510b6e0418b5506460f3c1e68d0c830700fc784403392d6269c4ce89d50066060a0c2c16705d6395a0b8c5e903a905be1bb831b03aa08943f680311ce206140b782db02e10fb61d386a507d90dce1b98a5288c30b343c4437388d21182165c373059511a62358a0908d22d3a235cb5302e61182234cb5316b21bac5ab8b5308cb0e8429882cd0ffe1cf41a1c41502de1a5c1a1446196b22ccc196853116660e4c5a9833d0f0e39c4736816f0f0a049434b83b5169d0bb629882ec834b0694378445d8afe36d222dc6cd0d9e006a1c2cb3b14d62d8c1c28baa8337149c0cd40f19a1a38a40788d4688af03bc6ba4455870e010c05d823084d71aec35f8e2a848309d4029862f0952039c13542038a6a14420e6c3130481040621a8f94817b056431780bc818f056418740c1818e0304305842080a70e1c0ac84670c5e09d40fa83a7049a10dc0e0810100a608ca05ec537187e039c0ec84a30a5610d410181b5081a144405e84bf039908360fa827306f610846df820c88a70bec05f444f88a22552113cf3d044e05aa220c06b026910de13a8eac88330ef4204c4c704b50ffe29284cd04ca13221fdc3a70d590a960ac82a481e7056c07941798a4e05e215fc537057d028677480a084930c9412443f58cb2396a1f9c5eb17850ace77582b30dba3d5a01cc039138d012e0258aec83f705740fd4163874e06fc0b143ed8382058a1f4c3d1017d07c629b843503e106f60de87ba87cb12e46fa43e1879e3b321edc7870cb5073602781cc87af0f3c71443d58b8207a21e8c15903ed081e21a843683ef054c000800f893e003c164405b894610d402d81f71b620764103866a80b718ac21a820f00b6013c1f987fc879700f479843bb809a0fda0e4ca3f039229420eec1dd1b1a051467a43b78b5e006a091c00902450e36303868d07790b7e1dd8f0085170e3437142239dc6037c39e86b30ee607ca0e4c193146d03f634583d0808f0e2c2968975008d036630f80d90391001e0ab8369072a1b24111878905be001a058c28b0b9d001e29883690a2e0e541118d6905ca0fb43c380b101fa39c40038170830f01340084185830a061c23640d990061da4400877b01b10e5e39d87bc862b14c40ab86c9062a0aaa116c377045904ee3de8c8302750e166f08e6e854b07d41bf80f3054a07040df80bb032a10821afc4a518c90d5e12380b482871a7c0a142ad86760c2c19c40f383ea0e9c07941f983f20d5c15643518cfa07821a7cee9005a1c6400b4343824a0ed2194c07302d50c861988d3883f707ec1854317860e257a13fc39304fd0c5625a877e86230d9c1b2897e861b0f3c70a430384b60c0c066430b874e3c4a080c02902010c1e1988004860b17cc5ea40b3880602ca123c6cb05f610f42928159059e1034207801d048d09f6253827c816739b473885371b92380c20a8507096100e601c895701662632181c525072d0996026826482cf14540b34253863e094a046c3cd0119084e283821285f7056476841f386de07ca10dc35704350bd61d1830685d30bd4764400584e60012046c3cf01190b961c98566842713e422d41c380aa070a0d1cc3d042616bc0d142dd824a0b22123c02d048d0b6e07e800680db0e0403641ad9aba06f2025cafb0bd22bf2023c1ad0096011c12d403f807a00fa080c1f502010a4e01382931b7d01b63f7806c85b309643b542d584b237f4043406d8bba01b2167c6cf14b5084e201853704aa30f4748849d04250a2e14585c8855b161c16742a587460932080c1bf020215641b1404584e605240df804484f3070413c41cf84e607d41bd81ce852b009c05382938bc20912080c295038204020cdc4b903363cfa147c6cb0a4a34fa145c4090b521382142c54f0ba109e63528308811312e46fe82590111099675984c70dbd0966035806f0af1090e25f824284ab100c3f1412f817605a4085c12f0215)))) (q (q (ReplayFast.packedGroup 6 0x21454381ff1551063e178874e8133000421a8452811f0a6c0e885210706056400083ab00a214cc08f84b90871008e01180ff0dd6023a011c0ff011e008c04c89bc804703fc04786ed004502660f384650131008e10080ff011e008c0c78ae315c2322404c418f81fe10fc0c78b0f175a0e940fa82730a2a044c149800108fa097c234418f81fe023c28d847d03ce14cc25c82ab0e5e1f6c16682ad031e0262166c37b087e0c1c1988d051a722c4408f8d2301090ab624b8b3f0bd2185c54b42018a62023c07f843f08fa079c29984b905561bac3f6851b1862339c39e8bad06960b3428a879306e60dec04283311a0a30220f3c6eb005d03fe23e808f004606c43f6878701fe079c73789ad19ce2e1c3738eb51711079e0d8878703ce26b432d897283cf14c406d84830d2e014429981e703322cbc56a8175025e1d4a07fc08f03621e1c07f8b070cb62a3a07fc08f004606c43c3872f000203fc10082ad165e2b5472f825e855b000432d8c59152e02140ac825f150d08061698983132e0c4c4d640ff811e06c43c380ff1cde26b207fc08f004606c43c38e6f15aa023c28d81b10e5e063c04281590002014425c85330a221e1c737829b03ea2a7c7748387064a0ab404880830a7a03fc6898213092e05a45ff8b86836314c41d08e711cda380c37180f7824a1a5c1da8050811f008c2988adf03a226ec14d808f170a1bdc0d88365070a157c3c380f71619023e4dd81d10a620c9c0478ba90a2a1e4c3f68e711cda37dc6188d6301aa0f74586408f937610fc374818309660cf2011c43f011e1e2418c81d1137639bc0578b85079e0924292837f03a20a6c4dd8201154a338c0c9832507f2376c7028f970106008a124c9bb015e074414d83ff06561fcc3fa87750eca09245524319811e1cf470181250ffe14c41d086e30d2e0ed401786eb00a1023e21f872908ee02143f784e9064639c43c383c104020d5c0e889bb053639bc0238b85064e0c6412d8ecf154a064c041808e86331ca423b80850fde13a41918e710f0e0f041ab81d1063206e43a18805174204743658453048e14dc21e819f0f3e3d9a1abc3231ce21e1c3948477010a1fbc27483c10e86201429883a10dc602fc34b835687830e845d4817306a62e22191c32307821fbc2748bad1bee03543948477010a149c21f853107fe26f46188b1102e618bc2548b8909fe0f4c78e8b3e87a706c43c383d317490ffe5d481d10be63aba1e0c72908ee021429387730ec60e2c1e081d1137602bc552857d1c2e09221e0ce03024a02fc29982470af10c8e3948477010a1fbc2748323100e1c34710843f07820ffc0b98b8887ff00047018125193606e418a838b0a4e056405f853309721a9428881e307fd0f0631b843f170a07444dd83b189660c9c19ec49707ad0c8e70181251bee03546b184150c321a5c18a8ba91742091c1e04315876a02fa166cba3059a2eb2189c1b90002097c0ac85010109085e166805082532e641d58b9f00a214cc25c82ab14cd02660b98084812708ec5cf403186d60e541d887871cda358c2988e710e920b943c487ef0e52337c73c8e8305a215cc33f8031042e04a409380930d3a174c04c4283864637fa11dc63707561bc431b83ab0dee0cb419e87871ce208ec701812500a214c4736828284770eac1c9863718c2021437b832d067a1e1c028878d0e4e18dc2e780911556020c299838b0a5a125c07c80a304b6099429e8d171a36112c22185c1062a2aaa0a9ca6f00be299a042ca17010a287450c86eb143e279c508834907a61e1a042ca170da225341898a1b04760bbc2f58153142a033c3098323092e352c0428d5282a70c4c50d823b05de17ac000849114220f3c0138152847712445088a19143e0c4c4a689e71436339c4ff83a5000209cc62a8481094210d461481b9037e08ec1ad448193ce253467389ff092228441d2827303ea310c3f68001142a0a4c72b8a0505ea11f661481b88627286424886ed14210bae1d5805083730bac5ad8b6303721bac5b341b985d62d6c5b181b902e628320dcc37705d62d6c4d08b6306262d7c0dc87390ff20c6c3768b6486272da452b839f16c50bae5b482eb067a1e1c5b083d314ad0bae1d587e483d70c4c1758b290da2264c0f586ee85d7291c0ac8b0b163a0d6428a847c83d70bac52386e9164e0a6c0f58159163a12043f680b3161912063c98515061e2c5a23ec1f7162d0c4e2288a0285c70f3471541eb9602280c3748451164d073634f839b0d920c4c1448e6d0eee073423686e105c6291c1e781eb1b150f5e1e683d682ff25e44ce817f13110c861bc832088df17044bc42a5854a05f204fc09f06c50a9615281830dd22a0a0f9c73303e511ae0578a74854b0a940be441198522d52152c1830dd22f4c6148b7a84f30e640ab846d03d638320c1cbd103062de46148a80830705f4377816f150211ac1b9846f0d962f4419380d70a4a05dc1e7847d164a2aec04181830d2e120c06a804515ee011c7ae4183879e0dfc240830904f20a940c18411008e0232240c1310ed6343223ec4b901b6120c34b8537048e136a237c3cd0ded11ae08a816e889f0c9c1978a9887e72f4c3768bd48407147421a820287033e5c6cf432384020c8c72880ab142908e611c8d8d028e36921aecb9d0bda2b8a191c3231ca10d6e28d8d3e8697) (q (ReplayFast.packedGroup 6 0x1bb45364041808229bc0188027010a34d4525837905a2028c0318a43074a259432e8a3904e600140fa84211b7e0714118406392ca018c0dc80d91465018e0208a6f004e02140188d3514960de466f810d051a0cc41908401146606443ac832f01060f52020c6eb00bd00c602f86eb00621ce43fc872f1cda017c04c851b0082018c5d38533079a0f3c4df80891b2e2aaa020c51b004e021473c85e106ee3a0c00086ed149629b405087ad0a7a28e40f2901701520de41d281f5184609cc02a823304ce010412b40a98dda29b45388a430936187c35986e080c700c4394805f004e02142328063167102665d880310e522cfc0318a6e8063026439c87f90e6a1d943978e6d1ce2017c01380850dd63a745d68bb114de37dc6b18d6b01aa1864588845905e20a0c0188ae30afa2aa2050ca6d14ce1be453740998dda017a049ce811d11018e614809280bf009c0bb403b8a5609bc6eb8214804f026401d80271716009c02f803b82e6009c5c28063161a0e941e78a6b1732074401d851501422b7c0fa81131755028636882488077009c5c2803b0142060a031c03b0306018c5cc40a18dd22ea2031c027170a29ac4dd81d10dd22ea428a8397175500ee031803b00c62cec4dd80631732009c5c286370761018e0b9806281270f240dc4063804e298c0138063160e024c6738b8a8127009c4d64063804e018c4d6408f897235c2031c15900c6023c0138a630126000429085350a7a02a405080bd165e097c0dc812b018e18646268b8a818f1234207802e817b009c5c08b890a2a0dc472b87f50f5602f4013861907be2e2a05ec4970c6e123c27f848d086635c403781671b0e03ac68e40a1815214f4047802717022e240498387017a2cbc06380a11e91031e29a80010a42028c05d8185086606d47868413091d02f604786370126119c0fa80010a420b8414f8e7b03bd02a6047802717022e2431b809308ce14d41c380010a42039c0168f49014602ec0548b2f1cf6308a054c185086606d40174093804e2e0424b8b8915aa02bc1ba84e90fba1fd430c87270f5614d407a816701aa10cc29e848e811f009c0474063804e018c047c6eb00be2e2a031c173004e2e042f48b8880bf298c01380ff170100c61ae85e90bd62b6a013c031011e2c4c1c8874f00c600040138bb11b0a017c3c48b9f036610d40544027806226fc0318093011e1d3c28f800100622c4c1c884a1086a009c6e980a308a602141298dfb1681024e0498a70804f1784018808f174e018c31b83ab0c160a0401381f68153114c042406380621d3c5d78063010a1b9c018808f16262e9c3a78bb108c23612031c06300622ebc0638ba680c700c45388063015202140188129174e0e4c19680310e9e03dc5cf80bd0e9e14541a883ae825300c45d740f78726023c018874f16262d0476d87871ce230c42738359017b1b9c5d840a980c602a4047803106822c4a054c031173d023e0548031017a023c5d78093137d023e018808f02722ec205ec031011e2ec43a78ba70a660eac15d8174811f0eac0ba808f006202f45cf8715137d02f601880f7175e02f45d340f7800205643a78031174e14cc0548393011e017c7708b9f16821f4c1c1811f042502a60188a70811f00c4572806300620eac53881750e9e00c45d385330002056429083870972144421a843d0426024c0168241175d018e4df8031811e018c05480310e2a299c21a80f7010a0004229408f80c6023c51c40f780c6023c0548031072a146439b8a3880c700c4054808f072a1d3c2dd80f7010a14641cf873715b6228403140f780621d3c05485bb011e03dc4508d3700c61e1c1788ada81ef1d3c1ca83530f0e39c47368e03082a049434b8314815302a43a783ab072a023c74c83b30f0e06c4537408f81ee00c4054808f167e29bc2988129010a3a342af8b1102860c4a094c08f015229bc07b8b3f000205640948b1104be11f2094c0a9011e29bc29881990061023e0c78085011e1bec0c78085011e0dac07b803102522cf452582c30a62157c57f408f86d603dc018808f11962cdc52585310abe018a047c18f011e02120c7c74f07560d5410b878881ef14040428365006202a409480f7175a29bc298855f04fe2c4402981b881ef0e5428080851db61e243f7812901ee29b438d8eb514cd03de1b280f70e9d00c6054874f137a0dac018896501ef0e5476d87871cda0c7c1d58531082a03dc1724031932e02a44de881712ca023c19680310109054e373816e815304a41d580a902722e6c07f8a6c82731b9c3a740a982521d3c3738a6d01521d3a094c12902721d3c0a9818f12c9054e0a98085013204a20c7c2f107b5054e09483950e9e0da41d9878705e2054c1ca836907661e2439487871cda04a43a7818f1e0e342409c839506d20ecc3a7812902a6063c25085350f1a1c9c30c8f4701aa35da0c7c0a301560af43058a3882a70e541b483b30f1204a43a78153036629ba0a9c39506d20ecc3c3818f02530e540ff8153010a0da463083b302521e1a0a9c139072a1d3c32d87871ce239b40a98a670a620d0c1754153827207fc3a7865b0f1a1c2439380830122148431b83950476125c0a980f90716028c2e7825b0b82185c132844d1a3107fe4db802312c904e64b98139154608ec5194139946618dc3a783ab05e21e1c09c83d91a6e) (ReplayFast.packedGroup 6 0x257408680a306f6116421081f504e60e941f380090462257c7a182b70439019e4ae815f03aa37540888316806f00841d081548043271c4b38037138a008461489a2804305344cc8021135e04e44a7824b12cd00de01089af0dd600ca010c3ab01de271c010894f12ce0da41d58033028e37ca010c14d133200cc0ac8967065a271c61489a300fe271436580370f0e37cc1b389850dce097c0b78021131d00de0a68999065a271c03f89c50d96259c61489a3051a0254298838302b239c47368e031bee1e146b1812501aa1a5c30c80fd02a607ec185816303fa0fb40338073006e31bc0504153938e259c019832d00fe27144c7802102a501fe4b383ab00fe00ca0a6c14d135e259c0198157138d05360198173129e114437589c4807726340a68981065a00cc4ad803b00fe262a01dc95b029a26041968095006606c43c38df30622062c01d4157828e39ba0a6c033029a02544ad898d006605cc23282ee829b1bac4c5414b8732093a0a2c47308a505062538000827b04ac54d40939a8e024c6d240ed9a8e38a40768d7481f32be455f819316a902ae0a68ad68153121c031409f8a663eec180841e810b027c288405d85ae02a4042403b86d20d9c17740359e7e0bcc23a4019803205f400ec03b006a0ef41e7805d01ae177c3468689003a01840e086a5079a0fea02ec18300be011c0ac8033079a016c01381571d8636f41b68003064e323471686db0bda082c10287d71b4a0a74236875f0e421ffc39e80d700ba07dc5de405d9ac6380c31d813d01f1016e596841114a100ee02f8035008e05f45808ac5079e016c549403582fa1b2c01a8a47165230a40158b04806b0ef40fa805f079e00d2011c69f0d0a0dc40114027879a28fc02e8a830bd6009c3428e38804f051451f805d150617ac0a5829b1a9602ac4f5837d0076009a02ec14b147e0dfc02e8141053610d475c84c708f20ad436d82a10005052e51f8a7508d617b46a58145879e050651f829b146e3cf402d412d8a7a0222083c15b020d02de77b812c81331b740f7405b8326000a027c04f00b501fe0a38346807b05a4075403587121b74173401581322c02001c00319fe052c0a78d951bb600d400a8de8806b000c67f81451b5e053c6ed82f3006900563598fc11bcd000e01e80150002000c2118de30d761ad46f38de9098e0bcc6ca81411b5d00f600a8035879a0ce200ac0010006108c0b38de280070004001841d1bc61aec6f386b51bd21b046ed84d91b5e05047e08d948007377c0008161084e000c2d0859d0b4a37a46f28dcb1d96376c35f80b71bcd000e6ef80031bba058403f8d2f088e00d41e14003807a000c8078dae800705840a08d9502d23e5c60680150006017c299825880df01bc7cb41678d82376a0b0c53d02c1024e0b4809282c3017c2278fbf1bb50536576834915d20eac3c381b11475051e0d887868287187c320413b8dda00ca09cc173006504a65458abf02762af2091c5830e25044e33a83b682030e240ca86508193192422e40a18142032207fc181032d005600a812281f70e6409580fb09ce088a07dc1f30d660a42011c02309ce13c436b81cd0fd903d60fa837b074a0d8a075c0f501d503de71484571a1903d60a3814c811706a4045874b1a4903be19689ae81d705340a0814519ed036618280bc818f053c11740bd88620002054c44917b1029e75981db07ed028628f805e813307ac593408b81de03b46764089885e0002042c2d71a9a11146a740638856000202fc115006705f40bb803300be0cc410d803300be0cc40bb838302b20bd408f82c6803f0a8c00f405f93aa25ac61489a6806705f402f818302ee26740ac86e913a602fc01987930a2a0c3c4e140338066264c3f68e6d13aa05dc02f8183017e25ac298839d04fa0002019c05f030600cc0bb806300a62622031c99d00be060c37489d30d0a2754019817704ee25ac05f8979079a072c3b887ed055e15bc08689c319a6000202fc637082e05dc01986ef00be00ae1c68ee90a4e056405f84530972091c1678537087a067c272802b069d017e4ce8327079e11bc1e6817e80870e0c1944041805a022a018c3bf078e0d8a013ca3f14a20c9c36d402387360a2a000c001004e05d2000c05f0dd60004020803100be009c042804306de34d41f38111064e13ac28b8161173a028c03182cb15c60dec0118b11074a09cc0fa8421014e08c40c8821d050e0aa43b8827903722e9410685331daa0a62011c0630062009c04280431a6a0104011805e80c700c40138085008634d44de40438002265c01380850062000459f82d10082017c0558ac70dda2cf45a08ce7125e2bfa011c6ed175a339c5d8400180c6010419883a300be146c0188027010a00040118cdf05a2092c08680a3174e0c840858533097234141f2853d079e26fc04480a70cce071c17a8ae51372010a011c05f0dd62e940118b9d07ca0262011c05f0dd6008c5d8409980be1bac5d886ed175a2e9425c85330002146c29e80fb137a339c588800503e23d1c0808eb10259018e020803100be009c04281b900c6043466f86eb0131018e03181e700bd018e02081b90732017c28d8031004e02147a184b90d22026428c82d1045a028c39e812b02da017c28d85330372010404480630a7a0f3c1d4409998522ec2031cc29137d0106538805f0082))) (q (q (ReplayFast.packedGroup 6 0x1484001403d8a3e000a013c51d0005002e00a80510006002c00a83870a42009c7a4829f1e1200f40df8077066600ca01ec003017604bc260809e804f002c013807b00ee00d2013c117001600541c381590176009c1288003008a00f417483b4804f0e1c08e8026807b07d4136803d06c501160fa85b71ef20e9c17e82f704da00f601480e30de100ce7d180ea80571294001400b8056005419a803d03ea00cc13a800b0376000c01582411d8d002e1c380eb0082002c7d18bfe8067005401986f0808314f4001403d800600cc00a83870a421dac12086f0806700cc05f80030a6600fc12c8086806700f40158015018200cc02840359e9a000a019c0030dce00cc67280b48067000c0198089094a00d201ec015048e014201ac003070e3ba4053402b800600d407983a703ea1b9c1c38521005600f47a4829f0176403c03c807104e20b7c096403d806a0054079815903ea0e9c1c3824d1dd20e340d580030dce07d47d1803c8057000c290841b000600d43738015070e03cc0ac81f5074e09341c681ab005600f60e18100805700ac0018035002a0cec18480f302b207d41d38387049a3d2405d803d0f7609c429c82590d4d00f60018387007a3d2201ac3a7034a18bc21b4033885a0002015c0151f45009e0fa86bd1d410076096800280330204001401582e6000e0018032801701940db80bc800705dc00a811502fa0f3c227801d002a04540be80410282000c07c844f001600641e7802f079a343464780910806114c0cd82c9071e10f408e8010800704540be8015079e000a00ac17d079a0052011c4b9006900560be8041079e0dec00a8115089e05dc01380530016343405f80011a5a14dc12a82d8802b010431b82a502fa04540bb805b0e360114023802302fa010431b82a5022a016c0bb871b008e0a2434b80bf06e2002c015812b002a1cac0a8810d0a4e3ba425c84cd09963cfc38f401582561b44363811502fa0f3c11f8015074a09e2023c17d008218dc152811500b60f3c52e8b6d16fa14543c987ed1ce21ef40b28b04808b010431b82a5008a29745b68b7d0a2a01643c94045808218dc152817d00460bfc06f877909ce0f8a011c023150901060bb817d00321bba015c327063a2cb2005c00b003200ba005c001005601140b9807d00320f3c08a805f080601842a2800b008e040c020813108a9018602986ee80bf00640b98083157a045454c802b008a017c51b80d506fa039c0728abf1bee1cf43f78067005a042c030805480cf144c3c9406182d6030c1e28dd880bf05cc000808300322a4c51b800f02522aba02bc07d0375011e1d1837d02b205a425c82c91e7e333417c86a50422116c1b1402b80fa0f3c1e6802b02d206ea022c3cf008a0f3402381690057053c015404782e6000408a8019033501160b98001022a006402280411a6613040bc8f3e80830f3c0204045800206bc164404180fa0772015c07d0235009e00c81410ddd000e1be80030a4e089a00ec01914a22a0c0e48685079a36aa00cc52d0d960564375802b079e007411e83a50032009c30380f503ea039c0728041017603cc14b8109020a01841348cf1057e035a020c52d0081009e375805f008e007411e80190dba0f3c01583cd004e294422780031c620a9c6d2811d022e0152013c6eb00be113c015802700d200fc04340278dd6007411e80190dba0f3c1e68e3100be011c00185e1074a00ac06a86e903061b2c0ac8d0d004e098c12e8e2f00620ba41f0805701f2020c09384830c36310c30e8a8b15321a643b0836d014a03fa013c0030af6386410c80f915320ae46c9861b0d021874158401d879e1bac374818300be011436e801d00ce011c013800319ce03e2033c6eb0dd2060c01580dd00be019c24b86cb089e05141eb40458a5a0df402286de80cf29d45de8ce7162d0116375805f0dd2060c022802b00ce035c03f807300e2181c37480b080e7002c039407f8d9603a404e82fa80e7195c0468a37157e339c54940679a5a00aa022c02b0d96011403480e9013a114a022c3cd0056002c1e786eb00be1b2c1f486af089e0514078402b879e1bac3748045003a019c06d805f14a2060c11e8073077a2a1406e8a75092e187c1938e2f14f22a1429686cb02b23cac14782cf005611c40898a5d0d3e38da033c6eb00be019a039c6eb0dd2011400e818300be009c06d8066804f29441e7802680cf0f3c1e6844f1ae9011603386eb01ba1784374818300be1b2c2278073150a29d424b80451d3600ac52e40458dd6017c29686cb02b2291c1eb845901ea0114238847b1c0d01ce03986eb05b62afa039c6eb00be1ba40c18067089e03742f086cb19ce0f3c039808300fe011458b85c1092e035c17186470b9e02cc3ed407f879e01fc19b8459029234343198cc280e71bac039807f08b2186409e8c4c80ff30a458240738d9600aa033c6eb00be011c2f086e9079e000c06b83d1089e019c1e68d57054e024c05180ed0236117c212826a80cf1bac1e7805f15962d1405783cd061a38141c08a98806f00dc09d816e806f0ddc01085170bd21be43fb8723006e0f7c03980670042145c1bb85e9006e0f7c37c87f50e1225642e0814280e7008428b83770bd20f7c37c87ed1cda25841cd8ca6806f025401b861f0c3200841bb86f90fee1c8c2f4851702be00cc0ea82251baa) (ReplayFast.packedGroup 6 0x2d2c039839d079a0f3c036873d02da0b740174033802611440af892f03ae0112009c091000a057c0198007163201ec5e14005805602440af806f000a00e401784030026021c0348541079e352201cc09102be00ce017827301060e940fa837b0056100c019804304ce3ca41748362806709cc0fa837b039e002404482110079004e024805c800b024403e807f0e5e39c402b802f0166001416e8032800b057c03380710296001406a8013008500ce183802100660c9c01c822a80af00bc738802b0166100c04380d500ae0e740b68125006902460af802880e3008407d8066808b2d2c505807f0041007621e843b1e8200741f7801b008e062c0058045019a106202dc6cb0035011e3e2805a8047011c011404f808e013a006c00d00e1000e1048002811f03dc001408b81e2000a025c00d0095016e006805a8113011c62d4087801a08da042c08b0005020e14a800280ff3224001407d9a46000a03dcce7000501de32e800280e7036c001406f815a000a034c4970005019e0068b7e80cb00345cb405d801a2f5202bc00d165501160068610807b0034306403b801a184a01cc083000500c60068030806f003452f4021801a0dca00fc00d1459001e00681e080070254000801f000e000c032401f803200540038061006e018c04a4007801a0064010816f000e01844ed85e9002a0f341e78957044a0c6c2288171014600e43f9899f021a1d6c0fc897d03221704197805703d1001e4da8003812a011c00f84b9000e103426d86a5135600ec0018960800f001c01dc3ab003700343784007875605d402383ab000e1b2c25c805902b20e2c288801b03c637e200dc00d0972176401d8f730035001e00f89611356000e0068019003e0cb41d5802102de001c001894b0316265200fc3ab00a2007c01e82d30922003425c818b0016000423a87c500b500f619680010756014400f82d30922062c19a8047001a1b2c01e84b902b214441c58019004200ac022843d067e11d41428f410c2203346fc840900b9007e006801902de008400f896f1852276a032c04912c5018e0248000803b003477a85cf0039016e01581a280ab003406c405380c20fca022c059059d010e0158d6c807701646f54033801a2b02018c0bf144d009e022829e804b00347d5402382ba0212006c065001a18bc013827500460ee41fe8f9703a6038a011c1410062008c1fa8000804700c4006802704ea01940118047028218bc2ef8f5b00663574244807f0faa03947ce8175030e00941d6403388060002018c05b004e00c432c8065001a014c0058339026e00cc1604031801a01940a0803b017a0004203817500a6119c005813702f5009e0a080270062019402a800080630244013803100770034317814100c5009e03280470282003431786590cca019c6ae84f503b2009c07280e702ea010c03f83c50075010e0a08c0d09ae010c19d82c50139019e000803180ca100c02840238a96003431780470282019401186590b8a19942d5809103b201fc0188f17007605d2011c00d0c5e050401185b500c7022424681bd0121008e032800d0c5e011c0a0802309123e74028404f80b212e416a400d801a013c38d805b80ca05d2027c04f0282016c326808908fe003432a864b069a0a4c0338081005d013e0338001005e011c0a0840303da30f479a81310f8900c602c83f70776023a006c06702820034315806504f600c4327866b0b8a0002018c00d0c56011c0ec8023880a0002006c06500ce016c13d804f00b205d4018803b1c0a00347d1806303ba06ec25c813300463c6419d403b82821d4c19d819d058a1b6c078803a80c738140068fa3026a0772018c141008e05d472f80010cb2192c72d8089017a038420385890ea6116c6d1833b098600c411c404f84f6011c0a080b703ee083c027405b9a5a0504048805b1ada019c017405b868a02440a0806b0882021c20181ac80ab396c0284049874201ea018c13500b2041a013c0d30a7e01fa00cc01907d6000200cc01900b6009c7ec806f0062016c05e403181263e3c00cc0770032024c1308030803301cc695805b00ee022432685830b4e00642e5403180e6016c0138fd9181a018a004c097002a015433c80cb009202f402a80150cf201942a080cf00c2025c0658049039e01f403484d1001207d47a7857f03120f3401882e901d501f60238c5b01a2018a034c0c90151015600a805500fa027c03483cb1e4618cc04d409f80fa121c02a846300ff10a4000407d80aa10d40238077034e019403e807f1f1a01542318077002a011c21a81a700fa0f2c05e407f80c2091203ec3a500ea087c1148ed50135015621a8015008e024c03e804900aa069c00a807d0126012402a8f2300d2121c044820702450156004822100aa03d4084807e81370e941bd80c50136043c7438054813b08d436d809c805301840ba400586f609cc0fa8231005210842f083a50f42001204ec05d015500de4b8896f006e251a049c02700b6405a00dc2430035023e14f817480e301c4047408d89720232047c059011d000e0ab8002811b3fec001408186b6000a03fc203000501f605c800280f70bb4001407986be000a03bc18d000501ce12b800280e314cc00140678dce000a032c6ed00050186375800280bf12ac001405b8942000a02cc53b0005011e29c8002808b)) (q (ReplayFast.packedGroup 4 0x1c1468001005e12e400780170012008c0a786b90d821afc6058bfd004a301a007c131081600d2006c003000a01840868015079a01041e78009064e008452a89e1000205c409f8a4c8013001c002808b0012023a005c0150009001e02780d6800b000c0d0800513ca006c0058001001e05a4003400b80060014000801b03422794028818b14920c9c005400582ea000400d838b00a20014006400f80be0fac6628099099d001602f8004800f0fac02f82b2800b0fac1b0804f00a9000e0018001017e01241f48015003600340038005064e062c59a4007802a001c00d400d802a006c196800b800a001e003803f004e013403c4007802a006c02d82fb0592062c21e800b033e011a002c01500b600ac17d82c9067e10f400883028007000c014802e800700140018001005201240ba802b145e003c51283cf00d217a4041800d1c69001600180050062018c00f4005802a05640288005065a0004015840300b6003c19f8081059210f4008808d07e2001a008cfa3023e047401680110f3a01ac0424007833e0072002c05100c60192001c001000a02440d08003001e00ba001c00700de057c067803b0056004c0258d53000601a40294007800e004c5e1807715d9001600c8091000206840028013809200ba002c0330122001400984511636) (ReplayFast.packedGroup 2 0x141e78005079a000400381ba800300141e78041079a001c00680d70012000418e808f035e01d401a400180060014006800b00c200dc4f18a61000201fc09f8a58801300141e78041079a001c0048ec7018d003600681210232016400283bf079e01041e6837900c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25964 : (runProg 6 (evenMask 217) (s25964,get4 s25964 0) p25964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z5109 u43 43),Z1095,Z1095⟩,⟨(R (R Z1789 u36 36) u43 43),Z6012,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2773,Z7531,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z4251 u79 79) u127 127),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1251 u72 72),(R (R Z5303 u48 48) u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2016 103),Z6432,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u1 Z420 1),(R Z4554 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1406,(R Z5516 u48 48),Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6795,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4802 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5708 u36 36),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z7122,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4016 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R Z5159 u43 43),Z1132,Z1132⟩,⟨Z1857,Z6128,Z1857,Z1857⟩,⟨Z2802,Z7582,Z2802,Z2802⟩⟩,⟨⟨Z244,(R Z4329 u36 36),Z244,Z244⟩,⟨Z1321,(R (R Z5367 u43 43) u84 84),Z1321,Z1321⟩,⟨(R u103 Z2058 103),(R Z6476 u24 24),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3012⟩,⟨⟨(R u106 Z505 106),(R (R Z4675 u43 43) u48 48),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1426 60),(R Z5575 u43 43),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2359 109),Z6887,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3392⟩,⟨⟨Z926,(R (R Z4839 u36 36) u72 72),Z926,Z926⟩,⟨(R u29 Z1569 29),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),Z7211,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R Z5220 u79 79),Z1161,Z1161⟩,⟨Z1927,Z6250,Z1927,Z1927⟩,⟨(R (R Z2862 u24 24) u64 64),Z7689,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z290,Z4414,Z290,Z290⟩,⟨Z1348,(R (R Z5414 u84 84) u127 127),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4719 u127 127),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1474 29),(R (R Z5616 u36 36) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2491 49),Z6957,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3464⟩,⟨⟨Z980,(R (R Z4870 u43 43) u72 72),Z980,Z980⟩,⟨Z1643,(R Z5813 u127 127),Z1643,Z1643⟩,⟨(R u60 Z2646 60),(R Z7332 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4210 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1192,(R Z5256 u79 79),Z1192,Z1192⟩,⟨Z1966,Z6382,Z1966,Z1966⟩,⟨(R u128 Z2881 128),Z7846,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z321,(R Z4491 u43 43),Z321,Z321⟩,⟨Z1381,(R Z5469 u36 36),Z1381,Z1381⟩,⟨(R Z2239 u108 108),Z6682,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z692 u16 16),(R (R Z4772 u72 72) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5666 u36 36) u43 43),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R Z7083 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3527⟩,⟨⟨Z1009,(R Z5060 u79 79),Z1009,Z1009⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨Z2734,(R Z7504 u24 24),Z2734,Z2734⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3982 u72 72) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z5123,Z1112,Z1112⟩,⟨Z1799,Z6022,Z1799,Z1799⟩,⟨Z2779,Z7540,Z2779,Z2779⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4270 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),(R Z5318 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2024 103),(R Z6449 u24 24),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z452 65),(R (R Z4571 u36 36) u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R Z5536 u43 43),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6807,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4808 u48 48) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5715 u36 36),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),Z7165,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4030 u48 48) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,(R Z5181 u43 43),Z1137,Z1137⟩,⟨(R Z1866 u108 108),Z6182,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2817,(R Z7635 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z260,(R Z4352 u48 48),Z260,Z260⟩,⟨Z1328,(R (R Z5380 u36 36) u84 84),Z1328,Z1328⟩,⟨(R u103 Z2064 103),(R Z6484 u24 24),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u12 Z517 12),(R Z4687 u43 43),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u12 Z1430 12),(R (R Z5580 u48 48) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2363 109),(R Z6905 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3397⟩,⟨⟨(R Z932 u84 84),(R Z4845 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5781 u36 36) u48 48),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2603 113),Z7242,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),(R Z5236 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1940,Z6350,Z1940,Z1940⟩,⟨Z2867,Z7707,Z2867,Z2867⟩⟩,⟨⟨(R Z294 u72 72),Z4427,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨(R (R u106 Z2183 106) u108 108),Z6588,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z579 12),(R Z4753 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),Z5623,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z6974 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4889 u43 43) u48 48) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u80 Z1649 80),(R (R (R Z5856 u43 43) u48 48) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7390,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4218 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1196,(R (R (R Z5271 u36 36) u43 43) u79 79),Z1196,Z1196⟩,⟨Z1974,Z6390,Z1974,Z1974⟩,(R u128 Z2886 128)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4515 u36 36),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1391,(R Z5476 u48 48),Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z6696,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4778 u43 43) u72 72) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R (R Z5671 u36 36) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,Z7087,Z2522,Z2522⟩,Z3540⟩,⟨⟨(R Z1015 u24 24),(R (R Z5067 u43 43) u79 79),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5976,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2748,(R Z7510 u24 24),Z2748,Z2748⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),(R Z5138 u36 36),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1810 103),Z6052,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2783,Z7544,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4296 u48 48) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),(R (R Z5334 u43 43) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),(R Z6454 u24 24),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u12 Z471 12),(R (R Z4586 u36 36) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1416 12),(R Z5549 u36 36),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2328 109),(R Z6823 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩,⟨⟨Z883,(R (R Z4820 u43 43) u72 72),Z883,Z883⟩,⟨(R u29 Z1555 29),(R Z5739 u43 43),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z7179,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4042 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,(R (R Z5196 u79 79) u84 84),Z1142,Z1142⟩,⟨(R Z1870 u108 108),Z6190,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2829 103),(R Z7640 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z265,Z4378,Z265,Z265⟩,⟨Z1335,(R Z5386 u84 84),Z1335,Z1335⟩,⟨Z2073,Z6504,Z2073,Z2073⟩,(R u60 Z3054 60)⟩,⟨⟨Z558,(R Z4696 u48 48),Z558,Z558⟩,⟨Z1440,(R Z5602 u43 43),Z1440,Z1440⟩,⟨(R u45 Z2398 45),Z6948,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3452⟩,⟨⟨Z941,(R (R Z4853 u43 43) u72 72),Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5788 u36 36) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),Z7310,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3691⟩⟩,⟨⟨⟨Z87,(R Z4172 u48 48),Z87,Z87⟩,⟨Z1179,(R (R Z5242 u48 48) u79 79),Z1179,Z1179⟩,⟨Z1946,Z6358,Z1946,Z1946⟩,⟨Z2873,Z7725,Z2873,Z2873⟩⟩,⟨⟨Z298,(R Z4451 u48 48),Z298,Z298⟩,⟨Z1359,(R Z5448 u43 43),Z1359,Z1359⟩,⟨(R u106 Z2187 106),Z6624,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3158⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4762 u43 43) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5641 u43 43),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),Z6987,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩,⟨⟨Z992,(R (R Z4894 u48 48) u72 72),Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5865 u48 48) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7492,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4234 u48 48) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R (R (R Z5276 u36 36) u79 79) u127 127),Z1200,Z1200⟩,⟨(R u103 Z2006 103),(R Z6404 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u49 Z2907 49)⟩,⟨⟨Z366,(R Z4529 u43 43),Z366,Z366⟩,⟨Z1395,(R Z5495 u43 43),Z1395,Z1395⟩,⟨(R u45 Z2305 45),Z6737,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4783 u72 72) u79 79) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5693 u43 43) u48 48),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z7093,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3563⟩,⟨⟨(R u29 Z1051 29),(R (R Z5087 u84 84) u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u106 Z1753 106),(R Z5984 u24 24),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2752,Z7516,Z2752,Z2752⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u36 36) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R (R Z5152 u36 36) u48 48),Z1124,Z1124⟩,⟨Z1850,Z6082,Z1850,Z1850⟩,⟨Z2787,(R Z7567 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4314,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R (R Z5347 u48 48) u84 84),Z1304,Z1304⟩,⟨(R (R (R Z2051 u36 36) u39 39) u48 48),(R Z6464 u24 24),(R (R (R Z2051 u36 36) u39 39) u48 48),(R (R (R Z2051 u36 36) u39 39) u48 48)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u106 Z495 106),(R Z4603 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u12 Z1421 12),Z5557,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2339 45),Z6842,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373⟩,⟨⟨Z901,(R Z4829 u72 72),Z901,Z901⟩,⟨(R u29 Z1565 29),(R (R Z5756 u36 36) u48 48),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z7205,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4123 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R (R Z5212 u36 36) u79 79),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z6224,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2841,(R Z7679 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z270,(R Z4399 u43 43),Z270,Z270⟩,⟨Z1343,(R (R (R Z5407 u43 43) u84 84) u127 127),Z1343,Z1343⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6516,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R Z562 u76 76),(R (R Z4706 u48 48) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5611 u36 36) u43 43),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6953,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3458⟩,⟨⟨Z959,(R (R (R Z4862 u36 36) u43 43) u72 72),Z959,Z959⟩,⟨Z1637,(R (R Z5806 u43 43) u127 127),Z1637,Z1637⟩,⟨(R u113 Z2617 113),Z7315,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,(R Z5249 u79 79),Z1183,Z1183⟩,⟨Z1950,Z6370,Z1950,Z1950⟩,⟨(R u128 Z2877 128),Z7806,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z305,Z4470,Z305,Z305⟩,⟨Z1370,(R Z5458 u43 43),Z1370,Z1370⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4768 u72 72) u79 79) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5649 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z7039,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3509⟩,⟨⟨Z999,(R (R Z4900 u72 72) u127 127),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5935,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),Z7499,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4239 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,(R (R (R Z5298 u43 43) u48 48) u79 79),Z1242,Z1242⟩,⟨(R u103 Z2010 103),Z6420,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4538,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1402,(R (R Z5502 u48 48) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R Z6767 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R (R Z4794 u48 48) u72 72) u84 84),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1527 93),(R Z5698 u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R Z7112 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3574⟩,⟨⟨(R u93 Z1077 93),(R Z5097 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨Z2768,Z7523,Z2768,Z2768⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R Z5110 u48 48),Z1101,Z1101⟩,⟨(R u103 Z1796 103),Z6016,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2776,Z7533,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z158 12),(R Z4254 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5305 u48 48) u79 79),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2020 103),Z6434,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2953⟩,⟨⟨(R u65 Z434 65),(R Z4555 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5526 u43 43),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6798,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4803 u36 36) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5711 u36 36) u43 43),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z7125,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4025 u43 43) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z5161,Z1133,Z1133⟩,⟨Z1860,Z6150,Z1860,Z1860⟩,⟨Z2809,Z7625,Z2809,Z2809⟩⟩,⟨⟨Z247,Z4334,Z247,Z247⟩,⟨Z1322,(R (R Z5373 u36 36) u84 84),Z1322,Z1322⟩,⟨(R u103 Z2059 103),(R Z6478 u24 24),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3041⟩,⟨⟨(R Z506 u76 76),(R (R Z4676 u43 43) u48 48),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1427 12),(R (R Z5576 u43 43) u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6889 u24 24),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3393⟩,⟨⟨Z927,(R Z4840 u72 72),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z5775 u36 36) u43 43),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z7213,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4151 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,(R (R Z5225 u36 36) u79 79),Z1164,Z1164⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R (R Z2864 u24 24) u64 64),Z7692,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z291,(R Z4418 u127 127),Z291,Z291⟩,⟨Z1349,(R Z5425 u43 43),Z1349,Z1349⟩,⟨(R u106 Z2171 106),Z6550,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u12 Z573 12),(R Z4730 u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),(R Z5619 u43 43),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2493 49),(R Z6959 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3465⟩,⟨⟨Z981,(R (R Z4871 u48 48) u72 72),Z981,Z981⟩,⟨(R u80 Z1644 80),(R Z5816 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2651 u36 36),(R Z7341 u24 24),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4211 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R Z5258 u36 36) u79 79),Z1193,Z1193⟩,⟨Z1969,Z6384,Z1969,Z1969⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z323 u39 39),Z4506,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1382,(R Z5471 u36 36),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z6684,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4773 u72 72) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5667 u36 36) u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z7084,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩,⟨⟨(R Z1010 u24 24),(R Z5061 u79 79),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5966,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2742,(R Z7506 u24 24),Z2742,Z2742⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3983 u72 72) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5126 u127 127),Z1114,Z1114⟩,⟨Z1800,Z6024,Z1800,Z1800⟩,⟨Z2780,Z7541,Z2780,Z2780⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4278 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1278,(R (R Z5322 u48 48) u84 84),Z1278,Z1278⟩,⟨(R u103 Z2025 103),(R Z6450 u24 24),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2979⟩,⟨⟨Z455,(R Z4575 u36 36),Z455,Z455⟩,⟨Z1411,(R Z5537 u48 48),Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6812,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5716 u36 36) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z7174,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4031 u48 48) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,(R (R Z5182 u43 43) u127 127),Z1138,Z1138⟩,⟨Z1867,Z6184,Z1867,Z1867⟩,⟨(R u103 Z2819 103),(R Z7637 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z261,Z4362,Z261,Z261⟩,⟨Z1329,(R (R (R Z5381 u36 36) u84 84) u127 127),Z1329,Z1329⟩,⟨Z2067,(R Z6486 u24 24),Z2067,Z2067⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u12 Z518 12),(R (R Z4690 u43 43) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 Z1431 60),(R Z5583 u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2364 109),Z6918,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3432⟩,⟨⟨(R Z933 u84 84),(R (R Z4848 u72 72) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,(R (R (R Z5782 u36 36) u48 48) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2604 113),Z7285,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4165 u43 43),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),(R (R Z5237 u36 36) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1942,Z6352,Z1942,Z1942⟩,⟨(R u128 Z2868 128),Z7708,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4429 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,(R Z5438 u48 48),Z1356,Z1356⟩,⟨(R (R u106 Z2184 106) u108 108),Z6608,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4756 u72 72),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1487 93),(R Z5624 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z6977 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨(R Z986 u84 84),(R (R Z4890 u43 43) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u128 Z1650 128),(R Z5858 u43 43),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2677 u84 84),(R Z7489 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4219 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1197,(R (R (R Z5272 u36 36) u48 48) u79 79),Z1197,Z1197⟩,⟨Z1975,Z6392,Z1975,Z1975⟩,Z2889⟩,⟨⟨Z354,(R Z4516 u36 36),Z354,Z354⟩,⟨Z1392,Z5479,Z1392,Z1392⟩,⟨(R u45 Z2300 45),(R Z6719 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3306 128)⟩,⟨⟨Z722,(R (R (R Z4779 u48 48) u72 72) u79 79),Z722,Z722⟩,⟨(R u29 Z1504 29),(R Z5674 u43 43),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),Z7089,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3542⟩,⟨⟨Z1042,(R (R Z5068 u48 48) u79 79),Z1042,Z1042⟩,⟨(R u106 Z1749 106),Z5978,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2749,Z7512,Z2749,Z2749⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4002 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),(R Z5142 u43 43),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1815,(R Z6054 u24 24),Z1815,Z1815⟩,⟨Z2784,Z7555,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z195 1),(R Z4298 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z5335 u48 48) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),(R Z6458 u24 24),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u106 Z2992 106)⟩,⟨⟨Z476,(R (R Z4587 u36 36) u127 127),Z476,Z476⟩,⟨(R u60 Z1417 60),(R (R Z5550 u36 36) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,Z6831,Z2329,Z2329⟩,Z3357⟩,⟨⟨Z894,(R (R Z4821 u48 48) u72 72),Z894,Z894⟩,⟨(R u29 Z1556 29),(R Z5741 u43 43),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z7202,Z2575,Z2575⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4046 u72 72) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1143,(R (R (R Z5198 u36 36) u79 79) u84 84),Z1143,Z1143⟩,⟨Z1871,Z6192,Z1871,Z1871⟩,⟨(R u103 Z2832 103),(R Z7641 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z267,Z4386,Z267,Z267⟩,⟨Z1336,(R (R (R Z5403 u43 43) u48 48) u84 84),Z1336,Z1336⟩,⟨(R Z2082 u72 72),Z6510,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4702 u48 48),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5604,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2409 109),Z6949,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3454⟩,⟨⟨Z953,(R Z4855 u72 72),Z953,Z953⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5802 u43 43) u48 48),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),Z7311,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3703⟩⟩,⟨⟨⟨Z88,(R Z4186 u127 127),Z88,Z88⟩,⟨Z1180,(R Z5243 u79 79),Z1180,Z1180⟩,⟨Z1947,Z6360,Z1947,Z1947⟩,⟨(R u128 Z2874 128),Z7733,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4452 u48 48),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,(R Z5449 u48 48),Z1360,Z1360⟩,⟨(R (R u106 Z2188 106) u108 108),Z6654,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z618,(R (R Z4763 u48 48) u72 72),Z618,Z618⟩,⟨(R u93 Z1491 93),(R Z5643 u48 48),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z7011,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505⟩,⟨⟨Z993,(R (R Z4896 u48 48) u72 72),Z993,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5868 u48 48) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),Z7493,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4235 u48 48) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,(R (R Z5279 u43 43) u79 79),Z1229,Z1229⟩,⟨(R u103 Z2007 103),Z6406,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u49 Z2908 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4530 u43 43),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1396,(R Z5497 u43 43),Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z6748,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4789 u36 36) u72 72) u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1508 29),(R Z5694 u43 43),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2527 49),(R Z7095 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3564⟩,⟨⟨Z1065,(R Z5092 u36 36),Z1065,Z1065⟩,⟨(R u106 Z1755 106),Z5986,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2754,Z7517,Z2754,Z2754⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4011 u36 36) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z5153 u36 36),Z1127,Z1127⟩,⟨Z1851,Z6084,Z1851,Z1851⟩,⟨Z2789,(R Z7572 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z232 65),Z4316,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z5358 u48 48) u84 84),Z1307,Z1307⟩,⟨(R (R (R Z2052 u36 36) u39 39) u48 48),(R Z6470 u24 24),(R (R (R Z2052 u36 36) u39 39) u48 48),(R (R (R Z2052 u36 36) u39 39) u48 48)⟩,(R u60 Z3003 60)⟩,⟨⟨Z502,(R Z4618 u127 127),Z502,Z502⟩,⟨(R u60 Z1422 60),(R Z5558 u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6857,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3382⟩,⟨⟨Z906,(R (R Z4832 u43 43) u72 72),Z906,Z906⟩,⟨(R u29 Z1566 29),(R Z5757 u36 36),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z7206,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,(R Z5213 u79 79),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6238,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2843,(R Z7680 u24 24),Z2843,Z2843⟩⟩,⟨⟨Z281,(R Z4402 u48 48),Z281,Z281⟩,⟨Z1344,(R (R Z5408 u48 48) u84 84),Z1344,Z1344⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6518,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4707 u48 48) u127 127),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5612 u36 36) u48 48),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6954,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3460⟩,⟨⟨Z960,(R (R (R Z4863 u36 36) u48 48) u72 72),Z960,Z960⟩,⟨(R u128 Z1639 128),(R Z5807 u48 48),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2626,Z7316,Z2626,Z2626⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4198 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z5252 u43 43) u79 79),Z1184,Z1184⟩,⟨Z1957,Z6372,Z1957,Z1957⟩,⟨Z2878,Z7810,Z2878,Z2878⟩⟩,⟨⟨Z308,(R Z4474 u36 36),Z308,Z308⟩,⟨Z1376,(R Z5464 u36 36),Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z6674,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4769 u72 72) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5653 u36 36),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z7054,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3510⟩,⟨⟨Z1003,(R (R Z4903 u72 72) u127 127),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7501 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4246 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5299 u43 43) u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2011 103),Z6426,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2942⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨Z1403,(R Z5505 u127 127),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z6768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z4795 u72 72) u84 84),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1528 93),(R Z5700 u48 48),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R Z7115 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩,⟨⟨(R u93 Z1082 93),Z5098,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),Z6006,(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,⟨Z2769,Z7525,Z2769,Z2769⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1102,(R Z5117 u36 36),Z1102,Z1102⟩,⟨(R u103 Z1797 103),Z6018,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2777,Z7536,Z2777,Z2777⟩⟩,⟨⟨(R Z164 u36 36),(R Z4258 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5306 u48 48) u79 79) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2021 103),Z6436,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z4565 u36 36) u43 43),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5527 u48 48),Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6800,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4804 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5712 u36 36) u48 48),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z7126,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4026 u43 43) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R Z5164 u127 127),Z1134,Z1134⟩,⟨Z1863,Z6178,Z1863,Z1863⟩,⟨(R Z2810 u39 39),(R Z7633 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z250,Z4336,Z250,Z250⟩,⟨Z1323,(R (R (R Z5377 u36 36) u48 48) u84 84),Z1323,Z1323⟩,⟨(R u103 Z2061 103),(R Z6480 u24 24),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3045⟩,⟨⟨Z512,(R Z4679 u43 43),Z512,Z512⟩,⟨(R u60 Z1428 60),(R Z5577 u48 48),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6890,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3394⟩,⟨⟨(R Z930 u84 84),(R (R Z4843 u43 43) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5777 u36 36) u43 43),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R Z7227 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4152 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1165,(R (R Z5229 u43 43) u79 79),Z1165,Z1165⟩,⟨Z1936,Z6274,Z1936,Z1936⟩,⟨(R (R Z2865 u24 24) u64 64),Z7697,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z292,(R Z4419 u127 127),Z292,Z292⟩,⟨Z1353,(R Z5426 u48 48),Z1353,Z1353⟩,⟨(R u106 Z2180 106),Z6582,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3105⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4731 u127 127),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1483 29),(R Z5620 u48 48),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2494 49),Z6966,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3488⟩,⟨⟨(R Z983 u84 84),(R Z4874 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u80 Z1646 80),(R (R Z5853 u43 43) u48 48),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2660,Z7345,Z2660,Z2660⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4215 u36 36) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1194,(R (R Z5262 u43 43) u79 79),Z1194,Z1194⟩,⟨Z1971,Z6386,Z1971,Z1971⟩,(R u128 Z2884 128)⟩,⟨⟨(R u103 Z342 103),(R Z4510 u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,(R (R Z5472 u36 36) u127 127),Z1383,Z1383⟩,⟨Z2241,Z6690,Z2241,Z2241⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4774 u36 36) u72 72) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5668 u36 36),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z7085,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩,⟨⟨(R Z1011 u24 24),(R Z5062 u79 79),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5968,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2743,(R Z7508 u24 24),Z2743,Z2743⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3986 u72 72) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),(R Z5128 u36 36),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1808 103),Z6046,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2781,Z7542,Z2781,Z2781⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4291 u43 43) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R Z5327 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),(R Z6451 u24 24),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u106 Z2989 106)⟩,⟨⟨Z459,(R Z4583 u36 36),Z459,Z459⟩,⟨Z1412,(R (R Z5546 u36 36) u48 48),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6818 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4812 u72 72) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R Z5719 u43 43),Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R Z7176 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4032 u48 48) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,(R Z5189 u127 127),Z1139,Z1139⟩,⟨(R Z1868 u108 108),(R Z6186 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2820,(R Z7638 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z262,(R Z4366 u127 127),Z262,Z262⟩,⟨Z1330,(R (R Z5384 u43 43) u84 84),Z1330,Z1330⟩,⟨Z2068,(R Z6488 u24 24),Z2068,Z2068⟩,(R Z3049 u124 124)⟩,⟨⟨Z524,(R (R Z4691 u43 43) u127 127),Z524,Z524⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5593 u48 48),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2365 109),Z6946,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3433⟩,⟨⟨Z934,(R (R Z4849 u36 36) u72 72),Z934,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5784 u36 36),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2605 113),Z7307,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4167 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),(R Z5238 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R Z6354 u24 24),Z1943,Z1943⟩,⟨(R u128 Z2871 128),Z7710,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4445 u43 43),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,Z5439,Z1357,Z1357⟩,⟨(R (R u106 Z2185 106) u108 108),Z6610,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4758 u36 36) u72 72),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1488 93),(R (R Z5638 u43 43) u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6982,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨Z988,(R (R Z4892 u43 43) u72 72),Z988,Z988⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5859 u43 43) u127 127),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7490,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4230 u43 43) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1198,(R (R Z5273 u36 36) u79 79),Z1198,Z1198⟩,⟨Z1976,Z6396,Z1976,Z1976⟩,(R u49 Z2895 49)⟩,⟨⟨Z357,Z4518,Z357,Z357⟩,⟨Z1393,(R Z5480 u127 127),Z1393,Z1393⟩,⟨(R u45 Z2301 45),Z6720,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z745 u16 16),(R (R Z4780 u72 72) u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5675 u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z7091,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3560⟩,⟨⟨(R u29 Z1044 29),(R (R Z5078 u36 36) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5980,Z1751,Z1751⟩,⟨Z2750,Z7513,Z2750,Z2750⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u24 24),(R Z5148 u36 36),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,(R Z6056 u24 24),Z1847,Z1847⟩,⟨Z2785,Z7559,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z206 1),(R Z4306 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),(R Z5341 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z6460 u24 24),Z2030,Z2030⟩,(R Z2994 u124 124)⟩,⟨⟨Z491,(R (R Z4588 u36 36) u127 127),Z491,Z491⟩,⟨(R u12 Z1419 12),(R Z5553 u43 43),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3359⟩,⟨⟨Z895,(R Z4826 u72 72),Z895,Z895⟩,⟨(R u29 Z1557 29),(R (R Z5742 u43 43) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),(R Z7203 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4047 u72 72) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1144,(R (R (R Z5202 u43 43) u79 79) u84 84),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6210,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2835 u127 127),(R Z7662 u24 24),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z268,(R Z4397 u43 43),Z268,Z268⟩,⟨Z1341,(R (R Z5404 u43 43) u84 84),Z1341,Z1341⟩,⟨Z2083,Z6512,Z2083,Z2083⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4703 u48 48),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5607 u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6950,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3455⟩,⟨⟨Z957,(R (R Z4858 u72 72) u127 127),Z957,Z957⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5803 u43 43),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),Z7312,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4187 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,(R Z5245 u79 79),Z1181,Z1181⟩,⟨Z1948,Z6362,Z1948,Z1948⟩,⟨(R u128 Z2875 128),Z7761,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z300,(R Z4466 u127 127),Z300,Z300⟩,⟨Z1368,(R Z5454 u36 36),Z1368,Z1368⟩,⟨Z2230,Z6656,Z2230,Z2230⟩,(R Z3180 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4764 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5646 u48 48) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z7022,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩,⟨⟨Z997,(R (R (R Z4897 u48 48) u72 72) u127 127),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5871 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2694 49),Z7495,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4236 u48 48) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1231,(R (R Z5280 u48 48) u79 79),Z1231,Z1231⟩,⟨(R u103 Z2008 103),Z6408,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4531 u43 43),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1400,(R (R Z5498 u43 43) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R Z6752 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4790 u72 72) u84 84),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1509 29),(R Z5696 u43 43),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R Z7107 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩,⟨⟨(R u93 Z1070 93),Z5093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z1756 106),Z5988,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2763,Z7519,Z2763,Z2763⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4012 u36 36) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z5155 u36 36),Z1128,Z1128⟩,⟨Z1854,(R Z6122 u24 24),Z1854,Z1854⟩,⟨Z2792,(R Z7576 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z233 65),Z4322,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,(R Z5359 u84 84),Z1315,Z1315⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z6472 u24 24),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R u60 Z3004 60)⟩,⟨⟨(R u106 Z503 106),(R Z4619 u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5572 u43 43) u48 48),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2357 109),Z6858,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3384⟩,⟨⟨Z907,(R (R Z4833 u48 48) u72 72),Z907,Z907⟩,⟨(R u29 Z1567 29),(R Z5759 u36 36),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),Z7207,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z5216 u43 43) u79 79),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6242,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2846,(R Z7682 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z282,(R Z4404 u48 48),Z282,Z282⟩,⟨Z1345,(R (R Z5410 u48 48) u84 84),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6520,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u12 Z567 12),Z4715,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R Z5613 u36 36),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6955,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3462⟩,⟨⟨Z962,(R (R Z4866 u36 36) u72 72),Z962,Z962⟩,⟨(R u80 Z1640 80),(R (R Z5810 u48 48) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2628,Z7317,Z2628,Z2628⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4203 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,(R (R Z5253 u48 48) u79 79),Z1186,Z1186⟩,⟨Z1962,Z6378,Z1962,Z1962⟩,⟨Z2879,Z7835,Z2879,Z2879⟩⟩,⟨⟨Z314,Z4478,Z314,Z314⟩,⟨Z1378,(R (R Z5467 u36 36) u43 43),Z1378,Z1378⟩,⟨(R Z2237 u108 108),Z6676,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4770 u72 72) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5657 u43 43),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),(R Z7056 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3512⟩,⟨⟨Z1004,(R (R Z5057 u79 79) u84 84),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7502 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3827⟩⟩,⟨⟨⟨Z141,(R Z4247 u79 79),Z141,Z141⟩,⟨(R Z1249 u84 84),(R (R Z5301 u43 43) u79 79),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2013 103),Z6428,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2946⟩,⟨⟨(R u1 Z408 1),(R Z4550 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z5508 u127 127),Z1404,Z1404⟩,⟨(R u109 Z2317 109),Z6793,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R (R Z4798 u72 72) u84 84) u127 127),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5701 u48 48) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R Z7116 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3589⟩,⟨⟨(R u93 Z1083 93),(R Z5101 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),Z6008,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨Z2770,Z7528,Z2770,Z2770⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5121 u43 43),Z1105,Z1105⟩,⟨(R u103 Z1798 103),Z6020,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2778,Z7537,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4262 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1254,(R (R Z5317 u36 36) u84 84),Z1254,Z1254⟩,⟨(R u103 Z2022 103),Z6444,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2964⟩,⟨⟨(R u65 Z447 65),(R (R Z4567 u36 36) u43 43),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5532 u36 36),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z6806 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4807 u43 43) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5713 u36 36),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z7147,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩⟩,⟨⟨⟨Z35,(R (R Z4027 u43 43) u72 72),Z35,Z35⟩,⟨Z1135,(R Z5179 u43 43),Z1135,Z1135⟩,⟨(R Z1865 u108 108),Z6180,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2816 103),(R Z7634 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z258,(R Z4345 u43 43),Z258,Z258⟩,⟨Z1327,(R (R Z5378 u36 36) u84 84),Z1327,Z1327⟩,⟨(R u103 Z2062 103),(R Z6482 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u12 Z513 12),(R Z4685 u43 43),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5579 u48 48),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6903,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3395⟩,⟨⟨(R Z931 u84 84),(R (R Z4844 u48 48) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R (R (R Z5778 u36 36) u43 43) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R Z7233 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z5230 u48 48) u79 79),Z1167,Z1167⟩,⟨Z1937,Z6280,Z1937,Z1937⟩,⟨(R (R Z2866 u24 24) u64 64),Z7706,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z293,Z4426,Z293,Z293⟩,⟨Z1354,(R Z5433 u36 36),Z1354,Z1354⟩,⟨(R u106 Z2182 106),Z6584,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z4751 u72 72) u79 79),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1485 93),Z5621,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),(R Z6971 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3489⟩,⟨⟨(R Z984 u84 84),(R (R Z4875 u72 72) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5855 u43 43) u48 48),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R Z2675 u124 124),Z7349,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4216 u36 36) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1195,(R (R Z5268 u36 36) u79 79),Z1195,Z1195⟩,⟨Z1972,Z6388,Z1972,Z1972⟩,Z2885⟩,⟨⟨(R u103 Z345 103),(R Z4511 u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1388,(R Z5475 u43 43),Z1388,Z1388⟩,⟨(R u45 Z2297 45),Z6694,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z4775 u72 72) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5670 u36 36),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z7086,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3536⟩,⟨⟨(R Z1014 u24 24),(R (R Z5063 u36 36) u79 79),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1735 u36 36),Z5974,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2746,(R Z7509 u24 24),Z2746,Z2746⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),(R Z5132 u43 43),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1809 103),Z6048,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2782,Z7543,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4294 u48 48) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R (R Z5330 u36 36) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),(R Z6452 u24 24),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2990⟩,⟨⟨Z465,(R Z4584 u36 36),Z465,Z465⟩,⟨Z1413,(R Z5547 u36 36),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z6821 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5721,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z7177,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4034 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R Z5192 u127 127),Z1140,Z1140⟩,⟨(R Z1869 u108 108),(R Z6188 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u103 Z2823 103),(R Z7639 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z263,Z4370,Z263,Z263⟩,⟨Z1333,(R (R Z5385 u48 48) u84 84),Z1333,Z1333⟩,⟨Z2070,Z6496,Z2070,Z2070⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z554,(R Z4694 u48 48),Z554,Z554⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5598 u36 36),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2382,(R Z6947 u24 24),Z2382,Z2382⟩,Z3451⟩,⟨⟨Z936,(R Z4850 u72 72),Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5785 u36 36) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7308 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4171 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1175,(R (R Z5241 u43 43) u79 79),Z1175,Z1175⟩,⟨Z1945,(R Z6356 u24 24),Z1945,Z1945⟩,⟨Z2872,Z7723,Z2872,Z2872⟩⟩,⟨⟨(R Z297 u72 72),(R Z4450 u48 48),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨(R (R u106 Z2186 106) u108 108),Z6620,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4759 u72 72),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1489 93),(R Z5639 u43 43),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6984,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨Z991,(R (R (R Z4893 u43 43) u72 72) u127 127),Z991,Z991⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5862 u43 43) u127 127),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7491,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4231 u43 43) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,(R (R Z5275 u36 36) u79 79),Z1199,Z1199⟩,⟨(R u103 Z2004 103),(R Z6402 u24 24),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u49 Z2902 49)⟩,⟨⟨Z360,Z4519,Z360,Z360⟩,⟨Z1394,(R (R Z5494 u43 43) u48 48),Z1394,Z1394⟩,⟨(R u45 Z2303 45),(R Z6736 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4782 u72 72) u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),Z5676,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z7092,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3561⟩,⟨⟨(R u29 Z1050 29),(R (R Z5082 u43 43) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u106 Z1752 106),(R Z5982 u24 24),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2751,Z7514,Z2751,Z2751⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4009 u36 36) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,(R (R Z5151 u36 36) u43 43),Z1122,Z1122⟩,⟨Z1848,Z6060,Z1848,Z1848⟩,⟨Z2786,Z7561,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4310 u84 84) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R (R Z5342 u36 36) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,(R Z6462 u24 24),Z2046,Z2046⟩,Z2999⟩,⟨⟨(R u106 Z492 106),(R Z4599 u43 43),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u60 Z1420 60),(R Z5554 u48 48),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2338 45),Z6840,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3372⟩,⟨⟨Z900,(R (R Z4828 u36 36) u72 72),Z900,Z900⟩,⟨(R u29 Z1564 29),(R Z5749 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),Z7204,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4122 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1145,(R (R (R Z5203 u48 48) u79 79) u84 84),Z1145,Z1145⟩,⟨(R u109 Z1905 109),Z6214,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2840,(R Z7665 u24 24),Z2840,Z2840⟩⟩,⟨⟨Z269,(R Z4398 u43 43),Z269,Z269⟩,⟨Z1342,(R (R Z5406 u43 43) u84 84),Z1342,Z1342⟩,⟨(R (R Z2107 u42 42) u43 43),Z6514,(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4704 u48 48),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5608 u36 36),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6951,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3456⟩,⟨⟨Z958,(R (R Z4859 u36 36) u72 72),Z958,Z958⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5805 u43 43),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),Z7314,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4190 u79 79) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1182,(R (R Z5248 u36 36) u79 79),Z1182,Z1182⟩,⟨Z1949,Z6368,Z1949,Z1949⟩,⟨Z2876,Z7789,Z2876,Z2876⟩⟩,⟨⟨Z302,(R Z4467 u127 127),Z302,Z302⟩,⟨Z1369,Z5455,Z1369,Z1369⟩,⟨Z2233,Z6660,Z2233,Z2233⟩,(R Z3181 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4767 u72 72) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5648,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z7029,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3508⟩,⟨⟨Z998,(R Z4899 u72 72),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5874,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z7498,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4238 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,(R Z5281 u79 79),Z1236,Z1236⟩,⟨(R u103 Z2009 103),Z6416,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4534 u48 48),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1401,(R Z5499 u48 48),Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6753,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R (R Z4793 u43 43) u72 72) u84 84),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5697 u43 43) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2529 49),(R Z7110 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨(R u93 Z1076 93),(R Z5096 u43 43),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z5996,Z1761,Z1761⟩,⟨Z2764,Z7520,Z2764,Z2764⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4014 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,(R (R Z5156 u36 36) u127 127),Z1131,Z1131⟩,⟨Z1856,(R Z6124 u24 24),Z1856,Z1856⟩,⟨Z2796,Z7580,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z239 65),Z4326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,(R (R Z5363 u36 36) u84 84),Z1316,Z1316⟩,⟨(R u103 Z2057 103),(R Z6474 u24 24),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u106 Z504 106),(R (R Z4674 u43 43) u48 48),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u12 Z1425 12),(R Z5573 u43 43),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2358 109),Z6876,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3385⟩,⟨⟨Z908,(R (R Z4837 u72 72) u127 127),Z908,Z908⟩,⟨(R u29 Z1568 29),(R (R Z5760 u36 36) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z7209,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4146,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,(R (R Z5217 u48 48) u79 79),Z1160,Z1160⟩,⟨Z1924,(R Z6246 u24 24),Z1924,Z1924⟩,⟨Z2852,(R Z7683 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z283,Z4406,Z283,Z283⟩,⟨Z1347,(R (R (R Z5411 u48 48) u84 84) u127 127),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u12 Z568 12),(R Z4718 u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1470 29),(R Z5615 u36 36),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),Z6956,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩,⟨⟨Z979,(R (R (R Z4867 u36 36) u72 72) u127 127),Z979,Z979⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5812,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u60 Z2639 60),Z7318,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4206 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,(R Z5254 u79 79),Z1187,Z1187⟩,⟨Z1963,Z6380,Z1963,Z1963⟩,⟨(R u128 Z2880 128),Z7844,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z317,(R Z4490 u43 43),Z317,Z317⟩,⟨Z1380,(R (R Z5468 u36 36) u48 48),Z1380,Z1380⟩,⟨(R Z2238 u108 108),Z6678,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3209⟩,⟨⟨Z671,(R (R Z4771 u72 72) u79 79),Z671,Z671⟩,⟨(R u93 Z1497 93),(R Z5663 u36 36),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z7082,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩,⟨⟨Z1005,(R Z5058 u79 79),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5962,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R Z7503 u24 24),Z2731,Z2731⟩,Z3829⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4250 u79 79) u127 127),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5302 u43 43) u79 79) u127 127),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2015 103),Z6430,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u1 Z415 1),(R Z4551 u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1405,(R Z5511 u36 36),Z1405,Z1405⟩,⟨(R u109 Z2318 109),(R Z6794 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3321⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4800 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),(R Z5704 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),Z7120,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3591⟩,⟨⟨Z1091,(R Z5105 u36 36),Z1091,Z1091⟩,⟨(R (R Z1788 u36 36) u39 39),Z6010,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2772,Z7529,Z2772,Z2772⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25964 ok25964)
