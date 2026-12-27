import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s37732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 134156391448608) (lf 57349)) (node (lf 1302683) (lf 8264925054926368129048) (lf 1302683) (lf 1302683)) (node (lf 833265998702641304) (lf 8265105227498765598796) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123159866687640) (lf 1071938084301602824) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 40134926082057) (lf 878287699444989976) (lf 1153029269094957112) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 7379508363183486566428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 738675560972320788) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214430691536) (lf 9076861008551869251592) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11745222795) (lf 1008893184392585246) (lf 8707908146763358076998) (lf 11745222795)) (node (lf 486421748125040652) (lf 8265060166213724373022) (lf 486421748125040652) (lf 486421748125040652)) (node (lf 8560262142083443769480) (lf 891802890870751259) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860201) (lf 1071939184618553364) (lf 860201) (lf 860201))) (node (node (lf 87421443301523) (lf 1008918477656555596) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 9298167914032467279916) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045637) (lf 1130522267014070342) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 140753461493782) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335443) (lf 3260685) (lf 1071957877390245924) (lf 1335443)) (node (lf 8117414155484147122316) (lf 7896107267041817853976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 936833943771676680) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1107960283042938888) (lf 2056415) (lf 2056415))) (node (node (lf 13490135177) (lf 107212584943640) (lf 8707908139066776682552) (lf 13490135177)) (node (lf 1384489) (lf 918820091528314908) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 1130537656821645332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 8560117989505461846028) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 1071984268622495824) (lf 1204243)) (node (lf 3154460686) (lf 810740297540993064) (lf 3154460686) (lf 3154460686)) (node (lf 130305886871749) (lf 1130511269750145062) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1153022669609173012) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 1135030259721961539) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 8265042160611307880494) (lf 30239992635415) (lf 30239992635415)) (node (lf 396364601467912214) (lf 130855843004443) (lf 396364601467912214) (lf 396364601467912214)) (node (lf 7986667575) (lf 140748628738080) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 7969930278730879074340) (lf 11074084997)) (node (lf 2214846489) (lf 6641539521041959993372) (lf 2214846489) (lf 2214846489)) (node (lf 8389107757) (lf 738675560435449868) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 8560117987306438590472) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143932939) (lf 783715955829489692) (lf 8707755023276515573828) (lf 42333143932939)) (node (lf 11342766217) (lf 7895963155152276619294) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 1107970730551590934) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 6051207674188580175886) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 900818886352986164) (lf 9003074076237361938520) (lf 46732801155093)) (node (lf 11678351528) (lf 963862685006069800) (lf 11678351528) (lf 11678351528)) (node (lf 5033746447) (lf 140754334040102) (lf 5033746447) (lf 5033746447)) (node (lf 139104127590573) (lf 891795194289324054) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619751945) (lf 6420178589958019465240) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 900818887158333492) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1062977065811017832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986683961) (lf 1098986069003108384) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 140753461608484) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 6715389547731715719196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 491552) (lf 738668406630473742) (lf 491552) (lf 491552)) (node (lf 53332488683600) (lf 1071965572092706824) (lf 53332488683600) (lf 53332488683600))) (node (node (lf 11611119757) (lf 1008913529384468508) (lf 9076843027138708570180) (lf 11611119757)) (node (lf 1400875) (lf 7527082316872943042590) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 127553751547936) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 9076536752677232869390) (lf 6912794663) (lf 6912794663))) (node (node (lf 702645114753925252) (lf 918844280247222339) (lf 1108016366055506028) (lf 702645114753925252)) (node (lf 31339638464533) (lf 7379517379178834346028) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 936856485035114564) (lf 14027432137) (lf 14027432137)) (node (lf 884840) (lf 7674674279463350894614) (lf 884840) (lf 884840))) (node (node (lf 119309428007063) (lf 8264898033328603856920) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655849) (lf 8265042165009354391606) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332425) (lf 138005085798516) (lf 53332287332425) (lf 53332287332425)) (node (lf 68726725247036) (lf 140751447654432) (lf 68726725247036) (lf 68726725247036))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 140753863868448) (lf 1106053)) (node (lf 18143888187405) (lf 7527082313574408159256) (lf 18143888187405) (lf 18143888187405)) (node (lf 499755) (lf 1135030259721961556) (lf 499755) (lf 499755)) (node (lf 761939) (lf 7305586267904576503816) (lf 761939) (lf 761939))) (node (node (lf 79791760605869319544422404) (lf 774708756306296856) (lf 9076689898154307928120) (lf 79791760605869319544422404)) (node (lf 100617059377319) (lf 8264952078723155656732) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 882790749048438804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 140753461379080) (lf 843843) (lf 843843))) (node (node (lf 783713206178758790) (lf 1135014319085289502) (lf 9003074066341757288518) (lf 783713206178758790)) (node (lf 130303739125901) (lf 1134993975838146590) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 936838892849070116) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 1044916484389994516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985504407) (lf 117653516222531) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 810743596075876398) (lf 134702322458773) (lf 134702322458773)) (node (lf 3394597273064513765396) (lf 1130533262130511942) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 139104664576181) (lf 936838887815544864) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 3244303) (lf 7674728330355460833316) (lf 872488965)) (node (lf 17594266632206) (lf 7896125281440327368728) (lf 17594266632206) (lf 17594266632206)) (node (lf 2056363) (lf 1130531058946473992) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 7674584199774221926408) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 1008895936929988632) (lf 1153049060304551992) (lf 1138699)) (node (lf 31338833174537) (lf 963856087936303132) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 137998775877654) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 8560226075896518934540) (lf 1990819) (lf 1990819))) (node (node (lf 5570224147) (lf 819749701120606252) (lf 9076861048134287851600) (lf 5570224147)) (node (lf 16040452267) (lf 7527091329569755938856) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 1130517866820010022) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 1071965572898013204) (lf 8389501035) (lf 8389501035))) (node (node (lf 7896026205551489900678) (lf 6346382606463792283672) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 9298077843139431333934) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 140754334384208) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 972878680487821344) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 9002947946860493013028) (lf 13221601413)) (node (lf 6509830169) (lf 711654508668895260) (lf 6509830169) (lf 6509830169)) (node (lf 16980091061) (lf 936833944040112140) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1153022668803866632) (lf 16980386013) (lf 16980386013))) (node (node (lf 9887652997285959254020) (lf 900809546141335580) (lf 7969930296323065118788) (lf 9887652997285959254020)) (node (lf 128104447402121) (lf 7379472335485979164702) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 90170355646496) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 1107963581577822222) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980732527781374738436) (lf 963869282075697204) (lf 1108016364713328728) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 6641611587432091074604) (lf 12282405043) (lf 12282405043)) (node (lf 4966629390) (lf 1130522266074546232) (lf 4966629390) (lf 4966629390)) (node (lf 1135037413930598572) (lf 130851950297110) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 48929945329673) (lf 7526983234382605828120) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 918833285667848244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1130537662458789992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7047159865) (lf 972886377069330464) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 1153022670817132582) (lf 9597689991)) (node (lf 99517413531813) (lf 7895981168451274506268) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1130511268139532302) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 8707800026287440527368) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479093893) (lf 810737553727979550) (lf 1153051260133146692) (lf 112710479093893)) (node (lf 11745468587) (lf 9297969747952281223198) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 15972171803) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1071964472983715854) (lf 15638257831) (lf 15638257831))) (node (node (lf 810733705035423876) (lf 963880282359513160) (lf 1153056760375722092) (lf 810733705035423876)) (node (lf 4279914871868140961812) (lf 9297978762848117375020) (lf 4279914871868140961812) (lf 4279914871868140961812)) (node (lf 5839167571) (lf 1044942876092203076) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1071964473520586774) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007049) (lf 7379472332187444281368) (lf 119309428007049) (lf 119309428007049)) (node (lf 466997) (lf 1008906378532257846) (lf 466997) (lf 466997)) (node (lf 48933972287513) (lf 17181925614) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104664527037) (lf 1098997064119549984) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 7674593222366639472676) (lf 1597573)) (node (lf 3394471143134332141588) (lf 9297969744653746339864) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 1548467) (lf 747682759421771784) (lf 1548467) (lf 1548467)) (node (lf 50583038410778) (lf 747672307484590088) (lf 50583038410778) (lf 50583038410778))) (node (node (lf 13490004103) (lf 900803493189935128) (lf 9076734934150581715000) (lf 13490004103)) (node (lf 127004935774343) (lf 819740899725983772) (lf 127004935774343) (lf 127004935774343)) (node (lf 5839069255) (lf 1130522263658627092) (lf 5839069255) (lf 5839069255)) (node (lf 1925349) (lf 936825693675978764) (lf 1925349) (lf 1925349))) (node (node (lf 1171593) (lf 900812289283219496) (lf 140753461887046) (lf 1171593)) (node (lf 12684992653) (lf 7527046293573482151976) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 1062939682415673380) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 7305649324896429572116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782161559) (lf 138549404860500) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 7379517380278345973806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 4280059004650550493204) (lf 1130538759688732742) (lf 4280059004650550493204) (lf 4280059004650550493204)) (node (lf 138554908754100) (lf 1107975676205760544) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 9076680879959936892964) (lf 1409392645)) (node (lf 855771350710796430) (lf 1008889885857841176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499765) (lf 138004682309640) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 6789149491433807593480) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 1134990677303123992) (lf 1108016362565845048) (lf 9597722763)) (node (lf 57728185999397) (lf 9298122869240100470812) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 1130504671606538262) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 9076770938758344933388) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161191059) (lf 963864884029186092) (lf 1153055658985029712) (lf 14161191059)) (node (lf 12819226767) (lf 900812290088566824) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 1130531060959739942) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 1071975468502810644) (lf 8389501005) (lf 8389501005))) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 9298122879135705120814) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1130533263338471512) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1107986671322202144) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 1071975469576552484) (lf 7231862348606289805445)) (node (lf 352291) (lf 6641584557038233780252) (lf 352291) (lf 352291)) (node (lf 1135011022027194524) (lf 1062934733606715404) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980353181) (lf 8560172030501967134728) (lf 16980353181) (lf 16980353181))) (node (node (lf 10537246859) (lf 918841536836894748) (lf 8560262135479863541828) (lf 10537246859)) (node (lf 101716168319113) (lf 8264916051025648255006) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 101165472088096) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 7231862345302922264590) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657363) (lf 1135006073083625524) (lf 1153056759033544792) (lf 86321931657363)) (node (lf 16308920467) (lf 8264925065921484406828) (lf 16308920467) (lf 16308920467)) (node (lf 663629) (lf 1130533261190987832) (lf 663629) (lf 663629)) (node (lf 1135037413527748780) (lf 7305649325995941199894) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 48932092911641) (lf 9297870665461944008728) (lf 48932092911641) (lf 48932092911641)) (node (lf 9076653868811560468630) (lf 1008905279020630068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 140754334580840) (lf 48934106603593) (lf 48934106603593)) (node (lf 63778654453816) (lf 1107994367903711264) (lf 63778654453816) (lf 63778654453816)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 8707908129171172032550) (lf 10134610055)) (node (lf 125906229502117) (lf 6715398554930970476572) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1044920335231418382) (lf 1663171) (lf 1663171)) (node (lf 141302345474265) (lf 8707836055084459556872) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1171471) (lf 918841536971112478) (lf 7969930297422576746566) (lf 1171471)) (node (lf 15772016811) (lf 8264961087021922041886) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 135247849324571) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781959) (lf 8707908115977032499214) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836371475) (lf 1008916280780783688) (lf 47830836371475) (lf 47830836371475)) (node (lf 99517816152213) (lf 8265042159511796252716) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 138004682801220) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 8707800033984021921814) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 8264916047727113371672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 466969) (lf 8265060189303468556360) (lf 466969) (lf 466969)) (node (lf 5973286937) (lf 140753998405750) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513899808129212) (lf 130857453813792) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 7305739405685070168100) (lf 1597575)) (node (lf 846763051944411276) (lf 7896026202248525037592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 972852292208558088) (lf 2056413) (lf 2056413))) (node (node (lf 10268778629) (lf 918817891968114712) (lf 1071975470918729784) (lf 10268778629)) (node (lf 8486322024707362447522) (lf 900805693018800156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 1130533258775068692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 140746883858444) (lf 1925351) (lf 1925351))) (node (node (lf 14026907785) (lf 918841537642201128) (lf 1071975472529342544) (lf 14026907785)) (node (lf 8707709974640019669132) (lf 8264925063722461151272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 140754334023716) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8560117993903508357140) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 1008923977362178134) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 8264961095818015064110) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1044949473161969744) (lf 48934106488855) (lf 48934106488855)) (node (lf 974963) (lf 1044926379994693664) (lf 974963) (lf 974963)))) (node (node (node (lf 4630683653) (lf 3244321) (lf 8707755005684329529380) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 9298167903037351002136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 140754333794312) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1071947979906400264) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624270987) (lf 878288799225069596) (lf 1153056756886061112) (lf 13624270987)) (node (lf 11342766245) (lf 6715371534432717832222) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964745) (lf 1062934734277804054) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 140753461411852) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 9003056061838852423768) (lf 1220629)) (node (lf 8781505959233624260750) (lf 918826688598081576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1130537658029604902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 140753461477396) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31338296188951) (lf 8264843990133075312664) (lf 31338296188951) (lf 31338296188951)) (node (lf 135802102669463) (lf 7896026217641687826484) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1108004265991782488) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913369) (lf 972885277557686304) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 9076843009546522525732) (lf 2617319431)) (node (lf 1400995) (lf 7895963154052764991516) (lf 1400995) (lf 1400995)) (node (lf 105015575691422) (lf 1130537656284774412) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269340830) (lf 7674737322161552801800) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 112710479093899) (lf 963856087936163868) (lf 1153040265016705092) (lf 112710479093899)) (node (lf 15637881001) (lf 8264925058224903012382) (lf 15637881001) (lf 15637881001)) (node (lf 119311039013063) (lf 138001997414432) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274567) (lf 8560027918612425900046) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339658901) (lf 1008906378532118582) (lf 140753462165608) (lf 99516339658901)) (node (lf 31339638579221) (lf 810742496564248620) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 1130538758749208632) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040935598) (lf 1071946881334280214) (lf 16040935598) (lf 16040935598))) (node (node (lf 101715094462613) (lf 6715371531134182948888) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655861) (lf 9298167918430513791028) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 1108015258624950299) (lf 6510288983) (lf 6510288983)) (node (lf 2072701) (lf 1062963868517138464) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 7674728341350577111096) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 7895990175650529263644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 138004682358798) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 1071984263790657544) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154239495) (lf 963859941058854942) (lf 8560262136579375169606) (lf 3154239495)) (node (lf 59926403915789) (lf 8265042151815214858270) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 17181925408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 675621310113693716) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 112155823800387) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 9298077842039919706156) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 140754334285892) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 8707908120375079010326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 7379481339386699038744) (lf 253979) (lf 253979)) (node (lf 101717107875993) (lf 8265105225299742343240) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441666201) (lf 5534689829625983565832) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249042656) (lf 130857722282016) (lf 17249042656) (lf 17249042656)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 135255903092768) (lf 155653)) (node (lf 1269907) (lf 9297942723055982067736) (lf 1269907) (lf 1269907)) (node (lf 101717040758936) (lf 9298167931624653324364) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311374549144) (lf 675614713043927048) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 9740061028098481635332) (lf 734173610880778264) (lf 7674737348549831868472) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 7527082315773431414812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 747682760227078164) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1153051256106614792) (lf 843877) (lf 843877))) (node (node (lf 10671480967) (lf 1008913529518686238) (lf 1071984267951407174) (lf 10671480967)) (node (lf 11611234469) (lf 9298077834343338311710) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443753096) (lf 891802896575283236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 828743699054985236) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615582834835) (lf 1008918473160097859) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 6715425586424339398702) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 1044943975603830854) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 747687700647411744) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 3326221) (lf 9076626836764408348708) (lf 1597587)) (node (lf 1302559) (lf 8265042148516679974936) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 1130517864806744072) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 140746615422984) (lf 1826971) (lf 1826971))) (node (node (lf 13490266249) (lf 963859940656201752) (lf 1071984267011883064) (lf 13490266249)) (node (lf 31338833174565) (lf 7896125283639350624284) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 140747891441684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 1071957875779633164) (lf 1925315) (lf 1925315))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 9076843033735778336848) (lf 1543675923)) (node (lf 3154427918) (lf 8264952085320225423400) (lf 3154427918) (lf 3154427918)) (node (lf 130305886871693) (lf 891803996086911014) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1071964473386369044) (lf 15772246187) (lf 15772246187))) (node (node (lf 7895918115861830975622) (lf 1135030264486920288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 918829987132964910) (lf 65424633159703) (lf 65424633159703)) (node (lf 531473140380483606) (lf 138004682899536) (lf 531473140380483606) (lf 531473140380483606)) (node (lf 7986896951) (lf 882806686598234144) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 8560226089090658467876) (lf 13221568645)) (node (lf 6509830175) (lf 6715326497336932417564) (lf 6509830175) (lf 6509830175)) (node (lf 8389107741) (lf 1130504670935449612) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 8707691939896383438856) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888517) (lf 810737553593761820) (lf 1071965576119238724) (lf 24740957888517)) (node (lf 15637749927) (lf 8264898036627138740254) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745221) (lf 1130538756467507222) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 738668406630514702) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801187861) (lf 900827139937992756) (lf 9076861052532334362712) (lf 46732801187861)) (node (lf 1466419) (lf 1008898681950863400) (lf 1466419) (lf 1466419)) (node (lf 5369315398) (lf 1130511270958104632) (lf 5369315398) (lf 5369315398)) (node (lf 130307497500845) (lf 936831191234117654) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31338296188949) (lf 6641539518842936737816) (lf 31338296188949) (lf 31338296188949)) (node (lf 135802505322647) (lf 7896107282434980642868) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 1130533264412213352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597337) (lf 1107993268392067104) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 7379472334386467536924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 458784) (lf 738675560569667598) (lf 458784) (lf 458784)) (node (lf 53332488683552) (lf 1153030365385375752) (lf 53332488683552) (lf 53332488683552))) (node (node (lf 13758603405) (lf 1134996726765027356) (lf 1153049061109858372) (lf 13758603405)) (node (lf 3154485291) (lf 810734799982854174) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 138004279394336) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1071947980309053454) (lf 16040927463) (lf 16040927463))) (node (node (lf 810733705035423890) (lf 918844288233209928) (lf 140753462198380) (lf 810733705035423890)) (node (lf 64325255864357) (lf 7527091331768779194412) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 1130517868833275972) (lf 15101206733) (lf 15101206733)) (node (lf 884816) (lf 1071957876450721814) (lf 884816) (lf 884816))) (node (node (lf 101715094446217) (lf 6420241640352802766872) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 9298059833138968330294) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 138005220016246) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719085) (lf 1044953867785797664) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 140753998102560) (lf 1138821)) (node (lf 51129505521677) (lf 810731501447970840) (lf 51129505521677) (lf 51129505521677)) (node (lf 417835) (lf 9298167937122211463254) (lf 417835) (lf 417835)) (node (lf 761931) (lf 7969669054559328321544) (lf 761931) (lf 761931))) (node (node (lf 9740205152083657170950) (lf 774702703288090648) (lf 7969930289725995352120) (lf 9740205152083657170950)) (node (lf 96218610196615) (lf 9297969746852769595420) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026930679425286276) (lf 891797948303196180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843811) (lf 6051171644292049518604) (lf 843811) (lf 843811))) (node (node (lf 9597722761) (lf 774711505823563816) (lf 9076861042636729712710) (lf 9597722761)) (node (lf 12684992677) (lf 9298122870339612098590) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 1130517866685792292) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 130851816079380) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171548823) (lf 117660831105108) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 7896017207143898185774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 4280059004650550607892) (lf 130855172530246) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 139104664461493) (lf 1044925280483049504) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 7969876235535350530084) (lf 1409359877)) (node (lf 17044175241230) (lf 8265060162915189489688) (lf 17044175241230) (lf 17044175241230)) (node (lf 2056347) (lf 1062934733338279944) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 8560027915313891016712) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 1008889885857701912) (lf 1071986466035171384) (lf 1006739467)) (node (lf 57728185999399) (lf 1008892084881096732) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 738675561106538518) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 1071971069919363084) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3025491222364862709779) (lf 900814488306475052) (lf 1153051260938453072) (lf 3025491222364862709779)) (node (lf 12819226791) (lf 7896026211044618059816) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 972868789379727398) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742797) (lf 8560226080294565445652) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026205551422750854) (lf 6420169582758764707864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 963865983540953134) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 1044953871208480856) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 1044936275599491104) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 9076734923155465437220) (lf 11074183301)) (node (lf 10625756950164884652056) (lf 7895918118056491204636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12684992669) (lf 1130517865075179532) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989))) (node (node (lf 9887797112474035109892) (lf 900805692213452828) (lf 8560226106682844512324) (lf 9887797112474035109892)) (node (lf 12416524453) (lf 7527046288075924013086) (lf 12416524453) (lf 12416524453)) (node (lf 48933703852041) (lf 91269867290656) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 140747018076174) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237074) (lf 963877534721294388) (lf 140753462034520) (lf 83418980840616371656237074)) (node (lf 12148170899) (lf 6715398563727063498796) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1044936279022436408) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 1098960780235374614) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846101) (lf 711652309645639704) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 7896125296833490157620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1108013062084804712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 64878971519064) (lf 1044943972181000224) (lf 64878971519064) (lf 64878971519064)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1071964474594328614) (lf 10134560903)) (node (lf 99517145063557) (lf 8264916049926136627228) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 891797947900542990) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 1071971069650927624) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112711552835717) (lf 900806791725080606) (lf 140753461870660) (lf 112711552835717)) (node (lf 11611234443) (lf 7527091324072197799966) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 15973179424) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1071971070053580814) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 963880277192015939) (lf 140753864867956) (lf 1237015)) (node (lf 101716973740197) (lf 7527172396562072010796) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718215763) (lf 1130531062973005892) (lf 7718215763) (lf 7718215763)) (node (lf 531488535422320690) (lf 9076680872263355498518) (lf 531488535422320690) (lf 531488535422320690))) (node (node (lf 828746454143238280) (lf 7527046284777389129752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 8265105215404137693238) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 1130538762775740532) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 1108004263508508704) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 7969741127546529169444) (lf 1138823)) (node (lf 3394471143134332141580) (lf 7379517368183718068248) (lf 3394471143134332141580) (lf 3394471143134332141580)) (node (lf 1548459) (lf 1130494775062216712) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 828737101985218568) (lf 1827037) (lf 1827037))) (node (node (lf 92919001325703) (lf 900803493190197272) (lf 1153035866164822072) (lf 92919001325703)) (node (lf 100617059360903) (lf 7896026204447548293148) (lf 100617059360903) (lf 100617059360903)) (node (lf 6912811079) (lf 1044920335634071572) (lf 6912811079) (lf 6912811079)) (node (lf 1990885) (lf 1062926485121400844) (lf 1990885) (lf 1990885))) (node (node (lf 14026924169) (lf 900827139132686376) (lf 1153056757825585222) (lf 14026924169)) (node (lf 15906349229) (lf 8264916056523206393896) (lf 15906349229) (lf 15906349229)) (node (lf 59928820162629) (lf 130852890828836) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541313192) (lf 7674584206371291693076) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 100615985488019) (lf 138546787287107) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 7527091332868290822190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 140750777180230) (lf 1761367) (lf 1761367)) (node (lf 134706416615604) (lf 140748494503968) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2483134469) (lf 3211543) (lf 7674737337554715590692) (lf 2483134469)) (node (lf 999886538786652302) (lf 1134990677303263256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499757) (lf 1130537656016338952) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 1135014318682636312) (lf 140753461772344) (lf 11476770955)) (node (lf 57727112224777) (lf 9298167905236374257692) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 1130512368188047382) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 1153040261258608652) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 1153056758496673872) (lf 12013723795)) (node (lf 16040583343) (lf 7896107275837910876200) (lf 16040583343) (lf 16040583343)) (node (lf 8707800064226900869260) (lf 1062940781927301158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 1071984264595963924) (lf 8389500973) (lf 8389500973))) (node (node (lf 31337759301653) (lf 7526974227183351070744) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505339063) (lf 9298167915131978907694) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 130856379940891) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 140749836845088) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1105927) (lf 3195205) (lf 9002983975657512042532) (lf 1105927)) (node (lf 417827) (lf 7379454319987958022172) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 1130533258238197772) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 8707745983091911983112) (lf 15101321431) (lf 15101321431))) (node (node (lf 11610988683) (lf 89620667334684) (lf 8707836088069808390212) (lf 11610988683)) (node (lf 128105521160357) (lf 9297933719155262193694) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 107762541953056) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 7305649321597894688782) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 1135014320561684532) (lf 9076861061328427384936) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 9297942734051098345516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 130854233006136) (lf 6510223433) (lf 6510223433)) (node (lf 16040935654) (lf 7674584207470803320854) (lf 16040935654) (lf 16040935654))) (node (node (lf 48932092846089) (lf 6346436649659320827928) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 1135006070466052148) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 130857722667116) (lf 5973401685) (lf 5973401685)) (node (lf 2072827) (lf 140750776483872) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1153049059096592422) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 7379481341585722294300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 1130531059349127182) (lf 1728707) (lf 1728707)) (node (lf 141302345474257) (lf 1071975467697504264) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 25840603750411) (lf 89620801552414) (lf 8560226107782356140102) (lf 25840603750411)) (node (lf 15771984011) (lf 7527172388865490616350) (lf 15771984011) (lf 15771984011)) (node (lf 119311039013001) (lf 135250333057056) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 9003074035555431710734) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832446984211) (lf 1135017065582231619) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322573477) (lf 9298059827641410191404) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 1130537660042870852) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 1071971070590451734) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850651272) (lf 9297933715856727310360) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825541145) (lf 963880277192114248) (lf 3825541145) (lf 3825541145)) (node (lf 103971162662587912732344344) (lf 140754334695542) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9335178535360133824700) (lf 1099005860212703264) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 7674674287159932289060) (lf 1204363)) (node (lf 990878240020267148) (lf 8264961083723387158552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1044909887320227848) (lf 1810587) (lf 1810587))) (node (node (lf 13490004101) (lf 918841536568459288) (lf 9002983986652628320312) (lf 13490004101)) (node (lf 8486285992611741450374) (lf 7896107269240841109532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 130852286791700) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 7305649320498383061004) (lf 1990887) (lf 1990887))) (node (node (lf 1712269) (lf 92369916166184) (lf 9076770976141740277840) (lf 1712269)) (node (lf 1433647) (lf 6715425583125804515368) (lf 1433647) (lf 1433647)) (node (lf 3984911095072614334532) (lf 828753601303609382) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 15906726091) (lf 1071957876316504084) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 1135024762163740739) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 7527172397661583638574) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1130531063778312272) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896951) (lf 130853024088096) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630814725) (lf 3277089) (lf 1071965573971755044) (lf 4630814725)) (node (lf 18144022470681) (lf 6198817663272125448220) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094074909) (lf 1130484879725854732) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1153012773199069192) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624500363) (lf 756694358065217564) (lf 7674737355146901635140) (lf 13624500363)) (node (lf 101716168335525) (lf 7379454321087469649950) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 130852286808086) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 9076897039547911536652) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801122323) (lf 1008901980485607470) (lf 9076843038133824847960) (lf 46732801122323)) (node (lf 1433773) (lf 7896125290236420390952) (lf 1433773) (lf 1433773)) (node (lf 5436432455) (lf 1107976778201088038) (lf 5436432455) (lf 5436432455)) (node (lf 139104127639725) (lf 1153055654958497812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48930482233367) (lf 9297861658262689251352) (lf 48930482233367) (lf 48930482233367)) (node (lf 100617327796375) (lf 8264961099116549947444) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 1130538760896692312) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 1044942872669356064) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 1153049058962374692) (lf 4764803079)) (node (lf 1466531) (lf 8264898035527627112476) (lf 1466531) (lf 1466531)) (node (lf 4094107681) (lf 1107970729880502284) (lf 4094107681) (lf 4094107681)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 8707908145663846449220) (lf 10537246853)) (node (lf 15637749897) (lf 9297942726354516951070) (lf 15637749897) (lf 15637749897)) (node (lf 128107132035271) (lf 114359611818016) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8707601871202370748430) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190661) (lf 1008913531129298998) (lf 9076897090125446414440) (lf 99516071190661)) (node (lf 64325255864371) (lf 7896017206044386557996) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 140754334187576) (lf 5436448841) (lf 5436448841)) (node (lf 16040902830) (lf 7305658333195195957270) (lf 16040902830) (lf 16040902830))) (node (node (lf 119307280507029) (lf 7379454317788934766616) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825655849) (lf 7527172402059630149686) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348761) (lf 1108015261108060268) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727262249052) (lf 130855843004448) (lf 68727262249052) (lf 68727262249052)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 8560172056890246201400) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 8264925057125391384604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 140754333843470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 9076842994153359736840) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3154370575) (lf 963857187447791646) (lf 8707836089169320017990) (lf 3154370575)) (node (lf 270240719472721932) (lf 9298059819944828796958) (lf 270240719472721932) (lf 270240719472721932)) (node (lf 7969930299079227113608) (lf 747687708499165220) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860263) (lf 6789077440436839301140) (lf 860263) (lf 860263))) (node (node (lf 84023517438318590189256710) (lf 112163272949836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859493557) (lf 963864884029325356) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 936857584546742342) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1071984264730181654) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 7527055291976643887128) (lf 221203) (lf 221203)) (node (lf 101716973658265) (lf 9298167929425630068808) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622395033) (lf 666607513789169672) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249042656) (lf 1099008059235991584) (lf 17249042656) (lf 17249042656)))))) (node (node (node (node (node (lf 155659) (lf 3195139) (lf 17181818912) (lf 155659)) (node (lf 1269899) (lf 6715425574329711493144) (lf 1269899) (lf 1269899)) (node (lf 101716906541208) (lf 1008923970718318676) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905540248) (lf 6124994647185017716744) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9740205143286557491204) (lf 878288798956634136) (lf 8560181064089500958776) (lf 9740205143286557491204)) (node (lf 88859811120682653817520134) (lf 810733700471226396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878649893058) (lf 1130494775867523092) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 827459) (lf 1099009160089862152) (lf 827459) (lf 827459))) (node (node (lf 11745222791) (lf 1134996726899245086) (lf 9076843028238220197958) (lf 11745222791)) (node (lf 11611234445) (lf 963857187447930910) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 1130512369127571492) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 936830091722489876) (lf 7047028777) (lf 7047028777))) (node (node (lf 118207768879251) (lf 1008918479804039244) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859460773) (lf 7379508373079091216430) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 1130531063107223622) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 828752495148040224) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 1153022670682914852) (lf 7158066364012550996100)) (node (lf 18144022421519) (lf 9298059816646293913624) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056371) (lf 1130522262853320712) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715))) (node (node (lf 110512261243017) (lf 963853888912908312) (lf 9003056044246666379320) (lf 110512261243017)) (node (lf 22542605918217) (lf 8265060165114212745244) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 140754333892628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 9076626823570268815372) (lf 1925283) (lf 1925283))) (node (node (lf 3422724115) (lf 1135014319756378152) (lf 1153049061915164752) (lf 3422724115)) (node (lf 11745452199) (lf 9297969753449839362088) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301381) (lf 1130512369261789222) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 1153029266679037972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026205551489900690) (lf 5829873772398985314328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 531455546046693414) (lf 7896125293534955274286) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 531472590289027094) (lf 1130537660848177232) (lf 531472590289027094) (lf 531472590289027094)) (node (lf 7986667575) (lf 891813885987192864) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 8707800041680603316260) (lf 10000375941)) (node (lf 2214830105) (lf 7379409283991684235292) (lf 2214830105) (lf 2214830105)) (node (lf 12685058221) (lf 882790748511567884) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1071957875511197704) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143932933) (lf 819744752848519196) (lf 9002902928456405270596) (lf 42333143932933)) (node (lf 101716168335497) (lf 6641602572536254922782) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 140747891458070) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 828740400520101902) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801122309) (lf 98966985932852) (lf 1153051261475323992) (lf 46732801122309)) (node (lf 3691421747) (lf 1134999473396285480) (lf 3691421747) (lf 3691421747)) (node (lf 5369315342) (lf 1130512370469748792) (lf 5369315342) (lf 5369315342)) (node (lf 139104127393965) (lf 972859988789952534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48930482233365) (lf 6715326495137909162008) (lf 48930482233365) (lf 48930482233365)) (node (lf 135801968320663) (lf 8265042163909842763828) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 130857454231656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597305) (lf 140750642249760) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 8707691956389057855526) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 7527046286976412385308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 747682759824424974) (lf 565315) (lf 565315)) (node (lf 53332488618016) (lf 7969930263337716285448) (lf 53332488618016) (lf 53332488618016))) (node (node (lf 13758734477) (lf 1135014318951071772) (lf 9003074065242245660740) (lf 13758734477)) (node (lf 3020251147) (lf 7896017198347805163550) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013061) (lf 129752774836256) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 8560117990604973473806) (lf 16577798375) (lf 16577798375))) (node (node (lf 810731505810817156) (lf 109956800512067) (lf 9076897092324469669996) (lf 810731505810817156)) (node (lf 64325255864341) (lf 819749695819005996) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 972885282054144068) (lf 15101206729) (lf 15101206729)) (node (lf 852048) (lf 1153022669743390742) (lf 852048) (lf 852048))) (node (node (lf 119307280490633) (lf 6641602569237720039448) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639465) (lf 8265060179407863906358) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332377) (lf 17181818907) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224719037) (lf 1062968266563715104) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 6789149506826970382372) (lf 1204357)) (node (lf 51129237020685) (lf 7896017195049270280216) (lf 51129237020685) (lf 51129237020685)) (node (lf 32988704620570) (lf 85221278220296) (lf 32988704620570) (lf 32988704620570)) (node (lf 761883) (lf 1071939183813246984) (lf 761883) (lf 761883))) (node (node (lf 9740205152083657170948) (lf 810737553325326360) (lf 8560226100085774745656) (lf 9740205152083657170948)) (node (lf 100616656707719) (lf 7379517370382741323804) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 936833944576983060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106994141370981130044981282) (lf 1071938084570038284) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171597) (lf 819747502097350696) (lf 1153051260267364422) (lf 1171597)) (node (lf 11611185293) (lf 9298167906335885885470) (lf 11611185293) (lf 11611185293)) (node (lf 15772246155) (lf 972867689868099620) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542568) (lf 1107966880112705556) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 100615582834823) (lf 123151745450051) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 4280040988602572242964) (lf 138004682817606) (lf 4280040988602572242964) (lf 4280040988602572242964)) (node (lf 138554908754148) (lf 130852889853984) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 105014031999119) (lf 9298077831044803428376) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150015983770) (lf 1130533257969762312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1071946880394756104) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 9076861034940148318264) (lf 2885787659)) (node (lf 57727112241161) (lf 1134992876326518812) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 747682760361295894) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 9076734909961325903884) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 900827139401121836) (lf 1108016364176457808) (lf 10134659219)) (node (lf 11745419407) (lf 8264961092519480180776) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 1130522264866586662) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 8707800032884510294036) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1253401) (lf 6641530511643681980440) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 1008901980485746734) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 1130531064315183192) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259766) (lf 1062950674377408544) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 1153035864822644772) (lf 13221666949)) (node (lf 303139) (lf 8264852999531353325596) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 1044920335097200652) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 7674728314962298044424) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797121270128132100) (lf 900827138327379996) (lf 1071971073677459524) (lf 9887797121270128132100)) (node (lf 11342749833) (lf 774706002963824670) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874249) (lf 137999849668640) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 6125057700878335901710) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 1008905279020490804) (lf 9076897081329353392216) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 783720898799976492) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 1130531062167699512) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930401964) (lf 1107967979624333334) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 31338296188937) (lf 7895918115857467949080) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076626847213796245654) (lf 8265060178308352278580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1130538761970434152) (lf 1777753) (lf 1777753)) (node (lf 64878971387960) (lf 130855171833888) (lf 64878971387960) (lf 64878971387960)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 9076680881059448520742) (lf 11208302727)) (node (lf 125906229469349) (lf 9297933718055750565916) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 936833944174329870) (lf 1614019) (lf 1614019)) (node (lf 141302345490641) (lf 1153035862943596552) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552966797) (lf 900827138461597726) (lf 1153055658179723332) (lf 112711552966797)) (node (lf 15772000427) (lf 819741999237611550) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 16846274592) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 9076770939857856561166) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 963880284506996808) (lf 140753999085686) (lf 47830836387863)) (node (lf 101716973740181) (lf 900814489111822380) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 1062957274601717828) (lf 5704933395) (lf 5704933395)) (node (lf 16577896691) (lf 1071965573032230934) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 774702704428941336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825541145) (lf 9298167919530025418806) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 140753864188020) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131196) (lf 140751984590880) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 8560036937906308562980) (lf 1204359)) (node (lf 3394471141484863324172) (lf 7527091320773662916632) (lf 3394471141484863324172) (lf 3394471141484863324172)) (node (lf 1548443) (lf 828747552714588168) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 882780298318970888) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 900827138058944536) (lf 8560262128882793775160) (lf 110511187370119)) (node (lf 127005875298439) (lf 8264961085922410414108) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899528711) (lf 1130531059751780372) (lf 4899528711) (lf 4899528711)) (node (lf 1876163) (lf 130851279208460) (lf 1876163) (lf 1876163))) (node (node (lf 1712271) (lf 918826688060915747) (lf 8560262142076933308496) (lf 1712271)) (node (lf 15906218125) (lf 9297933724652820332584) (lf 15906218125) (lf 15906218125)) (node (lf 44535388872717) (lf 1107975678689460260) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108407095464) (lf 8560027921910960783380) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 118208171532435) (lf 138551552344148) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 819750795330633774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 140754334302278) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908639412) (lf 828753594659684384) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 7969885242734605287460) (lf 4630618117)) (node (lf 999903581552459926) (lf 8265105198911463276568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499741) (lf 1130538755527983112) (lf 499741) (lf 499741)) (node (lf 6510321741) (lf 8560036922513145774088) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624254603) (lf 734173611149213724) (lf 9076897063737167347768) (lf 13624254603)) (node (lf 57728185999369) (lf 6346436652957855711262) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 1044920335768289302) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 9076842996352382992396) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161207443) (lf 1008900880973979692) (lf 8707908156658962727000) (lf 14161207443)) (node (lf 16040452239) (lf 8265042157312772997160) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132620) (lf 1130533259983028262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 1153049057888632852) (lf 7315497005) (lf 7315497005))) (node (node (lf 48929945346069) (lf 702645110390882328) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 7379517383576880857140) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 138004682965080) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 891820483057057824) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 9076770951952484466724) (lf 1006706695)) (node (lf 1351843) (lf 7527028272577902870556) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 130852286726156) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 1071964472581062664) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758472331) (lf 85767544659996) (lf 1071975471724036164) (lf 13758472331)) (node (lf 128104447385737) (lf 6641611579735509680158) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 138001863180320) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 7674584203072756809742) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339626131) (lf 963877534855512118) (lf 1153051262549065832) (lf 99516339626131)) (node (lf 1482805) (lf 7379508371979579588652) (lf 1482805) (lf 1482805)) (node (lf 663625) (lf 138004682702904) (lf 663625) (lf 663625)) (node (lf 131407344877742) (lf 7969732112650693017622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3246879176145877762056) (lf 6420223625954293252120) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3825655861) (lf 8265105214304626065460) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 138004683128940) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056435) (lf 972891874627551264) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 9076861025044543668262) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 7527055294175667142684) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 1062934733740933134) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 1153040260990173192) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 2080497675) (lf 86867056287774) (lf 1071971073811677254) (lf 2080497675)) (node (lf 8633859947400709554314) (lf 900806792530427934) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 138005219033120) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 9076861011850404134926) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371463) (lf 1135017070347386952) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702322573461) (lf 918828887621337132) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 1130538759554515012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 8560262110191096102934) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 6641611576436974796824) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 1008916274136907848) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509769) (lf 1071933686255026184) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249042656) (lf 1108013059601661984) (lf 17249042656) (lf 17249042656))))) (node (node (node (node (lf 1335435) (lf 3195149) (lf 7969822192339821985828) (lf 1335435)) (node (lf 990895282651873428) (lf 7527172385566955733016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 891797947497889800) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 130851010773000) (lf 1827027) (lf 1827027))) (node (node (lf 110511187370117) (lf 89620398899224) (lf 9076770962947600744504) (lf 110511187370117)) (node (lf 8486322021408760414342) (lf 8265042150715703230492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789314) (lf 138004682407956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 7674584201973245181964) (lf 1892547) (lf 1892547))) (node (node (lf 1712265) (lf 1008898686447255592) (lf 1153040265822011472) (lf 1712265)) (node (lf 25841409253391) (lf 7379508369780556333096) (lf 25841409253391) (lf 25841409253391)) (node (lf 3394561239868911419404) (lf 1130504672680280102) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 1135024766928781398) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 900815588623450158) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1062963871671484496) (lf 65426780905495) (lf 65426780905495)) (node (lf 974935) (lf 1098969576328445984) (lf 974935) (lf 974935)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9002902910864219226148) (lf 9463472261)) (node (lf 2214846493) (lf 6346391615862070296604) (lf 2214846493) (lf 2214846493)) (node (lf 8389107765) (lf 85221546655756) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 7674674271766769500168) (lf 8389369941) (lf 8389369941))) (node (node (lf 7453250302387237781643) (lf 774708756574732316) (lf 7969885260326791331908) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 7527028273677414498334) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 138004682424342) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 6051198666989325418510) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004497941) (lf 819754099167117364) (lf 1153049062452035672) (lf 29139004497941)) (node (lf 1433769) (lf 8265060171711282511912) (lf 1433769) (lf 1433769)) (node (lf 5436432399) (lf 1130538757541249062) (lf 5436432399) (lf 5436432399)) (node (lf 130307900154029) (lf 1153056754470141972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759301641) (lf 6198817661073102192664) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418983) (lf 9297978767246163886132) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 140751985139800) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986815065) (lf 1062957271447273504) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 9076861023945032040484) (lf 1543626759)) (node (lf 1351717) (lf 6420241642551826022428) (lf 1351717) (lf 1351717)) (node (lf 491576) (lf 140754333827084) (lf 491576) (lf 491576)) (node (lf 53332555735073) (lf 8560181037701221892104) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11610988677) (lf 1008895937198424092) (lf 1071984267817189444) (lf 11610988677)) (node (lf 128105521160329) (lf 6715425577628246376478) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 138002668584992) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 1071946880797409294) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626117) (lf 1135007172595253302) (lf 1153055660595642472) (lf 99516339626117)) (node (lf 29140480991253) (lf 8264952087519248678956) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 891820488761327684) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877742) (lf 7969741119849947774998) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462601) (lf 7527028270378879615000) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655833) (lf 900819986669961270) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 1130538762238869612) (lf 5973401673) (lf 5973401673)) (node (lf 68727262249020) (lf 1098992666072973344) (lf 68727262249020) (lf 68727262249020)))) (node (node (node (lf 7305658333200028598407) (lf 734172511369134104) (lf 1071964475802288184) (lf 7305658333200028598407)) (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 698140415546802196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1153049057083326472) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961448981879698046982) (lf 963877533244899358) (lf 1071975471858253894) (lf 9961448981879698046982)) (node (lf 486421748125089828) (lf 918821191039942686) (lf 486421748125089828) (lf 486421748125089828)) (node (lf 8560226109437932765320) (lf 828752501791981604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860261) (lf 7969669061156398088212) (lf 860261) (lf 860261))) (node (node (lf 84023517546404981246148614) (lf 963882476215304259) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1008900880974118956) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1130517868967493702) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 1153049058022850582) (lf 8389566579) (lf 8389566579))) (node (node (lf 221195) (lf 783709903683698712) (lf 221195) (lf 221195)) (node (lf 101717040857256) (lf 1008918473160163404) (lf 101717040857256) (lf 101717040857256)) (node (lf 123159866687688) (lf 6789068426640514777096) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105568) (lf 1108015258624950304) (lf 2105568) (lf 2105568)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1108019656671526944) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 7379508360984463310872) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 1135024762163740756) (lf 499763) (lf 499763)) (node (lf 123159866572952) (lf 6789077433839769534472) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 9740205152082650513412) (lf 756694357796782104) (lf 1071965575313932344) (lf 9740205152082650513412)) (node (lf 88859811120685952352403462) (lf 7896017197248293535772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 918844288368394372) (lf 1130504671472320532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827427) (lf 1108016359344619528) (lf 827427) (lf 827427))) (node (node (lf 11745353871) (lf 1134993975838007326) (lf 1153049061244076102) (lf 11745353871)) (node (lf 15906218155) (lf 1008893184392724510) (lf 15906218155) (lf 15906218155)) (node (lf 630859) (lf 936838887815544859) (lf 630859) (lf 630859)) (node (lf 128108608430249) (lf 972858889278324756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87421443301511) (lf 1135019267223158860) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702859460757) (lf 7527082325669036064814) (lf 134702859460757) (lf 134702859460757)) (node (lf 4280059004650550607940) (lf 1062958374113345606) (lf 4280059004650550607940) (lf 4280059004650550607940)) (node (lf 112434676543674628493180980) (lf 891802890870751264) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1089541) (lf 3211535) (lf 7305793448880598712356) (lf 1089541)) (node (lf 17594266632214) (lf 918817892505059352) (lf 17594266632214) (lf 17594266632214)) (node (lf 1400987) (lf 1044920334828765192) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 6789140484234552836104) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793297612932) (lf 963877532842246168) (lf 9076843020541638803512) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 9298077833243826683932) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 85222217744406) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1153029266142167052) (lf 1990851) (lf 1990851))) (node (node (lf 5570207763) (lf 810742501865848876) (lf 9003074071839315427408) (lf 5570207763)) (node (lf 11745452175) (lf 7379517376979811090472) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323589) (lf 936839992360697894) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8560181044298291658772) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 6198808653873847435288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 531455546046693398) (lf 8265060175009817395246) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 119311441748167) (lf 1130538760359821392) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 936849882931986464) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 1071971071529975844) (lf 11074117765)) (node (lf 6509830173) (lf 7526983236581629083676) (lf 6509830173) (lf 6509830173)) (node (lf 12685058205) (lf 1130511268005314572) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 9076626821371245559816) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217805837) (lf 900805692213190684) (lf 1153030369411907652) (lf 42334217805837)) (node (lf 128105521160359) (lf 6715389548831227346974) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 140754333909014) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 130851413426190) (lf 15638241477) (lf 15638241477))) (node (node (lf 83417800140907063963435012) (lf 107214463991860) (lf 1099009165458571352) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 9298167911833444024360) (lf 3557187603) (lf 3557187603)) (node (lf 5369282574) (lf 1130517868027969592) (lf 5369282574) (lf 5369282574)) (node (lf 1135037413930598604) (lf 1044917583901622294) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 31337759285257) (lf 7379409281792660979736) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 9298059832039456702516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 138004683096168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852466233) (lf 936857579513495584) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 1071957877524463654) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 774704903452196892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 882790748645785614) (lf 581699) (lf 581699)) (node (lf 53332220182560) (lf 8560226073697495678984) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 95118293049477) (lf 756694358199435294) (lf 9076861041537218084932) (lf 95118293049477)) (node (lf 7181017131) (lf 8264952079822667284510) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 138004547862560) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1071957875913850894) (lf 15638257863) (lf 15638257863))) (node (node (lf 810733704834072708) (lf 109964249694280) (lf 1153055660864077932) (lf 810733704834072708)) (node (lf 64324987297813) (lf 8264961094718503436332) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 1130522266879852612) (lf 123159329734856) (lf 123159329734856)) (node (lf 1990771) (lf 8560172038198548529174) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007061) (lf 6715389545532692463640) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639449) (lf 9298077847537477845046) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 17181819035) (lf 5973385289) (lf 5973385289)) (node (lf 141304224653533) (lf 130856379940896) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 7305658340891777351716) (lf 1335429)) (node (lf 2213753419977885646860) (lf 8264952076524132401176) (lf 2213753419977885646860) (lf 2213753419977885646860)) (node (lf 1564861) (lf 738675560167014408) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 738665108095631368) (lf 680011) (lf 680011))) (node (node (lf 10268778631) (lf 819744752580083736) (lf 1071971072872153144) (lf 10268778631)) (node (lf 127005875314855) (lf 7527091322972686172188) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 1130517865612050452) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 882782497342226444) (lf 1892581) (lf 1892581))) (node (node (lf 14026924173) (lf 900812295390167080) (lf 1108016363505369158) (lf 14026924173)) (node (lf 15906218149) (lf 7379472340983537303592) (lf 15906218149) (lf 15906218149)) (node (lf 1053954476615417994) (lf 1044925283906158628) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1049465172316979368) (lf 140747420729364) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118207768879239) (lf 123158389325908) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 9297969756748374245422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 4280059003001081724948) (lf 1130537660177088582) (lf 4280059003001081724948) (lf 4280059003001081724948)) (node (lf 1135041812513980596) (lf 1098968476816801824) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 1071964474460110884) (lf 4630585349)) (node (lf 122608365592719) (lf 963853888913047576) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548349) (lf 130852286693384) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1153011673687425032) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885804043) (lf 1134996726496591896) (lf 1153051259327840312) (lf 2885804043)) (node (lf 31338833158153) (lf 8265105201110486532124) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 1130494776001740822) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1071975467965939724) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 918828892922937388) (lf 140753461968976) (lf 12013707411)) (node (lf 16040452263) (lf 7527172394363048755240) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 1044926383417786406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 1071971070456234004) (lf 7315693645) (lf 7315693645))) (node (node (lf 18143619768341) (lf 6715317487938654404632) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 1135002771931168814) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1062968269717995608) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 130854232195104) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 8560262117887677497380) (lf 13221798021)) (node (lf 319523) (lf 9297870667660967264284) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 1130531059214909452) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 7969876220142187741192) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797121271134789636) (lf 918823944650850332) (lf 1153035866970128452) (lf 9887797121271134789636)) (node (lf 15637749925) (lf 7895981169550786134046) (lf 15637749925) (lf 15637749925)) (node (lf 57730333745161) (lf 101158828113947) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 6789140487533087719438) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237060) (lf 1008913530995081268) (lf 1153055659521900632) (lf 83418980840616371656237060)) (node (lf 12282388627) (lf 7895990184446622285868) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 1062950677531951160) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 7231862349700968775702) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48930482233353) (lf 8264852997332330070040) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651826838) (lf 9298077846437966217268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 140753058881640) (lf 53332287348821) (lf 53332287348821)) (node (lf 64878166081592) (lf 1098987168514752544) (lf 64878166081592) (lf 64878166081592)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 1071971071664193574) (lf 13355786375)) (node (lf 99517413499013) (lf 6641611578635998052380) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1130517865209397262) (lf 1630403) (lf 1630403)) (node (lf 123709890961617) (lf 8560262102494514708488) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046286980775231620) (lf 918823944785068062) (lf 1153056757691367492) (lf 7527046286980775231620)) (node (lf 11745452171) (lf 7896026205547059920926) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 134150821412896) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1153040261392826382) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447000599) (lf 1008916274136809539) (lf 1153056760912593012) (lf 47832447000599)) (node (lf 134702591025331) (lf 7896107278036934131756) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 1130533261996294212) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 8560226081394077073430) (lf 16443662547) (lf 16443662547))) (node (node (lf 7969822186296669536392) (lf 7895981166252251250712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 466985) (lf 7896125307828606435400) (lf 466985) (lf 466985)) (node (lf 6510288921) (lf 140754334679156) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345000124) (lf 1062977062656868384) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1153012775078117412) (lf 1335431)) (node (lf 103914386137229) (lf 819738700702728216) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 1130504670667014152) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 891787497707929608) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111943) (lf 918823944382414872) (lf 8707836081472738623544) (lf 110512261111943)) (node (lf 6715398561535624495238) (lf 7527172387765978988572) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6912925767) (lf 1062934734143586324) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 1107962482066194444) (lf 1876131) (lf 1876131))) (node (node (lf 1155209) (lf 918826693899681832) (lf 8707836094666878156880) (lf 1155209)) (node (lf 130303739076749) (lf 7379481348182792060968) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 140748495478820) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 7969822183543728963604) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 1008923970718318659) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 1130522267685158992) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 936839987327189024) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3178785) (lf 8560181053094384680996) (lf 2483200005)) (node (lf 999903581552459918) (lf 9298122867041077215256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1024061) (lf 140747891343368) (lf 1024061) (lf 1024061)) (node (lf 8389402717) (lf 8707610875103090622472) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476787339) (lf 711654507528044572) (lf 1153055657374416952) (lf 11476787339)) (node (lf 3837174991453258285064) (lf 6641584558137745408030) (lf 3837174991453258285064) (lf 3837174991453258285064)) (node (lf 57730333745223) (lf 1130531059885998102) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 9076861010750892507148) (lf 7852630117) (lf 7852630117))) (node (node (lf 7748434236364146507923) (lf 1008913530458210348) (lf 1071984269159366744) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 9298059825442386935848) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 138004682555430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 9076861015148939018260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18143619768329) (lf 7895909108658213191704) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 7527091336166825705524) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1130537661385048152) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 936856480001851424) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1071984265669705764) (lf 1543577607)) (node (lf 1368227) (lf 756690504942682140) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 138004682342412) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1153029265873731592) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 107212853379100) (lf 9076770969544670511172) (lf 95118293049483)) (node (lf 12416524425) (lf 783713202218582046) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 108862053597216) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 7969732108252646506510) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657349) (lf 1008906383028650038) (lf 1108016365787070568) (lf 86321931657349)) (node (lf 31339638579237) (lf 7527082324569524437036) (lf 31339638579237) (lf 31339638579237)) (node (lf 794705) (lf 1130537659237564472) (lf 794705) (lf 794705)) (node (lf 131407344877742) (lf 8560027923010472411158) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84122774184073) (lf 6641584554839210524696) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 9298122882434240004148) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 1130537662727225452) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 1044949469739221024) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 140753461624870) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 783712102706954268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 130852286742542) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 8707908112678497615880) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 3154239499) (lf 107212987596830) (lf 1153035867104346182) (lf 3154239499)) (node (lf 1417261) (lf 7896107270340352737310) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 17181138976) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1108016359747272718) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832447049751) (lf 112155823800355) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 8265060173910305767468) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 140750642962500) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1071975468637028374) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 6715398552731947221016) (lf 237595) (lf 237595)) (node (lf 101717107974297) (lf 1135017065582329928) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 1071934785766670344) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105596) (lf 140753058463776) (lf 2105596) (lf 2105596))))) (node (node (node (node (lf 1597579) (lf 3244301) (lf 8560118002699601379364) (lf 1597579)) (node (lf 990895282651873420) (lf 900803493995544600) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 1130512367248523272) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1098953083653980168) (lf 1827019) (lf 1827019))) (node (node (lf 11342651529) (lf 83568521404440) (lf 1153040264211398712) (lf 11342651529)) (node (lf 8486322024707295297670) (lf 9298059818845317169180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 1098963531162615828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 8560027917512914272268) (lf 1892515) (lf 1892515))) (node (node (lf 114358739894408) (lf 1008898681950724136) (lf 8707908152260916215888) (lf 114358739894408)) (node (lf 3154460710) (lf 7527082322370501181480) (lf 3154460710) (lf 3154460710)) (node (lf 114912724082885) (lf 882796796832153638) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 9076626827968315326484) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145159) (lf 1135030262339436640) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508503) (lf 7896107279136445759534) (lf 65424767508503) (lf 65424767508503)) (node (lf 531473140380483654) (lf 1130533262801600592) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 974903) (lf 1107976775717404704) (lf 974903) (lf 974903)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 9076689887159191650340) (lf 10000343173)) (node (lf 53328528793629) (lf 6420178592157042720796) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094009373) (lf 137998104789004) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7969822176946659196936) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 774704902311346204) (lf 8560181070686570725444) (lf 1155085)) (node (lf 12416524455) (lf 756691604454309918) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874309) (lf 1130537656955863062) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 1071938084704256014) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 900818892459933748) (lf 1071986468182655064) (lf 46731190542357)) (node (lf 1417385) (lf 9298077839840896450600) (lf 1417385) (lf 1417385)) (node (lf 5436399631) (lf 140748629696550) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590605) (lf 828744798566613014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48929945346057) (lf 6346391613663047041048) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 7527172400960118521908) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 140754334449752) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815033) (lf 130855037599776) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 1108016361223667748) (lf 2617368583)) (node (lf 29140078370853) (lf 6641602571436743295004) (lf 29140078370853) (lf 29140078370853)) (node (lf 4026990624) (lf 698139315632504846) (lf 4026990624) (lf 4026990624)) (node (lf 53332287299617) (lf 8707754990291166740488) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13758472325) (lf 1008892084880957468) (lf 9003056050843736145988) (lf 13758472325)) (node (lf 8560118005452542083208) (lf 7379508364282998194206) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 118757658394656) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 9002749776382260445198) (lf 7986798631) (lf 7986798631))) (node (node (lf 6641530511650192507012) (lf 1135007169977540662) (lf 1153056760107286632) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 9297969755648862617644) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 1130512371275055172) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315726417) (lf 1071947980845924374) (lf 7315726417) (lf 7315726417))) (node (node (lf 119307280507017) (lf 7895963151853741735960) (lf 119307280507017) (lf 119307280507017)) (node (lf 466999) (lf 7896107283534492270646) (lf 466999) (lf 466999)) (node (lf 5973401625) (lf 140754334613612) (lf 5973401625) (lf 5973401625)) (node (lf 68727262117948) (lf 1107999865461932064) (lf 68727262117948) (lf 68727262117948)))) (node (node (node (lf 1122313) (lf 702645109250031640) (lf 9076680890955053170744) (lf 1122313)) (node (lf 30239724216359) (lf 6715425576528734748700) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 85222083526676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 9003074032256896827400) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10671480971) (lf 1008895937332641822) (lf 1153040265150922822) (lf 10671480971)) (node (lf 486421748125089804) (lf 7896125284738862252062) (lf 486421748125089804) (lf 486421748125089804)) (node (lf 8560262138234951729288) (lf 882795697320525860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860233) (lf 8559964871516177481748) (lf 860233) (lf 860233))) (node (node (lf 84023517546408279848181766) (lf 963882483530252364) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 1135001672419541036) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 972886381565771846) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 9076861016248450646038) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286299) (lf 7895990173451506008088) (lf 1286299) (lf 1286299)) (node (lf 101717040857240) (lf 1135019264605585484) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 7969660047360073564168) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249042656) (lf 140753326932000) (lf 17249042656) (lf 17249042656)))))))
set_option maxRecDepth 524288 in
private def p37732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb4395859320961a3437587670f554c5e127828525ea0a0c1cb904b06361bac2d691bca62b093c37084b908ce3e240e7808b1032205c427886b10ce212c24c82830b2e0c6c823904b26271bac988c7b50b5b1a843ae45a98b5a16a4317530f8772412a986c08b2617073c7c45309849e1b6c34653078e924c16350878c8b93119435e857b08fd171e2e3861d0b9147c603d91f0a60715f423f530188ca0194256859d25ff4bb4977817ca5fb1b4493352fb88da460297cc05702fa000c04452f7836e3e2297ac3a325a94bce3e487c320360e0482452f188ce12640bd92efa59e218a976c6dd0b3a1262975c08925d321ac40b52e783be01ac05343cf8de201bc25143cd879a10641e752e580ba08940bd52e38d8a1c42970c05d0156001a923c24d248d4b5612792d4a5bf16c425152dd801a00240d052db8012068a96cc24f05520a0c93c8088a5af1aa434d832d00e60a6a96ac6db00c60a12969c46f09394b460be8849259f21cc41a439580ea12821c8c39508220e42966c6530cf1474603d91d0a597062c32b85c4a59316bc24e52c789ce1b1c38552c5886e10c42198b5ea58706a478181c91f5106a60e381d31e0d06960d4801503494b0696092c31f160abc7d552c385660ad47c252c19c36384c1588e0e8f2b095402382728f231e5434987908ea3006c06c918a8e9b1d44348874ca57f191c29c52bd8fee19fa95dc2e306414ae638c8754846f10542078655046d4ade32487f6a56b0ecc1d6842c853f115422b829ea567114c1e352b1825a068a957c68f255b1a443aa4263849a00cc17c8262a55704b40b252a98fa61fe23d9c76d0f251ebe3d7869b0f65468610091a10c5d1a062368647091919fe34086130cfd4a9e23686d109194a963d687ab078a170a951c3b90b854a860ff821ea53f195433c529d86da057a94dc25905d6009294cd26d01154a5e3718752a52b0e74142529386361d5a948c0170d554a3e19786ef0ead45361998754a16b42d43e287c3213942d685a87c922994a363768752a517119c0338498a5130cd43ac487590e621d2943c34908594a161c98404a5071eec3dc9094a50301340b0527f84ae1bbc355527d849e06dc1d1808324f70a1493cc75b101d49de09a85a90ae949d616286ef00da0a6a939c087107f20fc938c87b102149ae932926b010d49be043926d90ba49ae43c880ea4d31dfc650526788da13b4021848a8ee71aac3ea87730c5d4996233824f108a217414287a10931498e275870aa4c31b8c386525f800e20f443c88008fbb10dc3ee47db8c6e1f6a92ec46508f9496e41e925990f22172406c80d10b5495e1ce8b26a4ab09341315253948a09044d84efb838206dc0e68efa98fb07040db8c7ca4931f5492452518fc61fda927ccf319be1ef4670524d88ca1acc25f847ca4970c1c21652498ede18ba923c3610d6a00dc1325245825a05828c2c455230908a60fc80fb0451490e22087370fc108d61008234a48318cc2f08660a47f1cc43b147f18c9a1fc291ec557225d05a63e987ef0fe21db436586aa82c7058c0068168a4770014001851501950b4612a80410da60dfc1688278a47301342435237902248d60038807900e201238fc71f0a1d48ce3638484a463095c1da82c7053948be35a8262a40b11bc902522d8b5e128a915c2570dd20b0c14d52298d8a1c32913c6f10eda0ee43d8522586920f22911c04d02c9488621b8460a43f006c0d1521d8892113413d521b825a069a905c46f241548662368255009e009290bc4d5240d4856366852b091931de63c8c770c5d484e36a804f091148464358858a41f21ec41f520d8eda1ec2905c5b109b2127a904c4db240f1b9c8fb52058b6213642515203825e10b2900c04b071205928ffc5af0f61210e4068842a3fb009405ec205017947ee1958325085921a64398868a3f311bc24f51f788de12828f8c46f23e147d600d81aaa3e71c643a951f18dea12828f7c6f3053947b612b829ea3d7157c33c51758c9645d28f4c6a10f1d479e37884a588de12928f2c46f0dea12928f1c2570dea0a7a8f0c855103f21dc40f51df905e05328eec85723b721cc41751d98c8e14c28ebc649089247563e987f0a3a721ec42951d18dea0a728e6c1ff2399473e42c886b108103b632780eca39b19448e5c44f043d47263c0843d0fbd471e38c8748a38b1b9438551c38d8a1e3c34d870a8e2b1a3c3d647138e261a3c38a51c18d361a843a951bf8d1e1a443a951bd8dd61eb28ddc6e30e25465e21f9196a34b10ec8d251b988ba101c1d351b78866464a8dac43308c146ce1e891b188420ce28d7c25904b610b28d6c43508c146ae3e9844d0e8a1fca8d4c7010ec9469e3dc87b71fc5469632287810fbd468e21b843316e5468609a8234a33f11c4239862ea33b174c2b4858aa33715a42d140eb81d609bc18c5199886e464a8cbc6450e661f828cac34905d30ba4222842ca3270fa422e5191948a271c56f918f888e46360ac821ca317087c10d844702c946261fc81f0a30f19143ef51858402062411a51838d8a1c2a8c0c6d1091521b641e875b90f221123acc7590d321d6a401c80310da1a32049c3f9012606340f8517f825a00928bec201046d45ee13582dea2f307e411451778c161512076c1ff01da45d6225821ea2e7155c332421d83fe08728b8c0a503e5) (ReplayFast.packedGroup 6 0x4cec825805b0d5a4d14043881710d6212c9359011269a0e74931526b8d5a4d423d9d0330d5a1ecc931d38120351ece3d9934320811ece34286ad0f66412435e926320511ece356937120991a1682286b9205211b434286e726d11a16341903300b61a1435bc6e90dca4044825933b268a49aa342c05b208a1ae481486b720921ab493190410f66206442788672662412c3b686848f674c2c00046858d0a1a0c40c8817109e21ac433884b09324cfc2c9859926be4042046d0430f6602329c6c1bf00ae4e323d9c7b3270a4e62925c31324954e7643d886f0d194e6e3a3874b0fd2492a9ccc6c326a70a84386530d8dca1c32918c25705391ece91886e705424c3482087b320961c3436287b920911ece1509397205200bc820935320220164154901b0f66214c43d8811261602129a9c6e70542095c9a9829ca72f1b9c26a93958d8e1c429a9d041076e0f1480d8f5303a6015c9a986c70d8a40a4824938d805e17249388084a61b4d74918d033261a406c91893858dc6411a9acc4eb0e254cd61c08792a4630a8499a904126160a8402d938d246240443709359270a1eb29acd30b072e016c9ac8f5307724e36825933110ba21e44078085005e40a4363870ca6b3016c233859909322174431887910e6203c41a9358a66b4cd40d68403266a06b49a2923120221b84127805b072e4e3438686950d2e1a4436386c520524e5442c886b10964e5a9cad04908ce411423e847f0a32161474e93951e254e5e1439293208d4e566858d09208e01148a6840506920de41e8842d025a02cc012539387024e46789938f83823e229c6c3b925ee3d4a99ad34524624044370805b08ce021440c8817109e21ac433884b0932164c99a93850f62412c9768f532717078420153858d261c3299ac24f072e0a1c18d93338e1a1a44999523180b6119c12b86e924620a747a98397076e412c976859d10ba218c43c8873101e20d499a9041037e4d66042800302f94cd602d934525ee0212986c2a926b24042046d043261a4cd40469383a0364de637386c327014dae3619378a52b1b7c94a408da6ba41049b587c12095022e38c874a8003022c000808ca6d74d7482086e708de4e14808805926e6204443d88532706406c3d9936aa713135438553858dce095c9c2901b058e4e1e1db829ca70b4d7482093838d861f1c826937120914df6232802f08fd486e0ec921aa67b1b8c3ab5335a0864cd4986533988da4cf299ad0330d864ce480d937d20224cd49a2933b0dca4e0616c870ca66b1b84127805b27020a0c18d80871032203c427887910ce499482586e5266a4cfa9c0c05b08ce2134422884f10f2219c40784990116021c2ef937fa68a41029bec6c326f71ba49bcc2c70e194ce602d934320824d140438817101e21ac43c884b26ea4044370934d24ca0e5c82586e52672411a9bbd3050e8d4dd63619352a6e31db49b7c7e30f194d7e3d883c51ea54c368219045261a4d74820935f202201649b7901b26e6204443d885326e2481c26a902908ca00bc23f847d0b9215f43d9851920923c4c8258e9d07020e8c0228f5303b24aaa3d9c4650f654dce2378087004e00bc81484d50d8e122a9b8c059049e204440b887b10d6214c42582850d121b7c825920709aa40a43d9c02f08fe17242be87b320920e04789536fa6ba410402c81d30116204443d8853102e21ac42580590f82412c9b1839707364db42df8f52a6c7093c140831b0eb2411a9afd35d20821b9c12b936320360b1c14e83b720961ee49af536d8dce11bc25187b109aa1db4814936520914dae814936989aa1282938d27110a54d9e10b8166a6cb00bc2e447b3805e172482486c50f654d8e9ae904126c31f1c9afd0490d8a4d4a9aec6e708de137c250534b844a3e22986d04320664d2c986535ba37e1c329a5c05b20864d14043881710d6212c9a58397269a40448219359a65e411a9abd04926ab1db43d5533d809a4cf29a9c6e926a30b0c386534d849e1b84142534b80b64d140438819109e219c233934d1ea64bb49a5904aa69b203c43c934ca69f1ba4918534da68e412c36e92652022095c37482c305394d2e9a091c1208d4d26233932b09314d1e2d987aea68b009c017902908da1b1c99ec4eb091549ee12781bd073649ec0455337839a3e22986d03300b641049a1901b261a404412b86e9058e48c414e8f53076e06fc825808b24da4cc2986d0412066016c23386e126764cf49a1901b00b60ee498686e5266d4d0e02d81d30f821f1c045904b2092206440b86e50d8a1db4427886b10ce212c99f90112682411c38682890eb14d068de9046a67f119c12786e1050a12641cb85930f614cf67a98599037e4a6694c8498a66f1b8412784671032205c427886b10ce212c24c82830b260c6c99b533ba066410402d904b2662217443c880f26194ce6370824f08ce46f43d786a10b261d5424c831b10ca4c7c14153378f624cd635093338eae411a989c31b2626411a998c4670dba165c24c532f865e48aa996c39720964cae2c987aea653002400c9180a62f0ab436d81bf0112205c435884b262e411a993c311060a10b2992d1d310bd4c8e004801526430e040b2531f90d6212a98ec1ad03d2078c8208f130b32048c978531b8c3e14ba98cc24f095a11948239317108e213443d884f10de214c433847d0932)) (q (ReplayFast.packedGroup 6 0x410a9a8c07926a14d6e23780790b7e128a40ac2db0e1d1286373846f09410ade15b90430dce0234253846f102a128603784a0902b2054808901b1c520aa402c82b720864e1403c8f5326b61b1c814802f2732412c36f927d1f114e6604690430d8e40a42629041056e1b9c23784a725914d6e15b90430dce4d6c0465385856e0234253920720850ade9c282b6a71b044476a482590f220929c2d043011a4d8e253935ca5a3016c0d8812325a14d1600d8108a5a30e8c2ce92d126990ade819808d2086406c9a2904109720adc7145345811a129c82193450d0a38a29b0c1e526bf00fc0535345a066023482184af20524d1499cc6c726714d1681988152022410c80d82a9268a019c78981c726be1b94825934b25294d7e8199043011a12bc81486c726b7129c385534b908a21e44078082800b00140bc4815a086023425382c30e2505ee41a887310290236821808d02f64d2c0378e2900f23d4c373935f20820b649c6870ca69701e4037807b1c52014c808901b05523d4c0de839b24c640a40178089102e21ac4259362a4c71b9c931533f855249ea93cc9c724f227e2999c123036a15f401c814ca65b499c814531da6964c720bdd04302f6023298ac6990e194c4e19487210ead4c46993811e82f705ec82386e305b24d6a93cc457046103d6015812301ea0212402c3b70f5d05ee0bd901b100a410434280972709201627b868585b61c4a0bdd01b206638a4342817b2082074c4029011055240cc37090411c52119c02980011032205c427886b10ce212c24c934d0b260e5c98a48918b324e62402d0331c521a140bd904126c2406a0bdd01b00a605ec03b9011268a4cdc37082a908ce4b64044831b1032205c823884f10d61b8c433884b09324a549a6859320960e5c988417ba68a406c0298f53100a05ec8084805837a49e20bdd01b1ea606f49a28053001200540398ed51f120894042881302f621dc41c8161040e092c32d87fd20991a2e361808a82f73c4c09180731daa1ba4233805310222064407887b109e21e4429880510ce20c4976904b112213ac81480f50b264ed207ac80f10f220c440c884f10ce204443d880508ce12640bd868b01ea001a448cf13024601cc76a86e900a62244416800725c61db4146828b0f6227e42c980f302f51a168198053266601dc0c7818d2022406c71482a90d0a4104996904b0dc2093c0d68001102e21ac425931305051a1637082a9049e06b49a292d901120c6c40c8817208e213c43586850dc6219c425904b0b5a4cfa9ccc46727314bfe2ce839f25fd4cce8198053203638a47a993b320221ba49d8801727721ba41499332a7730a649dbc32f208d4ed678993b520921af42c2847ea76b1b143b687930f1a1ec41a4844907154e661549398a4f30aa40449279275d4e3636386c520524e3482453b385521b8493d53b1a76207c29ccc6e127324eba9d8c2a11ea606b4714901b00a64d14044881710d6212c9d782c320214ebe1cd934c856f0b6c9c2408d811a38a482182b7275b11bc37384e309414e2612b91d0a6db075c053532d80ce4db2416cf13203641241c88365140d0ade819808d1c52410c9c482b7265a3d4c9a79011274613dc277904120521b8403381ad08ce026c7c481c51e2604b4416849910be21ec42981171d3a00d42e4932120914eae1dc879d20954cb699684f720824ea60dd8f88a65b06b416e80a7007e4c3e78981af1f1120b62c98597261e069a15bd043011a38a48199389274613bc81484f720820b7408b8e9d006a0adc9a790110222411c371870d0d221b1482485c925264cb215bd043011a38a48199389274613bc81481171d3a00d404d80a109ee410416e84671ea601942cc82b70dc2126442f886310f621cc429882d106a17248248f89274e3c4c1c08401072e05f40908164a74f00d4091857d0412052215bd03320823d4c2cc9043011a38a416e83d32022095c374829d076e171c15b89dea65b1b841278ed500c2119c42c885110d621e4425885d050e1264998932ca74b1ebc82553a385ba1c4a9d0cf131d3a34247c482091362086c3258606a73f11b42455399a61612629c4d01b05b61c4c27b9041270b1f043e3904b20924e0e3729228a70306443d5537f844a2aea9bcc87910614dce1cd8284a4d711b4024926aa6df0de4202536da6624c2c94ac24f25294dae8ee847ea6d30d541bc837b1e2641242c2812302994d7e26f935d85b21c4a9a8c6e708de137c96f5343865a48aa99dc69d0d3e009298fc46707464bb49a6930ba63e2192935c52d0911498e36393888b6b16d4317522d811200ac78947b38dc2119c1cb83b9269a3d4c4268599109e219c24c43bd88de1b9426f922c811b410c04683bd05421eca3f4d36f20990c9e1938307016e0bd23d9c6ad270a1c3235bc6e90e191a1602c839d050a211443c880f0002021c0e9937e8783016c99843bd8d0e1a0c34286b7077a412c1e0901100b24dcc40b886b10960a141ce938287830ef482586850d6e4d7482086e726d61f0480d43bd8d061a1435b935d20821a1c1de901100b24dcc408881710f621ac429884b050a0e5c9bc936d203616fc93d8f52877b095c35686850d6e1b9c2378d0b1a121c2c26a90290d7a41243b686ab0e3a1ecc3d683bd078210b23d9c6ad0fd21e3235bc6832066016c35b90330f66) (q (ReplayFast.packedGroup 6 0xa846858d092592488c1b6837923f64f0c12b83b70de60a62964ce29011a122c15a901b1ea603d478981e7206612ec37c84fd14424b242ce904a902f3d4c0468e2909160ab480882b520360a8424e904b102e4b563de9040902f38a497b8816853b095c14e829b075247ea40bce29011a122c15a901b01ea3c4c0f3903308ce12ec15082ad2022127482592ed10c621cc41a859d04ae1be468488a7144213f4026881705360a5c3478397091a05f4090802502c21d463278750902f0234714848b055a4edc80840f5a066205c07a92c9209503d60468e2909160ab480880731daa06c425d859d01e94b260468e2909160ab48088257056a406c1509390902f38a40d88123011a40cc25d846709160ab48088257056a406c150849d20964bb42ce886310e620d4402c17d072e1f9614e86ef208d127612b9386891738a404687e5094e131c25d84cf205240cc820846d0916014c02c805720223d4c37a92de891738a404687e5098e40a423684cf208212ec81984a7100a0134245868f0da2412424e85af27852016714808d0fca131c81484cf208212ec81984a7100a16c423693ce900b38a4789802b102e02343f284cf208212ec81984a71ea6048c0d892c90b2616bc825880502fa20d4439884925aa47c480852c9811a38a43f284cf208212ec81984c72052129c964904b262e01ec808934b25e94c5e0468e290fca12ec81984a7098e40a4236849ea59311b4916c6f12591205e80d8e290fca129c04684c7205212ec81984cf208211b404687c50f7e412482593290b5e1bc425147e59c524e4c8088059272640449c7922d102e1f948208e290b2602343de87c3209641242df8f5326823c4c9de9029005e4c5a9c9d38f245a1f9482082bf27b14d063b693db072e4d02981c4650d664c0a9c7d22d102e164c3f290411c52023481984670db2016c24c885f10ba21ec43c8853101e1f0c82493d51e2602343de904b277a40a4359802f011217ac23f5337857e4f1a40bd22d0fca4104714808d0f7a1f0c82590490eda205c7a983b92681205e04687bd20961f0c8249337202201640df881727aa0224789802f277a40a240bc08d266e404436d8819102e213c435886710964b541cb920d0de240cc9b9c46727a54cde37983b7241948b63f291cba7a2410209ad2490c5e04d42ba51818036059a422c07b23c920161cb83a320220afc9c447e5811a38a48c08593100a16bc82585b11ea61efc80d8d0b1a121edc82690490fca404497a83a3108a212443c8873101e20d497b92f88fcb095c03d86f5057e474414d83a923f60dec3f28790a3032014714922d230201649e482bf202146068c093931ea648b4714808d1a124cdc82587b7209a41249c781e1025a0e04300816502c61e44338804523954cde8c0880527263d4c03c922d1c520ee499b93e4a30320149c98f5300f248b40f08e29011a204440b937310f621ac808886f10a6212c12786db050a0e5c90d81a71e26003401593bf209611bc046879b0f6e413482493992052134c8c05399811a1194359847d0d1a144438b872b208a1b2c9cc53bf80f2486c789808d0de24d6c90684d3209240a435885852773119423f53939c524e4c97b93e4a727023440b886b10964dcc80892f5277e4b529b9d22d100a095c03d86f5057e4d5e9db829aa45b48b480d5299849e0a12916d22d100949ee12786db26e548b604687bf20961bc49ab48059c5240cc02d927b011a1b6423388050b26126442e8879101e48b4432886b10964a642d993e520961edc82493df2022093c142839727260ffa94ccf531c5240cc402859325ee4a62193c71d064d4a6604686d908ce38a402d9298a45b06b40f3922ca7230edc37993b8a4cb11242164805a06649ec9c88f5303c220148258e2900b6023436c86f90f6e41249ef901124ca21e440793e51f1207047898381025a180c91184fca7bf0afc9dac3b508054e46402904b206649ec714805b08ce4c7c976859d2022217415f8879101e4bdc04489df0056079c7894805a06649ec40283b90f5d4cde90d9390900b40cc93d880520223d4c71492f71ea64f94046881710d6212c9da92d4a4f7023480d93df202249ec7a993370b664eca99bd3df2022406c714805b266e205c9f0886b2096212c94a5337a03638a499b93e5800238a29f0c24f011a1b6440b886b10960a141cb93e10dd6411a93dce2900b6023436c927aa7bf406c04693b3011a1b642338e2900b64f7c2c9849910ba21e4407901b0b664f947a953dfa03602349d993df20354f960de8000a7c70f149f0c08d0f8a1ec43b69048a7bf1bcc9abc08d0f8a4d5a9b8c6cb26e14f769eb808ca7a34f4404653db80ae4f540bd9042a78f095c9e353d9811a095c8e883b727af1ef482553d58056072404453d38b3212629e8c7c920354f3e03c849ea79b079c30153cb8f8a41229e4c0592792095c80853c980b2015c8088f53278f0ed48e853c580ea12929e1c7b720954f061dc9346a77f4ed482553bd8eda4eee3689334a76b0e5c3d753878de64e1a9d8c08d0db2119c24c859327614ece3df904aa76302343e287bf2092412c3b686f30f554e3e789802b271e02229ccc7e30e8d4d7e9388088a087048c0da817c8b77078c9af45b585421c4a15bc5bb0b690236821808d094e0adc3895385894e47da15bc2b705b2) (ReplayFast.packedGroup 6 0x406a0bdc21f02f606b4046857920360eb482087bd20960ee438b43ad8af2406c10f817b035a0234819846701ea342c68483ad23a23c4c16b8817205200e49e0904b0f6e41348248403080a0ec41d5837b085a045c0888f891d3a3b54823820901560ca41a0925105ee411406487e91046203423e4579843e023481987c920820a742bc9010853b02343e4886f2081087e0bd8f53261e05ec0d6903301ea0234684803f1052410414e84a7095a40a423692fd2092121c30387c50c8e406c16b85bb26de045c00a821f02c120a607a808d0f924bcc93d901a853b03d47a9817b035a40cc6858d09053a40442bc901b05ae477c825936f080610141a483b3085a411c3759312853b03d47a9817b04ae0a744308877022e04444148f891d3a3b540dc80ab044a406c07e831b24ea411a14ed03327620a7480d48538d9a49aa3d9c6550c090db62299194853b03d496f904b058a01b412b903308ce4bb414e8f5282f740cc07a808d02f60db482084b70f921ef480d904b03c64b7c80887170e021eca1b6c17b206603d404681e506da129c2568705205211b497e92672472412434b86cd10a61f143db901b20960b5c20183b325a94b7e03682c509390db60bd80f503ca0234819836d202215e480d91d11ea6477c82582d708060ecc38092d59ea603d468481111daa3e24118822513792136427884ca4f70b5c20251df811a1edc98f904905420e0420251d181ea079401f808d00d604b499090490f6e412c1dc85b3243515e604686d908ce1f143df82ab2092412c3b691d11ea649ec426884f10ce12642c98578a3a316cc2bcc767208d0db607a817b03ca00fc819808d00da15e47a9836d20360b1424e9361209613b43db902920920e042008165072e0484980436d81ea01b404687bf20960b041b64579811a15e480d886f8f7e412c37985b327c52176155927a90a700fc0358835825a491401280e30c9e1f96285853487530ea421643ad81ea023435686b3265905ee04690330db203d4789817b075a12dc3de904b0fca1c5c0ee8f53263a4e323f2c08d096e1b64233839707723d4c2cc904325de126238bc0f505ae100a23fc20901950eb60bd903301ea0234684904103d20eb4256902925fa412438287b720960b5c08888171f123b542018f53044a0ecc11889bc875b05ec82087e520223c4c046903308ce11fc7a9885d0e2e41243db904b209203d40f48f13080610141d68393106a40a42768117274120d604686b1007216149b593688e2f023438087168fd303d428c81171d391d9e37587aa8e2f03d497e902900724c7c825876d01ea023497e90290d661b6498c90450d961fa223fc0f5208207a47898467011a01ac42e881720521acc01c871720921edc2c2904b08fe0ee42d988570802069c43983550242477a38bcf1301ea410442e8817205200e404686d908ce20d424c885f10f603d440b9029011a1acc233885308fa21bc1d883ab022e3a7482685190e2e1d9c822486f81ea07a420148358b2620d407a904110ba07a49d591d08e2f023435980f51a1634244378853261211f438b8511022e3a7428c904523df1b2c9cd51d1811a1c044ec4e29a782412a42ec2d701e91d9e36587e30ece1e3241ac3970f424e9240bc04309da4b9a3f2c17b011a03d403682c5093a412c96a80f502f607a4162806d093a412c789808d20661edc82492fd205215e47a981232602160e1cb84028af303d4162806d04ae0a761da87e482f705ec8e542858f9241020bdd01b011a40cc07a817b095a40a497e93ca82f7406c789808d20661b6407a8d0702f63d4c0ef829d20521acc40b9011049e0aac3df904b0af20a141cb93468af300e4233884710f6214c23e847f0b0615e4416c5070c21205e07a817b1ea60234035901b09164ecc402c257078a47ba245c2c101e90a7607a92fd09da20b20bdd01b1e2640cc07a81230916412c0bd901100da0a741b6417b811a0aac0bd436d8de60db2245c46725fd0db612b9356853b3c4c80d903301ea0a840bd82c1202105ee04686d901ea4c7c3e2904b20924bf481486b300724c648229371209903d60468e2909160a8415a901b01ea016c9e4903281eb122c1508e29011a0ad480d82ad202203d403d849d20964b54714808d09160ad480d82a1055a404407a93c71ea64bdc0468e2909160ab480882a101ea01ec37a82b520363424685829d02f60de40f3840482f70234714848b055a404407a807b0dea3c4c9c28e29011a122c15a901b05420ab480880f5278e3d4c12b807b0dea0a6c1968ed523a20e5c7c48123005608940bc817b010903d60468e2909160ab48088257056a406c15080f506da3d4a07ace2925ee023481986d908ce38a425d80f50b2612644318873106a217443c880f09160ab4808880500e63b540428003102d201604690330db2119c71484bb01ea164c24c886310e620d424582ad2022095c15092df0006201296fce29011a40cc36c8467097603d42c984992593217443c880f0109205e9728f8881eb0234714848b055a404412b82b520360a8407a836d876a01dc3f240f5811a38a481984bb0db2119c24582ad20223d4c40b80731daa03d482081bf0b32126442e8f8910f2089440792f10006021207ace291ea64bdc0468f5301ea3c4c714848b056a406c40b81e72646412400a82ad2022)))) (q (q (ReplayFast.packedGroup 6 0x3493d820d007e023403581a703461154823917d1f0e19543d9920aa4f701ac106904723be010c006808d230e077c0d181a708aa1ecc8be52159da612a4768420da3be010c006806b011a485493d92f325ee068c0d38455041a20141da93011da64c0e8d591d0a60314fc81b903f0f7e4062106c03f007a010c013808d024e3a2c7688ebd0a2a45f476186130c3e082410d8531152d049e29f853d206e340474d90271e22403c05584652506093c02f885110aa200440f81272476083430852ff9002214297bc09923bd49ee035927aa5e701ac8fc527ba3f249ec81b84bf204d4bc626484bd2059477e03591f923be023497980a703ba4bc2979c08d23be01ac8fc82d725e33b3c977c53f203128862ec85ef14414bb637684a2a5c3407c2599018a5b33b642598ed2a5ab40f43db903ea54b3b6425f8ed0a53b3b5c2648ed8a4fb4c2c74e51df811a477c03591f924f94a0e28a924ca4fb3b0c29f8f86a4f712cc254902ca073144428a8517204e40e493bc6cd091141663e09058a40b3e2c2598f86a3bf01ac8fc921525ce029c0eb91df022e1c4c9025275a37e21e28c5c3d307223c4474d918b2079482e90591d10a7e21e476b8ebd0d8e197c768857d17e9482e81a8f110cbe40ec43c86c517ea15fc81e5205a3f2023490591ab240941663e49058a40b4744902520ba4160232935c40f0791482e905900f206e40d47888e9b0556197c1049247966a478c52951df811a412c8c386c710f2477a91cc0d1004948ce8e08766a45f04b495881a708aa487632a917ca42b01ac046833d243a4852913c64b088e4a8290ec75923a148568fc87592075484e9cf86d11dbd482e29f8ed70f923b62902d0350f9240da8f1c64b0435477e81d91d18a7e3b728e5c08d0c06412e82590350966413a8d5c32f232b1bbc14d518b84120d945405187a30e40d4254902aa30f12f42589026a2eb476c003504d939e08f44dc504b899212c481b50498dea128a823c6e7094503ce0799234826b467c09a50458de64a92820c05724f940ce03292f0a053016496c501b8486198a808c1ff23153e260e293a69123019c44840f588da03d243dc1e7264121e6371881490ef019c98f487388ce4bb2438c067275d21ae097929c90cb1edc941484f849a48ba0d4c1cd035108460fb821084cf09341334261849a0982132c24d04c9084e0fb8212842b07dc10a420f83ee083a23dc46508f508ae0fc822a844f07e41134287849e0a1a140c24f0501126623384988507093c1414819909e2062405c86b101520ee4358864907321cc41d481d90ee20e2404c87b1039200643c88008d1b21c434640079012001a400c801000d202e40580069ea71f8c36593069e271bb49694ed58c964a7a74ec06726990f3e23783ce878312e41e0439588de0e5214fc257053d098e35d82629c5311cc93b471f88e21c7a3f8c7d30fe1342e15892469a1311b491c4d0780f2482a437c25524392186236921490b311b4919483380f24812418c1ff22e904de10181368ef31f543bc42f584b20bd214dc25705350a6612b82988a1f11c4287421983fe086210dc1ff043508860ff822084f7095413d427984aa09e213ac25504e909de12a8276852f095c14b448788da121a246c46d09191c963eb87248fdf1f4c3f747ed8fa61fb23f5c7d30fd5128e23784a286a7096c1a9457588e615d2139c25504e508ce10082328473080411c4231840208c23f9c7d30fe520be2219186891311b4244448588da1212402c077100920a6378935a901b01dc9a7432784b20c9a403c0732685122e03d91e2853b11b4909417b8c9a46aa0a4c06100ce3b3207ac5290911023607a808d206605ec03390110292122c14e93b520350a760a4808d206605ec033829d2021122e046903302f6019c245901081eb0234819817b00ce40440a480f503ba0a7480d449f83020092046c0f5029201ac237808d208213842d8849e8e2f03fc012408d829202343e487bd0f86406c82590490b7e489a1d6c37508590a160969320829303d40a4806d1ea60eb403290330dea47dc0468717203603d47a983ad00ca40cc2708284875b1c5c07a814900da05ec1d686f527091c5e40380f50e2e41040a4806d1ea601943f49032900f03d438b9041029201b40bd87e98dea13848fb471781ea052496f93dc8743135c8fb41499ea640443f4880720824ea47a990110fd205247898833100e20a4820414980c605ec07a880d09ae40a423284a7100e410404686db049e341c091857d0e2e00e442c885110ae21ac43c887310962004418882f000e4ccc0a488611daa02bc1d0828701e605e21d0c43b07421032430c11101e920ce07a80a11019208e2619302901b018c0bd8807208203d403791f7011a1bc49eb480781ea018c0bd806f09c2201c07a82d70b764c3a403c0f5271a03d4031817b043e412c1d1824f01ea07a40bd84e100de0b5c2dd80a7022e3c4c01380431f123a740919029044a11940bc92e1100e20ca3f4c08d20360a147a9901120360234031817b01ea087c9d943ad875a472a38bc03926050eb67a980f502f601bc27083ad03d20b5c9b081171e263e240d793a08af301bc23ec6ed23ed0eb604680f502f6087c82587bf2035087e270846f0b5e0f3a0bdc0f5011a40cc10f817b096e12b4820902925fa41243e287b71c52) (ReplayFast.packedGroup 6 0x45f481f86130c3e14c43ce8c008a7b028400341298f8e1f0481e9383207d0486046853f0241049e289924c8243048440d8007011a3184093880109c240dc6808f871ea214f409481171d35200681a806f2045048640d8007011a045c29f8121024f403c27090128243318423a8f4f00d63e2427090371d3600d40a3880102420aac09381a7203200fc1dc887b25a93e26811903498c33e242708c609f1340d426b902a9e9f077c0ee904f20a6407240dc0070b9a3e2440d847509f201bc7a784a50f7a1bc4376905e90371734003881b09f240b403787bd23ce40c240dc007011a135c81b87bd0f8640fc81e881b1e29482e1dc840288f715f423d447f807202ac28a847ea3c31b94788c6c30e19082e74d80351e22482c2be80cb23c211ea094cedb028e2154094881f2476082c308414788ca017c1278146a50708244d3527988264a828e5c3ab034d40ee031885ca0471294376905097df0b6c5f74c6189da409a5f7c007012e023416b8bef1db214fc81b84e12046413a5f7c2d7000e02346308007011a0b5c5f792ef012e138480e9023a3ce408a5f7c53f0f92414c27087bf207e1f145f7903a98c33b3c6308ed30f7e3b848e887c52317206c76f4c6189c2318282ac6470a5d414e3df90550f8a414c3b6876720a1415e29f900e9003093c29f880108ca409a400c0ab00be49d429f9027006a20027a7c4a50dda415a400cedb10a21d6c400929902420e5c0d34147815600d47a74007800e02340a3806d20923b4c1609302800f051c0368007209202349978f14800f051c0369049000e02348c580a7004e010c01e803f0a7e40dc8138e9b1db614540558855103e482c065518b8582051a76dc03525052fbe81e881b8eda1d9a0a3c685028d0f3e35e93b8841b05bc24c414790363b641068ec12396001c04681470e022fba0a3cec11d9a051c76982a110ee3b848e886eb067a4ae43af8eda828f01bc1e78ee10f7e3b3c16b81170b76029c7458ebd00863b0c76881af041214544d881471439206e003881b20b2472c106808d0a7e3d44681900f1f0e08945f7918b0376180c81a518b938e49e4118827f08aa284a5f7d2e117de4bc240dd0592396001c106808d05ae462c40d853f20323e1c2ab81b9144649ec4e352f193b62ccc0b68abaa5c3276c599816f164d4b6620783d0a57f010c952c6c70911472e8e5871305b6472a94ec61f0cf949d636d86e1206d472e82c8007239548563728710a42708944e24007822e001a823c06510ba1f144238edf23a64bf476880390aa249327c4c53f011931863e48ed697df1154118481b8a7e3d441128f868d0f0d2c09b43658dca4d52056c34f026d001e0d6820d011a001c1b281e503d21a1c6308e8b1da23b0475e8ec31d9e02b476c809f0e25051e327821a815b08240918515006a4a0c42a8857103e476c06580cf028e02b421c835908191a1e04690590d0e14fc74d4687811a0834003836503ca06b45f790591f1211948c5805d015600d428a853f1e22482c09180cb1036207c40088550d0e49727c4c53f204d3d3e97f928297df2fbc952904b24292fbe82c8bef0a7e409c74d8f87241600d428a80ab044a032c41088390aa6092a5f7cf5109523d3a1b2c007041a02341b28f891d163b447608ed7208e3b4c0328599240a3b6404683651da23a2c28a8bef1dae3b0c909865f0d864afc5fc5205806a1b6494191fda64a1262823c06f208e47f476c4f89811a3e2482592751e29477630f8678a0730b0403691aa9f1341640468007041a462c7c4803f03c614fc02e9027206e3a6c7c39039203200d494180ab044a214442a88250eb6207c07e885d019a0c6c80782f705820d027c4c08d041a001c82c918b1f1214fc81a4f898a7e409c81b8e9b1f0e3c4401a928323ba3e228c5c53f1ea1461e1cd82ab013e2c9a1b2d18700de411c978902b097e413a003c043000e462c745920503ca07a497e8ebd1d863b3c76f839104120d94540821b0c9e121a902d18b1dae481476c86c72427412c769808d10f24742902c0430f86484a8fec3cf0f7a3b828c5c007008602348fe904b231647f49d191fd011a010c82592fb0a7e40d480c87c7207947f60038043011a41648fe918b83ca07a497e853f23153d5e119861d1ead462e1c88e9b1f0e4064788903d2072462c1b2821b0c9e2efa8fed059000e083404691fd03c648148f1927b0a7e3d447c3920b044a291293dc6550465482e74d8f8704123c42902c08d000e010c29f8e9b23be481481c821b0c9e2fc2902ce9b1f0e477c7888209153947f604690590a7e40dc81a87c92031477e81a865f1f0d416603791f8a047416481187bd203d412e03790469eaf08c411984190836187c09b91fc9e2b14fc81d4007800e010c363939e800f08340468f1500de01b496c800724093c560468f151db24a740f492fd1d9e1f1476f4f15a416083404691f9240a001c8d58f15096640ea78ac53f206d3a7e28580bc9a0b340c682862e800f412c0f492e103ca06b48ef8467096601847ab8e9f202a3c541cd8123044a02ac018824f02f24b3c00351b388a646ca905c08d2416123c29f92d8a417023416b91f923bf412c81b92e125fa1f1481e47b38a2a4972106d2f325ee01ac8ef800d034e068c22a927b041a411c01f808d22fa19543d9920b0a7e3b0a979d2f723be)) (q (ReplayFast.packedGroup 6 0x4c7e36482d324c14c7676690e6a63320fc1325317809647423b8c77106a53a2e26a8e8aa62701149b34005844a00121b6c6d5009e0db2987c077076a48c2985c04b0da60e2413c53098092121a983c4d3273d16f62de84a4a6071b54027848c8e430c0c39082f4a60349848b052ada55a458297fc02f01114bde8b0832f25e71d648b052f18d421a443c952ef8052021a976c02925cb015404352e1825a0df40b2522f8daa48ba96ac5b109a6412293ac04f248f0b2c1bf8278a45f1394917523b8daa48be027939ea01f403c04145ab8a3e14942d3c5ab0b4e18ba90dc1d3000148360d88088a4171f0c8a140f58d8e139c07a51e7809e20aa8f2c04d25f503d602480f4a3bf485c8734ec1828e3a0426584c11d82450a415c2bd1055474616986c9232b0df413c518b80f6485a82bc36320ad461e03c9206a0bf1b0492e50578d7e09923d9c6c10f65414e364870ca09f139c38750478a121c9281fc6e70e1d40f642d8819010d40de0e78ffca06b1b1c2758710a06313c4389502d8dce137c388502b828e3a040d881c91efe4d448a15027894e1c4a811c1471d0212d42579129258e439a80ec07710550dde185837704e5406637a829aa0270c0c216500f836e3ff27c4c06d014d3e1e01c836104c93d46031839b25313d3e36982789e2b0d2422983ca9dc31a3c8fb4edf81ca11ea76cc185026d3b5e03581dd014d3b4e16a804100da20aa412c6c904ed001602e882526f2001407e4ed18c3a19e2767c85b10860992766c57d277134069728ffc90f714a489448398b3212c424c48358dc61c2a415c6e90d920db6918829b04f20db413b44a18daa09e223fc6d504ed051e68088351e6e044477a887b2286047408b91291ffa3adc0e282090cbe14fc88584a1028e3dfc23f8225104220e412544a182223bd4250882b023a44a47fe81171d6e21ec8a188351e6e0714104865f0a7e442c0a392471d9a07741f790ac9d9b26c48f18a2288ff20d479b81171d6e00c40888ef501563ff4104811d225211fc06590e70a223b0e02184869d7b0c3413b482b90f620ac8a1487b82223bd443d84e109e63186761910a9803099482e4bef85ee0c3482e82a7109d21ee25088351e6e047408b91291ffa3adc43d90ad05ae07a4389915317de06bc7bf92e7102e0104873847b20ba14541538b2e97df3cdc7fe8eb70412276c4d882a704324174225844712270104139487b906a3cdc7fe81171d6e082425081c310f60b3404f905d13620d8410c8447140d21ee7fe88351e6e070c08b84a102223bd438991530556244c4ed890f011e02640ef8f5726fe3dfa250cebd094e21ec8a184c90962454c250910a90f7129c43d8bef0e26454a5f7c4a7096612fc88590e700de010c97e80a722ca07a43e290ac90f70b6c16b9153215a12fc43d90e6906b044477a803f17de450c0f28ecd221611bc03784e1014e047408b82a105b60b0416b82cd22523adc8a99075215a417402f86b50066318425f90e725f64594933848706c61a5c41a826518023dfa630cecd221601bc01f8bef2286079427080a705ae42b47fe916125da16c47bf81b918c13b360888ecd1de93b0699c90e687b3483c1ec826497df044477a803f17de3dfc0eb8ec122163b3608e8ec38a7e44a2760c06b0b9a04740a3882b014d051e08884d709c6454c0a38d0097df3ff45f78ebd823a44a2415c2db05ae20ac8a94bef97de454c0888ef50a7e442c74dc06f27592fbe0888ef5037617342648bef1d1714fc8854bef98c2152c0888bef1a0341d481c916097df01bc5f784d7028d2fbe13e816b007e16ec0538bef215931860b582c105ae027c0519075079a42b41cd8a12980321b442e4bef879a461a43dd2fd0f8a4592434c159088e206e327821c828f450c40d814710571f2485641479dea0284873912905ae045c7fe8eb708f6051c28a8edb13ba215440f82452475206e15382ab20ba42b416887c322c91c5e36d82ad05050d76408880f241e1d6c1329255050610e41ae853985c61032299c059055a4f5223dc5330c2e14e219bc03908f5082e0968717256106ce19b919482f3048c0d98178829301949b94007841605247698007011a40e48e84309885a0c2438e80b290030d241c545f38de60a6a2c1c8551db50bc617886aa8a7b20e441540b381660bd2105c00700da023416091ab1e2a0526003806d23c904a68df926082431b8c788400782423b345f78007011a04a476b84f709c213b476c92751da63b440a4820b022e3a2c76d88510eb6474429e8ecf0e02160c94c453d8f7e1f148c58ee08417077c0f281e91d823af48238ece825304847618ecd17de001c046865f02523b4c0a4820b1d9e14f42f98ec10b3206ec51a927b139a101411e89b7022e489a2f9c5f31db2474493086930d8a3b7c3dc87671dc117ce1058ecf0f7a482c770453d8dc2129c0d681dd03c63b0475e85990932218c9678869208617cc1cb83a30afe3b8476f920d0dd64742105c7c90f8e1f0476c8edf27063b82094c00709c601bc76c87bd23ce3b82090c08d000e04842719057011a14fc02f8007024213bc27184f717de129c0468f87206a409c8ef8129203214f404881171d3602ac01a8515041620047a882251e2a1b8c93086ad0d2249743ab88510636209407e4801811a409c74d8515256248bc90d83b10772) (q (ReplayFast.packedGroup 6 0x1a240a38e811dea01540bc90e7005e021c408920f01920d541be8c008aef4bdc83a81471d023bd402a868902f2439c0178087101e1d6c1a19299072e05fc408920f01924c5c16c905d08021b041aa8264868705fc34481471d023bd402a817921ce00bc0438811241e032497b90750d061b6c8a9931720ba09941aa834305b210021a1c1471d0205e4873802f0d123bd402a808702fe4bdc83a86db22a61b5c407875b072e0a0418d82d9255a1c320bfc689028e3a0477a805502f2439c0178087101e1d6c40891d308ca032409c92f720ea093c6ec8ddd1bb6403c0bf8397079a0f241a792991d3a05ac1a183490d061b6c88593b922a611bc03c9351228621742bb8eb701563a2a0bfd00f02fe21ec811917d204603240968689028e3a0477a805502f2439c0178087101e1d6c97b907522c2195c0d3807922161b84815828290f705fc85683df01921a240a38e811dea01540bc90e7005e021c40891d303b6450c2e4916510f604b480790ad101e1d6c97b90751bba376c74e87c92216454c237807910ba482408f485d808a4c4c0b391af247105fe8568689028e3a0477a805502f2439c0178087101e4de43ad92f720ea3dfc438839b267e217488586d722a605fc85692f720ea3dfc1cd81471d0206f48078ef51ffa08c4909500fa15a1a240a38e811dea01540bc90e7005e021c407875b25ee41d48b0900f1efe0e6c140902b86361d62807d00f2056408c22b92f2a05745842298758a01f42b434481471d023bd402a817921ce00bc043880f26f21d6c97b9075201e3dfc438839b267e217488586d722a605fe7fe81ad044a07c40bf84df0b264b4a807c1ad215a1a240a38e811dea01540bc90e7005e021c409881d101e1d6c40891d301924bdc83a9161025a076c7fe91430b924594760887b2056403c1258223066640dc1cb92990f921b5c8a987550d8a44a63508792a01f0324103900f02cd40de8b0833308b140ae32d87fd22d1408e064812d0d12051c7408ef500aa05e4873802f010e203c92c92f720ea06840d280790b26442c370849890f73b0434481471d023bd402a817921ce00bc0438811241e03241aa887aa01f051c740817921ce00bc3448ef500aa021c40891d324ba483c064804b008a417475b80c724a93b060bc90e701921b04359905d22a60b3c9854e8b825648d243dc26507124172344d161028e3a040bc90e7098e454c37184af2216129c260912925a6164c262914326a23dfc97b90751dea0154344880f26f23ff40db822502fe0e6c85686b185b240c2344c17921ce051c74084af221613148a184c722a64d447bf802f1dea0154807417981924bdc83a81471d023bd402a804d0d123adc2d6817922864ce48a986b120ba00b46308087094e133443d8d0898c31ad401680551022203c907875b109e099438b8439063a0bfa358c0c9009a16b40bc91430d123adc77a86d526064c1c2948c608b5b032497b9075028e3a0415282a9055a417485691d122a505e63448eb7019216b48a980f522523b040bc45ad828e3a04267817982f2051c7409037000105e60bc9153101e1d6c06492f720ea051c7408ef500aa458438b831b0b591a26064804d02f2454c34492fb22ca482c0bc91530192013434492fb22ca1ac497b90750db6051c74082ad1dea02ac02a9161273e121c34786910daa144482e8e8b108e3cde94982829d17051c74080291012483c065905704ca081c856835503ce058a344cef50d12450c27284d318c11a2697b9075028e3a040bc91530db63bd415684a725da203c3ad805505060c6c06491610b5b1f2485687c322ca4eec34d85ac82f33bd40bc84e70d1105e606486c7009a4e7a064d2f720ea051c7408ef500aa3cdc01580c9215a0aa40e38083102203cc8e98f7f02f21a0c37086db2216454c03c93512286477c680c02b098a3b325f7c04704ed1a26745912882f34bdc83a81471d02032485682a91e6e00ac77a8055038e020c407875b07be4a62079c80f26f21d6c408824f1ea20e6c0918689050203cc0bc412586c20982064c0c925ee41d40a38e811dea015479b902322a61b6c15681252286133c299880f0eb61c5c18d8811241e00ac6ec811f17de3402064c1471d023cdc015902322a64bdc83a81252286133c29988111dea0154407875b0e2e0c6c36d82ad101237647fe811b1d6e02ac10480c905ee34061a082cb20ba1ad41ae41258b9a408c8a992f720ea1b6c0a38e81055a0f4c015824f1dea015468080871022203c8e9920f0eb61c5c94c8397024a442c81590e709a64c0435686b50d62417493a9164a6030f4c980931d06aa0d9c1fe93218596417298ec1471d0200ac132923b20b94c062e687cca0571acc9dc85850f9904960158055010e204423380f7246a048c09283a69a03051c740802b00aa458425384cd097644a488586ed10664b4c7bf8593024606c4041880f26f23402811c1471d024c74815910b25ee41d4990905d054a4584371802b1dea015416c90232602021a98ed2f720ea051c740932120ba0a940158ef500aa4c749b18088a63b0b64980d02722c2203c3ad881123a64bdc83a81471d024c8482e82a50dc600ac77a80551bb24c0488586e10a7e0a0c894831b0eae1a44827835d0d82439a980d3012286137c3895301828e3a0401593010d5a1b1c98e5321a2c2) (ReplayFast.packedGroup 6 0x23348ea87ef0e4e1b2c3c483890ec61d842a886f9152e0b7c39c828f0d554ef6219845d07be0fbc5468a53013e07c454c816b03222a6c9ddc79d26d14e469c893a4953f2a7c531843320962a629d5c3df26ad468e9d583d30fa2468c22e53b78c96463a9d5d3ab07a6271c3e88649275a08f49ab8a62a75b05649d853ab938e1f449d593ad07a64edc9d7c0e323994eb69d7864927460f4c9db93b102720f4c9dd93ad17854eee9ab8b5516d62db43c1863b23394ede11e8a63150210e422e53b58ad220b29d7d3af0ac64eb49d9cb550e6a2efa9d8c44f04394ebe2a58762a75b10c49d453ab8fa24b149d4c3d308b94e9e071821aa74b1fdc33d53a38ca617dc33c53a18f021e0c5fb539b8ca619ea9ccc6f305314e4e2ab8660a72318542e2538f80e60a5a9c6c7010ec13de6414904907913bc67bc82251de14e1e0ac8218a70b1b3c13b53838c821f829bfc2e301f60c829b9c077052d4dc62b3912aa6df18cc2f18660a6d71b4c36787f2a6cf1d648ac53638bc646329a1c2e305fd464622791d495f71ccc3b14af98c82490a57bc78315eb10cc9a149c78fa22b244e381ad15ee2be41238a4515ea2bec32891b723212bd657a87d1159210cc8254af78fa22b2457b864715e618c4324924315f54d7e04f83fb03e52bde3e88ac926be271c3e88ac9086611749b193670cf2194c57b83d307de1e7455d809f03e22bd40b593698ad2174c2d15367835a17342fb8af515ee1e742b483e90b3e464429d81f70c7e18429b1c1ad0ec61d9439387330e6a2bec57983e90f921f1456f9191089207dc3f98af50c7e4d8c33c85f715ee15a430885870a0a11d429753638c3e14d4297804925f54d7e2a5856315e64d6e39a8762938f1f444e383f115924d5e219845ca69f180c329867ca69b1a843a5534385fe102c1b450e78d96022a3e8c7d121ce2bec8ef8a45086a4d0a9a3c29325654d16405868ca1cf439c3e89253148a40dc57a534388ba0fbc19f8abaa1cf10dc3e88af9048e18dc52280ed21ce1f829a0c44b01c208640a881571efe185c047802525364cce08880bca31b1574330516980f207c2845c5630c8e19e2772c0dd21151f468c6916922523b943e8532f87ca1172772c23d24263b9499793330f862a642e9877f15362a7c32986490cf2152c3b25333867e294c389870121293b963bd81f90bee2a6c54c85690efe2a7c0bd8a97105b18ec41647d1847a45a477285cd265e0cfc52987010fa1422e06980249dcb463411e91692666422c19d833f022a29cc529871301f61c04772508b847a45a48c69213266619fc3fb8649264619e454b86530aa22a6c84585d315314cce11e932f87de0cfc529532d86920e3a991c56301ca1d148b053218c3e14d298ec4750a614c4e29892938d9a4e7a8b4c24124a6112c121823d22d2288c95091cd043218c45fd815917ea2f1493ac78524cb10dc3ef518d84820f4c93a823d0486463490991691446112c8e6821917ea2fec09c8159178a0d143c2843ca31b46349299128a31b46341e9840708b9463693a83d325261114932864b2319499611e931d24ca158c9898a96a4cb08f495e8649262619e454b861f0e8a4992949d29324e94c762fb8a9b02ee4c02989c5070aa21e7c1d382250a894c063d283a68a37141c28d48318c9620c410e804501ae0544012517f889645fa21ec43d06d14bde3778298a5270e5c19f83fca4eb0f4c120823d24ea494c94992f388621172956c5510ec9494e2259252a52744a454683f7150149d6121823d242645a45118be1239a0fdc5fd9199178949960728534a4a7192c7bf5213847a090c54e422b81f608aa905c159071d09a6134838ca3bf03848e651d18f061f321d2c27f074945fe0708218a2d3038454e51658ca617dc33d5161a3ba14d28a9ca9f228718f48e45129a4a6091411e89c6a21719548c250e78e622bca807c457201d42b637892d2a0eb141c2a2505d8d321c2a825c63d0efe1f7a81bc77f105d40ae3cf916ca0471b2c894874a8ba312443d285d10ad2167a807c10724393ff6287862e9eff03849504f5b8d961e3c35087469deb012c1394ec18aca1c4a719c64b2541382603c91f89c0b3b04704806700ca3812704cec11c66018c7044ec180ae016402d8f5a9d6f016425c86e1011249b424c4e8b8d923a0602082769bbb138c8254ddb838e3e1c6ecc83f0001300601d9057239e1722411c07122fd1a2637082828d071e4c3c6834924c90d4e09783528b5b01c49a281aa8aef1ad40168811101e483c3ad884f04ca1c5c21c82e30aed03260649161066a4bca2bbc6db00b24a641e7c34508190d0e03a847c836700bc0e9935f0b9105fe01593d524e2208a0bcc585079d051e03981b28193051c74092f720ea03240bc82a50b5a012c82e4179828e3a040bc90e7005e032497b90751dea01548b08689010e20448e9920f02fe0d0c0d681e703b2450c7fe8f7f0b9208948b28ec127724974341930b20ba49542bb915310f71b14930468382fe4c840a38e8102f2439c01786891dea0154043881123a605fc064834303ce450c2e491651d8249749dc8ffd03b23dfc11281ad241e4bdc83a92550aee0b648a945779026207463085e3018e092a1a1c17f0d12051c7408ef500aa05e4873802f010e203c3ad92f720ea0d0c94c83970aee454c35983ff02fe))))) (q (q (q (ReplayFast.packedGroup 6 0x5014253817318a2011c0378d87096612a46e08d6d05aa209407292bea80b05cc628804704aa080c1029219004a11bc6b684a91b0d221e443807300f63676a1f8c7499cb0c34023862d03fe186c10280ef08fe14ba443c17318a2081402381ff0a96186c31682031073486429781f5861a03ba0b9c88718ea07d40b993d31a6507d60fa94051856152c316861b017e14d425384c1053a35b20b9d405185609f40fa8173054250b4364943482e707d412a94051856221c63a854b0c5a186c05f8535040607fc10288391b8205cc90c82cf1ada145448c8a55004a012ca228ce482e700a402c8087101e49643ad881104fa093c316861b017e14d40ff820100ea01c46c38cb91b3a119c3708e9d09320b4c0bb8173157a28ec060923490735014615802900b2021c40891d303ea152c316861b017e14d476d93031ad907d6a028c2b005207d468888391b82133415994251a6601642bb8086a84b221c63a93d3865a509241cc88718ea20e44038d3290733444a1d8d6d27a6501461582a510714f4e2a5862d0c3602fc29a84a710b120e6a028c2b00b200a44438c750402021c407875b24b24f4c10084d509d6361c6d786e11d3a20e424c8283072e32e42c9831b0b5950eea028c2b0052221c63a84c10f66216c40388191a660164a18c2a5010d5016443811118e9374e10182052809221e1018205287630aca238d330a7e374c6c3846f0dda01bc8fb84e31b82026c01282551a2250c405182a7110e3392a24c3670b0a2f22a23d43b185640e46e954458412325aa21c80d0dd2188c314807b093a47dc25284df0b89510603b83b5052d50fe29f8d86a87b12d426684cb1b0e37049a88daea87701fca1cc0f1286f02fc2a5811ea86b49846e954338bf617dc969543181320284a17d33b23ed50b669982ad1b8150ae0048108a85308046068c2727fa05c2a13c23d14a950961028201284701cc084542194b608f4561541f9b320ab4693541d8c8a110c3f04c6b98e212cc635541ba832505a633cc71097e319aa05c203040a08040b8809b014200944e3c1ff0402271c43e824911b9271e12289c6977f0804a058245177d406603d9018a83314fc6c54d139a260acc6e254178c5a188c30d862918ed45d61e884029b3b34cc65c8d871a9e367437084b5267d05368ba814ca82b3064613540f8d861c3a448c4b9112135fe0df85991d6d35966b2940f095a130c6bf4d659aba35a425b8d64a81f503c6c154138d2a1a5c01253e18d9a010c27493e0a7974f2c66954118d461a542b0874aa81f12ac6d5540d896612fc6ae540b83fe080446888b911c2090c2a78cda910f07fc10088e7110e08ec45d533d8e324cf2a04c203040a11b40218024a80f12a46b4540584aa01040125403907e0982a00d2150b893116014802f18894176361905d0e9530763748c1ca7ff129c257847d1b05232602588c8983b0af43864c19983a12b460c53fda7fa131c2668d60a7fb308425f8c18a7f7204404153f78d9a4fda9fcc17119d54fde293808aa7eb016c24c53f38712059a9f8c71924fd4fbe236846f09fd4fb610181ff02c14fae36693e0a7d30edc3d652c9a59221ca9f3c22513494f9610182010b62068a9f1c6cd09ca4f862938488a7b7016c15793daa7bb0aa49edc1d301114f6611e88fea677080c102933aa7af1b0c278870a9bb3376413153d382e233929e8c4d908f94f3e02b81b101054f2e66b84ad19c14f2628c84c724b94f1e9748000a78719d42b352c78dc64b1a9e0d03d24b94b761da92dca77f1ba414d53bd8b5e0f2a1b6c6f500f60db29d9c37f04e94ec60638212a75b47340228a9aa70f06540cd8024a6c707dc31c861091930e24464534588da11c429752758f121e2c355524388aa195c0ce8234a4271a6c3478792a3d3140c27d86e70949474622a81890461468e32b818b0465464632b818b046944a622a819904612f1e8658e67095e43ca5dfc8ad143b090c44249c79106090c4544943898212fc73e47d1a19e395c26690e282e305c44e3824122521f4450e80e3239a289450f863d0486250c719844724ea281a3e8c2e702e21f444e382410e6a27a257bc44f0fdd250e1208a2282e3271c3e8817112852a7e3289190953719449d849438486484c54d8943239a46645fd4a9b96e202fc0718bf10e6a2a6c5fd865127624eb409c8bc517ea0fa457b4a9b96e2038c57c8bf0953310cc9a149438ed62f1249fc6cb23d21d22464c6d304f5231e32893ac905b18d49b1476b888e4e1a172c635248505c64e3823d0fa2271c8d182e502e11bf61f483df1769162e0c781f085cb1f444e381f923460b9424bc43123250c0639a82e78aa21d8a172d3b717824edc5aa84330c960b941738bc32746152c2b193b30ec50b9e4a1893f0ad2174c3ce904b0b462f1c0b591cd276207c406880db02a2023c01242e5a76e17dc5e1856920962f1c8e680e3105a2efa0bac3e923a105c65318a9f277a2a642fb8a9b0ad2173432484330f3a11741f78a53013e167c2d1816b044a05d40b881eb02720fa4540844907de294c1ef8a8d15361e745318a990ad210cc46388cb092e232417287270fe61dec3e5858b0ebe45da172c13908920d243b086f90f8a1bf42c693bf071a097417e830108160b9c17280350ed64d129dfc7891ea60e2406482df051e1eaa464c4491192) (ReplayFast.packedGroup 6 0x7a461e8c4d11fe310410080a1023a05c425e84c31b3123fe4e381a103ba07a4311861b04024f84a0484d70cf205c408882010e0a17b465a8c71044a23fa626cdab1a1931066b68d1e8fd304444e381a105421fa43618713013a4cec38647e9938e06840ee81e903c606b41508c3d0fd2129c04e8c4127c2344431686230c3618a46268cab18c6343c6828c811a1a33ec09182250b321b6c8194c4d8c52188c2e18c651b5631346978cad1a46320c36c8123044a16648194c4d8402361c69982a71ada32d42be82250b322c12620c203040a13e490c92728fd3068461e81dd0c4618a40f485c3138e080c10282010fd205c46b293e12432001c6c38dab0962349a61ec2a120822efe6248cc8938f023c0d047e98402332c6978d231a5612dc0b841a1938e0a84101820118921fa4655806b034606841dc83b5022e345467d8c41187a343c08e808d177e4f943de8d0c977f164c31686230c3618a468285c10966019c40b920519fd1fa63f489c7054201b40358cad054e32d40908cba8fd3319c15089c70c5a188c30d8629022e30f46358c7f0fd20ee41da8c4d0b82205c64684f30bea14c42538bbf281532361008171023a349c9238c89a80e360a626c9c70542319c61e8c6b18fe1fa41da83b9022e312410093e51b56322462680a702e204740218d27097a35b2626c2a7189a36ac31681ff0c46186c10084dd09ae14c433c8d271ada145432f8aa5160208ec5154c899a5e1ef469d47e98542188c3148cb5054e32b424e85cb0fd2171263fc2a10406188c3148201034232d41538cad093a4e242e54c6b840608040d18cb5054e32b481c8cba987b080c20e842304021b0c9868c3d03461c3420186e907a1319e1508c49138e080c1008ca700d6068c0d083b9076a332461e9040989301046884c3d8e26188c31484e309ee17024e3c2a1138e009c0218041007a00fc63586910d321c6463382f70e7a1cec6248c3d1992334c360811d19b6145463f82671082484482f8edb094e1c3c6704c7f98fe0d541b38f5b19dd312608e8009007a00fc0218201013605c4387811123ee3594a0b8c8928323122633c9c718d61a6434882a119260474004803d007e01040218201191a026c0b8870f0222319c8fb8d649927271c01e803f0082010c08e862d0c3614c43a68415084630f46648cd318fe336c28a8cf70fc60e4ca248cee991b18b420a86230c36108c298867d0e9a10143f1839298db1b0c3a54c678c5a186c298820102e232240d78c490e26319a624c1af03fe08046248d9d18d9319e1008c67044a273c2ac89c899171b0c81f4c899912323425484bf1916324c361902c98d7271c004803d007e010402182a10c5a188c30d811d013604442988c6b0d1e1d1c6d787e30cfa1c4c201860719ca1bc424e8c9699cb05ac20e8423040233926d7c41508464a12672c3d10dea37046b2817119b6335c61e8cdf19a601942cc920498d7271c01f8041054210542118c6b0d964a1264bcc9719c931ae20a84230e8e4a14007801124ea10124e3c16b054218b430d811d1b5e044463580a7022e4c1c4e38531279e1d2c19d82a1014e4cec316861b138e14c414d93e726764c1c9e7862d0c3614c43a380a7094e080c20a81ff0c46108c95c840519d6502c33e87e302c20e4a9f3c6230c3611bc95c8ceb177e505c33c941909ee349c04653cf84060814a0949c78c46186c31484ef09da502426b85c30cf2095c00389c720814cfe20a861b0e9a1d2c36587eea60f080c10286a30d4a0092939d2731a4e319429f8d871a45319663882a718c949ce311862d0c3618a40468d050a7e318a635c06f00da04446d7811d054218b4311861b0c520804048871318d602346828cc91a1e12cc0b84c6b8402349c820817118d6491c29f8d82a48f0a9c2598d229b5736ac1538d2aa083332c1538ce09a4f349c1538d989b8336646c1853f18e136be1508d109b3b08249f34c978c52188c0b585c31a6635b46c38c971a1a0a9c6d54d879b060a9c6814d6d99fe0a9c6b44d3399260a9c6404d11861e4e12672c6290c4605ac2e18d2b1a46347c6418c978b3215f40da8a2e98eb19d48ea4c61a4e24f52628c85b10320002615c6d3248d02be057876290db1b7c820483f8d920b3c3874839907e342a0b9c86d24a902be99f8c75287e02bc0b98c51009220e426b806f285d20e60b98c51015e0124236933f18ea20e46888c2b005a015464b8ce5027634cc6b6808718c2498c6e04d6d815e05cc6288049192e30ac26684cb1b8236bc36393069a9f03cc0414c97a67e367209dc203040a095c03d8024815f4cfc63a943f107234446b686c1007611942a5861b0c5a14bc99f8c75049a05cc62881ff040a045c61584c100aa33940438cb910220bdc8e9920f01de4ee413280450872325c09d9235015e0bfa672c2a11072344415282b3055e34cc6e094431a9d32e6360803b110f49cc92a483982e631442a5862d040607fc30d8205008e20e46728d87110e32e4038853f18e9221e672888702e631440b5933f022e01f299fc173021a3142672c07900de30ac029817318a2152c6728cb9279e221c69982cf1b821b6c99f82cb1a9d4f3e4438d33280a014ca128c2b096a133426084cb287a361c6e08d6d1b5e32e403a933918ea325c015942d05420b4c9e780f31a9d50b6364902ca84b)) (q (ReplayFast.packedGroup 6 0xf1a68ad17d02e1344e21b904a9a1f19141094d0d8c9e4a82682c7450fe1340e02082cd1a210c5e023831704f533fe01786b30db233fc0448811101e474c92c93b90ba64fd267fc6d9005e1acc2f585df23fa4ee214fc29f04691dc609787708e2f016438b4cfd809a123267dc6cb26ed33be33a87f499cb12ec2638d5c99bf47b419e923099a30d9c13247e9815e0c3c367841508461fa41c7827499970b2c9d94cb580e20422655ccd319be12ac66b4c718d8231c2649c6c10076324a653d40d1af612b46b04c71807631c2649c17906ce3b3a646c6e100ce1d6c79b4c8380761b0492a4c818b9619f43024c3d83fe08040b88565187931f600c929098e349748e7925498d7139c9f54c679842071c975884098c7091c12189a498931b046ed4c218d823e1a0bec83d26f205f260ec6b324b9305626893ea9823011c6314c0f8dd24d4a3f4c04b1a2106860278d10800b04ec150862d0c36319c00281a10d9e34441878047009e14c463e87e91892309c60882ab18291fa60d082a11a220024002813b23561fa46558c2e8fd31b3c60e41a1800a04ec1508c0f034230543f48c21184d0686150813b000a303c0d08c2118e10686150813b000a303c0d08c218d861ada607cc81181e30441518c14800b0a8400280091a22319c09d8c21062a31ac361930d0e261c343748c8d083a108c3fe811f0bf601c48ba4c6b98420c54150800500123444633813b18d63192610c2a1000a00246888c670276320c632807b00e6325c689941b1841320e64182a118ce18b4213841d0c361b0c09087130e1a13ac3748531021a0ce41a04c8d986e345c1528d3e99070a8400280091a22319c09d81ff040a03bc6358c6518ff1b0c63e4c6b80e6047a002cc6702760a84101841d0846081463580051a220c3c0239219194e31f43a586990e32047c9e98c7f23ee12942fc85b10b5e45d263fc20109fa50a4a0f8c7f096a4fe263fcd83055a348a63ed31518d900166358c6702760a841028201000a1c4c38684eb0d324cec653874b06760c5462fc109023d0016633813b05423194002829b20324cec09d8c6527a6047c62f804909f90016633813b18ca4f4c635833b000a1a6499d874b01be047a002c2a10276319463393d3082a108c002811f0ffa1fdc3f18c5f0bf617d420284a5072613f402693ec98bf04ec4298c82800b04ec6328c6727a6095c1018205000a11b40128049023d001609d8c6504ae319c1018205000a009423784fd1905001609d8c65054248c41cb930f06760c6c8d58c6727a631ac20a861b004e329c3a5874d0d421fbc99a8c83094e13f42528593185e31fc6498c7d00ae02144079379000a05f40918c5e98d7319c09d82a10d1e1a4436686c30d9e4f3c6538c650536323419d933e98cb31ac6328c26994f18b430d80df0a61323664184fd0ffa17d42524c83a852323463f4c678542319c6538c8309e215842b28cb518d6332c347869105360cec3fe933e9997329c1508c8309e2319c65a8c6b0276068463885650ac2139408d84150c36334419d829b0d361a6499d8ccb0e8d33466538c8309e2319c65a8c6b0276068463882570aca1584272811b0406105430d820528221d2c3a680250d42332e0289335195932d664185650ac213c463382a1082a186c367830f01161d3465593b3195b1ff43f74cab9aa60ad46e24c83994e319c1508c830d9e0c3c81882a11956338415682b51996334424e93b319e61edc6774cab840205c4381820102e2081410192191ad24ffc6e24c83994e319c1508c8318d646ac6894c8d840205c464682b3098e33fa646c20102e231ac6b491f1095e3232641cc670542320a653cc670542002468893e3194e32ac641c6b1190532ae1008c6b18fe01ec0b88c8d095e12ec6b44ca798ce0a840048d1109e231ac6898c978dde0cbc95c4c93996a0acc6554c8d9b060acc6814c678276319c6138c8d0ac2324c60782a71822325c1978c2e992f04ec61786ef2571324e09d86cf061e022c6174c8d8276319c6138c0d04023226382817098cf0a848184c499892319a641c8ff1903320415782a919f5320668d82a519f931fe66482b319c131c66a582b319f9068615a81a098d731ac69782a51a1d31ae15682b319f5319e6a582ad1a35319660882a7181d31366c184af1ad1312615a82a91a5d1fa615882b5181d068661382af1a1d04ee15081a102761fa4100817111fe40e43828dc4938f32246cc48ff8dd2503a0d0c13b18d60a8462481a111fe1c4c4e3413b98d60a8462487e90342188c30d813b11fe271c27a8c66827704ec03684a718d60a8462487e9189a188c30d811d18c9313681c93d300da129c62684f309ee17d4003941b05623662635c1a118d640e46a9413b88de026c09d4c6b83420a8462488ff1a961b0c3f486230c3604746a9887918cf129c04884f718cb19e46264c638d9e0c5c13b4c4d83fe502c61ecc3d188308f412188e0987b07fc1008bbf9172091c48147e98fd22efc9ba8cca977f068466882a105462efa4e3cd0f054634ba47fc8ff05620aac67d48ff99fa0a9c68d47e983420a846688ce105622efa0d0c2a10c4618a410081a103d207744e387e904ae1274a0485c526ea02848248d6502e2493a3f4c1a103ba07a415086230c521fa447f86c309c650046ee48ff938e1fa42378dd30342) (q (ReplayFast.packedGroup 6 0x12ec73254ad8486091c52354ab99fa0e32631c24918c5418e36684849eb71b347ad501f807e45d40534ab987de0f7c55c501582b60142715c435086610dc5364e278bde17642f18a2e9c4b38ac8068e27054e0acc712500d9c560ad41558e249c4f389c156900c9c5738ac80a82a3055e389280ad063054a3902715d01f202a0aa471554a98da21e327c3c445009201347c354a78696054c09b54a5831617e42e154a3886610dc49c5049a35e412421654a18d361a3c3c6540984aa096ca044d0d81c63432a04c6a90d2e5022a4fc6370c6a18cc5ff549d8bb227ba939d44b24e5526e31b84371a261f844f68737144d526600a800902cd525e35386950f25520621882e3290251841ab845c9e333a841048f18a1cf2bdc8738a9ea92b1b4c3c74c67805e319a767c6cf04f50f961f28b2d07aa2c8a1f0c0e702ae086209dc13b06310e9613f83e11d9e0e92a49c2971e6e01dc0f55491886e1172a47c0f123a1521e3278157290d523617183cea91702fc8e6548988620da2a43c0e9043552165c683d51731520e21b87e08ee71bc43b9548185c610e420654138016006c0b2435f95364eb40b24289a8260a2217ec40d06be0bf2a3fd05f18061cd45c0505f8e62417a682c44d1a09283e1f483f1141d51f6226842ca8f71b443c954798d9e1d1aa38c3e928e151de34f86a50ea510f63c28141087938c62188e30a8eb1b9c35554738ad21622a38c3df1775511622a94448edb1db490987aca8df0a3c16f4e3187d2117a17dc40b06ae0bea68bd1d1031238c468b546d8d9209e221dc43b0c7e050c108546b8d1e1e3aa34c2b32151128602784a0a8cf1b143c743e587b60f945dd5425a84a3eaaa32c61f0a61518e023804507152fae3cf8beaa8c310cc17e545f8d6a0992a2ec00902c142d622490b50fe5516e026838a829f09ac0a75459888e5162a2ad45500820e2aa2cc15917de1daa819c69d0dd640cc0124e3b855638eaa2bc6a10d321ec2a2ac38b289609daa29c6cf0e9106660cc819300493a9675287c51d69384637792309c1f386c70882a71c1d50eea1d8af6980b17ac60254518eda1c543c6544f8ae218ba924d2490f1926064c08985004905be3d285d50ad205bc2d1544d83fe467c327898497df512c5f7838aa8970e2c369838ea89301e40d342ff88820bfa75ec3491d7942d61c686cf21694d4e0ad9352a88f144c6d554458cae067411c54438de21eb2a02c7a10ad2174c0bb85a2a46f1bcc3d64e35a46e0222718d405079538967188e25056238d2a1fd40f0be60f2a9fcd3f91c263e541568faaa87b0fc4456543b87022a6aa1ac7fd23a950a631f9428a85f194454d83810fe550b631f8435285304fc1085425854e3e529a3c18d268d507e34e86a30ea509c63748270a8330c3c1c6541780260a5aa09c16b044d2fae3ce8beaa82312b472c540f86920f1aa06c23500e245f2a05c44502ba039c10c42718e1a111413854098f1a0e3218ec39906394f3e9e78e3a84e309c4362838ca80f356c6e882b11a31501637980730535500637287aca7ff15d431753f9a7f20aac1548e1aa7f33e6415a8e10a7db0dc4216431d863a10329f5d0691c760abc80b53e785623e0a9f2c06b034d4f8e0369230a7bb17548cd53db82d608d29e9c009052d4f3e71782a71cf9066e0cd8232a7674ecc1f683dd16594ece50d83db13c14ec61ed8b12a70710d42198a6aa6f31d64802537787be118a6e9c4451ba60e2a9bac3ef14b54d963fe8fb2a6a709ac1c8533f8e4e1f8c17e825d07194cee20d8318829f056c1c5414b831e126c2e34003829e000c0a5532387de118a990c25b20914c563099320a60f18c48c752eb8fae0bb4216449f830e127a96ac6450886084295fc3df15294a4653d827f14b54a1603b829aa4e71e341c7524f82aa057401252478f1a0e42916c3f107be286a90cc3ef07be2cb2905c3ef158548161f783f113c12bc61ef8af085171084209842705e1025e145809705bd472e2108413071945d60a980248ef30d343bc50b5871a0e3c0258276a13724cc49b86aaa0bf1ccc5bb504f8c821914552504986960092820c2a318e140fe6088392a0670bbc19c42f1a35e0bc4216501d808e2092809c6930d1e1ec27c3cdd307253dfe222836b20253d6e024848c9e6f01b414b4ecf88160c7a05bc0b705e93b3617690469d7b11542164e8b808e3af26edc7312705374e210831881e7111c10e406380c603ca67fc4ad19fd371602c93dc9b8312e49ed417f898605fa672c6492645334615e901c8ea3002c3a84ca78d7e33424e3cca7138d30666728c189b5f111c9054269888a09a2299c4cf0a65049601b81248f671b1c827403380661eca510c0391d9904ce09991ca83f717b4510412b83f604aa697c43f1a5d343e2218d0e99971b4c6654dab8076417a47fc2c311fd1a2603386889b3b01e49f24d87898a4d920bcc03902f116f637685bc9af7112c7bf437785960dda6b6c07925a93586237922c90e701944394d5da16a1edc3df87bd21350c5e36783168ee30dd43b84cfd8da233f223fc04f08fd2bde3288af685ab0b547454d5389de4afa6a5c07b209134ee31a8d338aba1992697c643276134ae2ab876285130a249594831889620c2693c0e10ed5348e31c86629a3f0fc4231414d815600c40a64d1b82da089a68bc18908aa) (ReplayFast.packedGroup 6 0x1f14a9f8766a78f1f5c315842b0c4218646ba8d5f08de1dca9a4c7d30fed1d9e3ea8db71bd616cc3b38de0a5eb1f243e28db6a41b1f543e9878ca37b013c9f94d598fa61edca508d56909321241678d4c909321246a19535196635443af8d551ab6351c3758d5919631f4c677953a909321246a282cf1a9a0b3460b82a119fe35243e98cb31aa21d7c6ad8cef1a8d21263eb87d504aa11bc4248d4d0d9251d2424c6af109235642378cb10dda3552658c7d70faa0954355826d269121263ea85bf0de21eaa357c41f084a0f1c42486af1ab21f548de8d548d5f0b344248c171a3a016465882cf1a9a0a8497a884b25d21abc90684a7098e48ec6a1520d8f6e355c4648c87005648329a4c7d50fa61edca4a8d568d5f0b3c4248d4d1a3a0a8465892f5108e474c1668c17061e0c346a88c430d5e350c70287972a9e330c6aa46af80521abc9e452ff8a324972424c2cf10924be63e987f71ba134f63dd878d1b9121263df884899671f5c3e98cb299871f5c9464cb3861e514a424c2cf084a107c1e382cd05421f544248cb3288630d2659c46f0fae18ac3ea842b0c42186412a8cc31a6232bc69e8057037a1bc43b995350f6a1b4c69085af1a7232dc6968cb31021330e02c8c130de23734661903b037a212c9748cb71aea0004702c4a7247532de26392fe9827016423787d70faa0954a9a86ab0da6304caa687b50b5e1f5431086270f5a1712609cc130faa32dc6e68d6b1b9206f43da802f011216bc4088dad1967474c6c34c138faa304c6e68d6b0f6a13142d78dac98271f5426784c71aea47fc6b34849859e109420f83c7059a0a8460995351092549c6598cbf8976131c6af4cb3859a555460f48499c0a1f5442487ad1869212665f8849196532fe3ea87ad198521261cd81bd109221c481d8d8490931f54424884b259e4ba497c80890b2600bc3da8d7499671f54a9e4c13859a38141678425083e0f1c15086d7196634c46098caf1a4a34f425d8cbf101e49649a44cbf837a12ec0004cb3859a0b3c1508cb30dd6373461a8cc31b2212ec81d81bd278e212a659c2cd1c0a0b3c212841f078e1bdc659839b196e1a3c3ea87d30f8a1e3465f4cb38dae0b3c16682a12532212442592cf25d220ec3d785932ab236146598c1f037a4be425384c72476357aaacc2cd0932129caaa84bb2aaf48eca935555894e0b3461484ad2476306aaa9c79d172d55466bc84af187125563ce8954aa9f34746588d4510ee3562a00c7d52801552eaa58d67097e365aaa6c7c51bd5552e26184c91ac555266d387bf1a8d4136631904d0482091452655479ab61efc6f955458b623822a94d52b2a51550eaa184b3097e357aaa1cd7d095a358aa94d5291a9155063e48d80aa7f1b4c3c6553d8f5a34f2a9dc7bf0f7a3522a9cc68f0f5554de375875caa6b1f5c3ea825508da1b5435555338da61eec6e455318f7e378aa97c7c51bad54b636c86db1a4954ae3e487bd1ab154a63df8dbaaa4f36146b584af1851549691d855f2605548e3498574aa4308cc0b8471f8e3e18baa8fc2cf1a21547636482cf061e09d27c1ce0f05660ab47c1551b8c6e198aa8cc5e329e1545e2308409064153ce220873329e5545611a8170aa2300bc35c93b8a6db01ac01f936ca1b34364a888e629ceb39d4a8a90ff096a4472a8ac4b9099643da73ace751cda12c473153eba7d60aa41518e2eaa270d841b18f3aaa23431c26290fea1b3544473a84af21b1544625584b91cad543e071847aaa1b0e5c3ad8e9ca03b0b3c80e5431805a50c2a85c30d08fd4076186901ca5171b8494542678076099a8b3d50b22cd517600a945caa1745142bd90e8962b1cd458a55098922167aa83c3d508b9541632d87fcaa071b9c96950478e72411aa80c7fd1a0953fe3808faaa9fb176433154fb80e64efaa7cc27304ea0024347923099ff016c67f4dc1805a37023a8c1ff0ea153de1208d1aa6a70fec9a9504f8c6e413a653c037194d53d6362937a8b7b01e42de435d806e0d722bbc2ad0aed082e038820aa9e718dc3f04f7980f23de2109c435042553c63198662a9c716c4a7154ef9c9e12fc737549d8bde5272a76c26f202953ae009800901dd53a63d583cca9cf178c5244ed982a63b62a72c8d70efe2392a71c0790945538637a86aaa9bf0e24a6d4f5b8a5a3d6a402c8050b815376179872496832d0459885cf16652d062f085d716813e1e7c38486a997532472794cb1cdd536e22487f29d23146474854d982620582a6bc6510fe5535626390c89d7b080475e54d3a4760c3423d54d188e61a9c34e87ad0b81493e927821ca99f11cc353869d0f5a172aa64d4c921a212bc87c54cda992393ca65c4ad1cb5532625d84c721793b662b88ed8a4e72ae423145738ae649caa63c29d090a34243688390a60b1b2c982874ea98b1b14364838ca97352e4243542f889250ba603c04d0721176ea628a330bb6301aa62c5e50b9e28daa61c6390c6a18cc5504f87809e3e1aa60c79f152552fe2ec85e3160952f631a863312f552ee22492750fe552e6223815d009208629ffc64d0a5d0d361a58425069a4ffa135c25504ae0b7a028c26b00a1518ea3180eea96f037c0124ed986963b62a5ac243048e17645255425a84a3e12a59c243048e28eaa58c243048e22d2556c6370c7218cc5565175808a45d2a57d0f1222a)))) (q (q (ReplayFast.packedGroup 6 0x36943e98cef1782367a677c6c90fae1f4c3a34c43859a0a1c6088c431b3d3216598877f166d310e1438821091e033c16687d31d160c3436484fd166e2cbc39b8b0e98770e741438c3b022e312a61dc39d050e20842e48b1f1b3e0b349858da50fa62f0628c8b3f0efe2ce259dc03525fd2c7e3eb87d328f10e762e4839d0a26145458f804b059a1b2474582cd1a22314a58fc5150a260b349858b1f16760b349858c111aa254bc6e14b3b988631643e28c4e963f0b349858287091e033c3e9919506fa1b3c77a8dd718a6552c27c81e701c2058a1cec5c9050e2084166861916722c7c1ce837d03ce3bd46bd8162873b0a1c41082cd0fa62cfc3bf85c9059a0a1c41087d326161f5c1ce8dc90ebe51e46eb439d9aae0b3448c87d70faa107c21282550d921aac37486e5079234e46f5839d16512c7e166828710421f4c59f863d1232033c597848f0fae1f54310862704aa13e436486ab0dca17043bf919d167517261438821059a323c58f85c916720b343e98b3f0d5e49a258fc2cd0a26145464c8c11187517261438821191e17243ea87d30f1a0a1c24780cf059a1f5c3ea84170fa6109412a8ca1071e552c13c801100821aac27e86e31939172616684170fa6109436786d328963264650851316722cfc3c28b1e850f54f469682870b9a525414385cd1a5a2f042e4848f019e0b3467f8cef0af63212696cbc1050e17342e4848f019e0b346b5953d1b9215ec677cb31023a13fa5e0c5c919de35ac14385cd091e047427f80cf0fa654f46e493a10f8e15ec3dc8bc11a9a37341be8d6699df047414385cd091e1f5431086270f861ef4a9e8c331bd60ab48228d38995f04649504287850e32bc6778d2d0f8a3522696ccef195e0a1c65f87c51ab532c602d802b038e0222657d5430faa1f4ca9f8cae9923545467c428799221abc1438caf997e37ba642c11d18650a1e6488cb1050e32fc6f943b78faa1bcc9f442879922172406787d70faa32fc6968d670db255343d587ad0b2616cc1cb83b7190a019c951928b0eaa219c18d8286990b34846428caf02f201948fe554d8dd64a8e6488cbf1bd1359e6b58c9502f2214492c954d0faa1eac3d68593076e4a2c6984d2d8b92033c16687d5232a0df40f38ef50d5a1a3c36784010f560edc2c9811d1a5a35ac6148dc31a6200bc945885f23a60c3492e8519189d34b661c8d41055a5552648ccb1091e033c16687d50c42189c6b38dbb0d5e36dc6968c91232a1a3c3d592a30f5934b624787d50c4e18848228d2d02f2214492c928b0b2648cc6da554b966e2cc43c28b1caa8736dca9ec6d32419476e2c986009dc3350c6b54cb199de476c65887b7197e3b82658ccb119dd549e3eb928ea667010427992e6a3b717246e887971ab21abcaa3519580964652770c6af1b6d33be2e48cef1b5932c63cb8cb12a8d35666e887b71bdd172677084f11ab21b241668cb324c21c3437280cf059a35c46da8dd51bc600bc35c83c110be474c2e48a211bc24c2c64e4ee1822a0b34364870f019e188420f8e059a2a33b26accd5909ea3b826acc6c9059a356461987130e1a13c43728c250f7230d26acc6c92419033e06784a71dc132fe33a92a88e1f1b8c3874821859a18ac30c8531182214ba067ccbf1c0a3564a9e400399c608240e080cf0006476c4104cbf9c0a3564253923b197e307c2568c1a9c0b3564253811d2666549c70286c910f235c42548da2aa4f068414e4e05aa863812999c11d1ab24ccc36486d52a863612999cd591a06047402084a7059a18ac30c8277061a14d414e95430e263612770c2cd0e2538166b584a91b35356625382cd085218ac30c84250c4e09542378ee11ab23814020806f2666340c08e8117022214d405e829d004a552c9739361026d4cce9f98d6b053a04740d0c2cd0c5618640d0950b0a6935666ac955899df1f4c6778dd09ab33b8426684cf0fa64ccca9a95270f7e1edc6ac86af1b4a36dc6778deeaa4f188423782550c321f5c315842b0daa1dcc3e98dbb1b4e33bc6f953338faa359c6a195271ae9350e3df87b71a861abc6b94e059dc2381460d4ee188de1f5c3ea82552ab2131c77086ab0dda4ccc0378c30a667556426382551dc2129c26184bf26661f543eb846f0d561bb4618533384aa11bc16684290c561094313804104ee4ccc08e8d969dc3556426384a71dc1556e3e28d469dc33b840378cc318610a1e4268286aab34fccaac5333a5ce4d8409b80251dca4cca9f9c2550d924fcaaacccc31b8d47fe3ea86f123fd4ef69c493bd1a954bd697a8d570f863522aabc75f1a99553e0178126a9c31f5c3ea846f29c10b3615c82cc862f0e2418b42cd85960b32970c04b25c154ce3ea9526a8871f54a2155278de216bc3d554959ae61f0c6b3532b8d66131c9be4d3d9b1e21263e18d808d5f1f543e986ae8ecf203c92c932b25151abe1bf9494859b0b3c3b388490d5e1f5c3ea82552a9e0b3423786ab0da6372469e85bf0f5534f63dd8dcc859b0b3c3b3954f2a6a34c442482cd05423614a9395551b9a54cc69e55558faa1eac3d68593072e49f2aa7c767059e1a3c69e954d8dd6371aa9ec4a72aad34f63b382cf109237343ea87d31a7954ee3ce8df2a8eb0fc41ef8a12a8a71e7493ed27d25154fce3eb87d508de51d29e4c12d03b6069a3b3c8490d5e1f543e987c90f7e) (q (ReplayFast.packedGroup 6 0x1fd46f7400386aa32546e48dad1852313c2bf802b00050b560a380412476139c16a814725e90b566e48d4d0f8e36b20a3c041245e051a143c4d720b10686407950d0ecd051e0a3804082f301042a5814783424c0a089c2492a3501060a393f304aa01046e3846f0fae1f5437691bf0d5501063cc814727e611bc0208113019e0b343eb87d504aa0a1c16a8d6f1b8600bc28a8c53008e375437686ab0da6375c1ce8d35055a01641868273010e20448e981790f8a32641be8d50873b0b540a38dd5059a01ec8d542878226152c4108287163e35ba143c14727e6044c2a5882110660104017807f028e4fcc089854b050e140c92688510eb60b54215814700820e7469a86db00b24a641cb879f23fe03221cec14704aa5384369839c8857051c02081130a96208415a8b1f1aa21abc1ce4287828e4fcc02081130a96208406782cd165e2c7c6e182ad23e234d20a3c1130a9620840a38287163e3622143c1471abe0a1c6c281130a96010403f84fd1042033c16687d70a262cbc1568d25251e3632143c147059a1df2020c041028e4fcc3eb86d68083044c0a380411b0a0b543af8d888083044c2a58821050e21240208b1f18590b56089854b0b9101060a3825505aa0104089854b104254f421587c3163e375a215c46f0fae18ac21586210c3209546d88db70d9e1edc3b98dba80830104089854b1042033c1668621083e1094270821f0f4624549739515271214546548bdb199a0e8c67a49158082033c1668621083e1384973951519ce304461f4849850e044c2a5882110672c7c6e1428788de044c2a58821019e1f5c3ea8255050e1e646b58dc70a261bb435586d31b9220cc6d6857b1b5a152c310861919c619e432f8bfc9067188420f84e10686345467147a380de138410f80a725ce07a41e547998ebe044a143c46f0fae1f5412a8c2918621bb435586d318661edc3e18c352a663092089c113028e0b341438d850efb1b2438686e31b190a1e9f992f90227051c0898d5f198635c2089c2870efa051c3d18113183e35143cc954082271f5c08947a38fae1e8c089c113251a30c2089c0cf0c42107c26e8579022638123d1c6af028e307c6c788490f33033c1668621083e4ccc279951519b11df614381470efa36340178147019e1f5c6ca95271a4a54b43cc8d450f7e36443758755063640a40e98cbf1b011e660a386af197e34f23bec2870efa1abc6618de11bd232fc3e18db48efb0a1c3cc8cc309b21be406782cd083e10946aa82b50efa20cc9de83c7197a34dc593839f18251e666618db50f9235523bec6f12a611b5e94b8d8c873b375c3db953301910b566b786cf1a864f1a143c1471afa4fcc6cd8287028e35f49f98d9b08de1f5c315842b0c42186412a86d30ee61abcaa442879b4a1edc3e18da72a66365a0a3c2cd050e208416a8b1f0dae051c625804704ee46fc6d14147850e20841ce814705aa1e646cd87a31b4a2c7c36b8d9f0db2119c06782cd0efa3bd41be955a8efb1acc59d92110a3236943e98c8f0b0a2dd44bb8bff0e5a1df434646d7850e0b546d182d5050e1b5c1868c4a8daf0b541438d9f05ee051c3cc8d9b0d660e7406787d7006a146459d8855251e207c69482ad1846044436b8c6e8f471f5c6d1928f1a520ab41558c2305a2351a3ccc2d5050e368c3eb929685ab1f5c16a929705aa1e64944853f18e51e661438821163e1f4c3af87f71bbd17264108b1e85ab0a1c0a3839d104217246e386c9163e375428986b9019e0b347458c57006a2cec42a885b103e206416a8c3100b6021429f8c79100e34dc1548d55262e32740e08cec85ab0b343648e8b18ae18ac31086190c4e0b5417b811118ee1b5e05580cc8b930a1c4108b1f0ebe37520a3c1471ad61f5c94b8d70828f0a1c6b1839d059a14fc6b88c69028e3484156811118350e76143839d10421f5c3e985c928f235ba2e4c287073a358c41080cf059a1f4c2e48b37165e1cdc28b8b0f061a311a2e4c39d0b92033c1438d63091e13f436b868f0da61e646ba87a32aaa34823d1cd731ad64b7c3e295568f330e742e48ee08daf17241ce8d6b0dae350c6ba46d7873a1f5c3ea82550dae1aac3758d708daf0a1c1ce8d6310420b3448c85171d16311a2e4c39d050e208416687d70faa1f4c12a86c90b9235d437286ab124a1cc448c45c9859a033c1ce86c90d6e1e7c3ce927d1a410e76143882108ce033c16687d70faa1f4c12a839d0072172435c87a30d922ce42898b3f1232245492e86ab10a21b5c37186e50e52378c3cc880296731e8c36485c9073a0a1c41082cd241a1f4c59c47a38b920e741438821059a1f4c3d186d317821d7c59ccda50b0a2d143988b389783366c6e485130b0a2ce23d1c5c90d720e7401c82871042119c06782cd0fae1f543e982551782366c2898b3f1232245492e87290d56214436b875b1b8e200c93f86eb1a6237343d18e9c978317243af86d90b921ae4143882108ce033c16687d70faa1f4c12a8e8b1896146459d8da3167e246448a88510e521aac40186eb0f32369a2e4c28710421f5c3e985c928f2367a2e4c287104254f41ce82cd0b92145459c85851966375a2e4c39d050e2084a9e82cd0b9216142a88b388b930b346eb8c1118b10e7616685c926160a1c410848f019e1f4c1ce8da51876310c6258bc109fa32125e0c2cd2616) (ReplayFast.packedGroup 6 0xd8ca8a85f9189516061c981e707190d9e3e9869d0d4e0d9c2c087ab1be61dfc3ce899c8b030d9c58788430bea11b46bc85810b9a1f4c3bf89a3116630fe12486629087008c008846d1af2161465281610fa630fc3bf897486cf11b46bc86bd0006105c212802300220d9c4a38393071a05844c58c3f0b2611b46bc80031a3200ec2378d950d3a11cc020885110b64964421826505424a2c6a083b7261e172a4c5c69d0d4e262c627c7ab2a75312e34e86a70f5654ec4a54c3f88de36542368d79082e12a4aa88caf1b510d9e0018d19004600441aa836702ca3292587c46d1af220546df857b131e2c3c6df8815131e11bc2398c3f163d311e23884731bda37bc3174c439c460a947d04c418f3a266261fc5c30322534261dcc3b014230f6120823d110130ee45c82450142221259cc3ef08b9205640a869d0d2a11bc2368b390e15246632487d308e211cc48c4c358482347a616c5650e152ce62b28b3909f530a6052870c982f10dc6ed4919840230d240ac46f08da20542b284f8902b1034351869d08e211cc40a87d30c921d4c60b891902e230f461a4919a00a33ac48c4c17881a1a8c34e8753253e05c449288ed1fb5205620689750fee19fc2a58563247e258a206cc2d1876129c2068c17102a30a261dcc17097a130c255840d094e11bc40a811d21e5205634e8695102930ce325867a985311bc2368c29217e132485d4c29896e12c48654c17982e103416d846d186630a42064c358caa18ba47ec4572321229e453824111f930ce237846d217a129c34e8695185a43c425f870b21f130b608e840c982f1034237846d182e30a485e90f9023a12fc8784c29823a30a486484ad222930a625984a921a1305e253869d0d2a1c42206c46d08de305c2068c25a99212e426784c5217d308e25584b71ca1254e4ca878312a5305e236846f094e1a7434a8c17299a1c2c7374c1f8b0a0d9c4a34c178d2a1a74253846f183e12ac60b4c1f8d2a1a74253846d1c9e11bc72584b70e16394260dc4c31cb9305e261870b1cb92efe22b917c92ef1f643fb8848924b1a8c34e846f0ea63f32424c6a30d3a2122476c8ed0a7e45e2424c753200920ce237846d109224944198cab19ae12a448a492588de3364256840d19c520ce419847108e62464492866b0ce218ba492c46f081a068248cc47108e619b4339862e906721242378fd3106612ac48a8fec90932494237846d19aa3f147da8cd30962304c7dc47f5923211b42378fb50fea21242068fbb0976385408e8fb692331fd4424840d123212b42578e1b023a3f5a48cc7f5109210342378fc71f96131c08e8e1690931fd4424888788de11b44438fb509663eea443c4a9097e3f2a424c40d0fe920ce237846d1f8a12a47e9440d894e1a7434a870a84a7131ca08425184a2094c20647f5906621243fa88870fb2246496a898f0d2a1a9c2c2878d1fb9246641988491232110c01180190022007c2b08ddb130121264438849122b245466d8cdd18263f82424c887123215947ea8977040e008c008891908de11b42b284fb014205843fa8887003221244508679253e3c1432981b503463d0a4bbc2070046004448c846f08da159427d80a102c2028c27c87f5110e25dc42488a10d3a11bc7828fc7039606d47d38f431e2220347ec8f970d72019c37085df23fa28824bbcfd50ce63fb2419c8870c8a19923fac887124a1f643fa8832924b2494419846d0cda19cc66a8cd3233d24962368fb6910f24644438925177e11b44bb898f19aa3f146698c138ce219ac8cf49778fb21a54353878d08da1dfc7e049258a9e152c2368d0f017e5074393847b206e25ea443c919177e25dc4928887131e19145e0c5cd0cc5221e2a5888712f52efe2a5846d08de13e427d869d0d2a2ce2443c647110d2cee28b8fbc9673028c3864b1f8bb2262a587c5ef114125de289941c924b4b542c2882e923340dc4b349158cea33dc33a86690cde33e48cf4887a68a1c9ca0e48498afa4b52419c46d1f89208627a871287530ebc1d447a38d1e1a643a547998dd24e523bec141027a295a3b9cb2114a204fc4eb476780da16ea36bc055099a021a357c0570d5d08363ad9259041a4a62369c05b005a221a357c02d037a0abc04445c980ae4b222cdc04325f515fe11e82451379135e35c8b3a834306847f18fd509663f221cec5dd0bce2c1216ac2d51e82166c7e842d58b32165c7a642cd8246497a0d0c1a11fae12dc7e341a1899212c47e54179a96650820a3cc41177d033e38086ff1669010601d93b88007051c0bc80031b2e0104a9a82cd094206846a3837f1b4a1f0c3dc80ce83431f043e480cf9b4e1b946cd4003859a0104250800306fe0b5426b80cf25521c4c21540cf8082000c16a82cd09420dfc9859535019e13a427384d10342010427384d705aa4aa41ce44d7859a033c02084a1028e000c985837f05aa158c14e84d109ce13a4a9a84170c3206843e087c91b9a3254614821d19c606a40f986f32a1634c462782a9250506866438d4d182e3514a9586f31a3a14cc15681a08857356c1cec7c91ba10b5616a8563059a000c0a3804109420dfca9a829d09ce36b4a9486eb1b690b560a392a91b7d000e0a380410fa6549400187f51b7d000e1668041094211fc17b814705aa1b548ca9525247613a427393030a2214a400187d30f86))) (q (ReplayFast.packedGroup 6 0x221631c866483eb038c8e681f48feb18e431988d68fd312ec726475d8c023fb22bdc4a70af51d3e2f785e3114105160ff864f233d042e34a86a70f19007e00f8497129e051408586950d4e1d740a389030e9e09043c688ad02b21ffc79d475d8eba125c4a78449028a1a8c34a87fd131e1fa4456824511c21ec668691df0f611fa600f8497129e042c463881b11c2266431f919c803f125c4a7810b0d3a1a9c3bd87f5134611243a787e910361eac3fe89990fde1e743098f3d230a007a40dc46f0cae062c92194ce8fd31fd44d18497129e11243bd81450d461a54456824511c2477c3288d0d0e96536a3a7c497129e05140a38903118e090445647118f0646722bdc607081909a60718530828b05141348437134509a68d688e1028a1a8c34e86950d4e10cc8ef909a83eb1a8c34a847108da193c07185371af61d220a2ce31129e05144d1904b131d05168d688e10ca2463ca1e8462821705143888145115a09a409c81f501e61864309944d1536268c4c7877f0c9e1a9c34a878d088e08640a288ad03821a8c070857b0e9e042c73f41f5828a22b409c86950d4e07d430986190ca2193ca2689a3131e05044a784470f1a1dfc3518695043203842bd874f1ff5042e09c8145115a263c0a0894f088e206c4c286a30d2a2a6c10c811901c2042c3a7857b1346263c34a846f0d4e1e343bf8ef3224e14fc88441f582720514456898f028207d23d8c74b153d088622782208e23226c4704269929e05044c741f581e6253a0a2c269129e1fa41fd89210e02051409c81f50f62051c3f481e904d2253c1fd888512420fdc49b871112e21a7447082090d2a1c34237846d09fa046c75a47118d3a1a54237846d094e1c143888e7b21c212bc88249378d3a1a9c3d647e9828a04e43d881470fd20f7c1f7895b12420624459c09f03d51fa60a281390f622384104869d0d2a11bc23687e903d6028404f897112421c44382908520f63a84254811921191fa60a2813903ea1ec40a385cd02d606240c5895b13321e848cd898e84d304e43d8826911c11ec654d8279134626143208843131d12763ff90b684f3193c9d341458272051413c81eb02d612741ef895b0312089c481449d828a4d9213cc69d0d2a028404f897112421c4438283ef1f5505160fa81e90d3a1a54237846d028a253c1fd892104f224dc4b842798d3a05144a783fb00320fdc918895b124207d40f480110d4e11b42fc89990f62263c3d08f9f1c423f0c15285851f2230ac803414583ea07a40f081ad0d2a11bc00c80110d4e0d543f484a71166263c3c983f90f06051470f8fcf1e96248413c85c91f1e401c152849d1f391fa60f487e912e124de38887051f763f2c468c4af1c351fa61aa86950d4e263c3c9878308de11b470f87e91f9d22ce4ad83550d3a1a5435385f913321ec44c787930f421e0c8034885910a195c6204885a30a1e7c4ad48438efe49923f4c4af1f8109a60a1898e83eb1d7409c898f03ea253c0a18a9b11c107d620689710d3a1a54237846d03ea09a23aec98f1a26268a14fc657294909a62068971027202840f941f587f6028438684fe803f007c0bbc7d303fe19448cf401f804600444c781670892007c3f7875d0c9a261200fc0230022059c4c7846f1086076c0f394cf0fa6256c34e84710d4e11cc4cc87b10f4207d400f89850c9a18bc1008cc102ee240a0fac69d003211b483f8f6b073605dc836829f1205007e4c7899912b61e842fe86a70d3a1ec400f8419046a5014481401f889223843e9847108e6160400f888503ea031c28c8937019209a43f387e90c5d22163e985130a2a032462d87e7233d007e288801e83eb3ab475d84f11d49007e008801f03e9210e3e9895b0d3a1a9c236884313321ec42e987a11b72435c8cf864d0fce261406485190a263ac408d911a908711bca68475d88de1d74a68895b0d3a1a9c4cc87b10ba61e848a8475d92b61a7435381e70eba11dc4b885f913321ec43d083df21711fd63bf898e8ebb238423690ed0f06253c22487ed0eba3c943fa81e107f63f140a38209046a3a9c20c903e8feb11b4876801121020e443e2951f21c51d76236846f218e1a7435381e503ce395c84087bb0f8a43bc87193d7219e12d44b885f90f551cde3bf88428af7268c39b893686cf08ec011801102c20d9c2bd87f50eba220661e824511091d7644086a30d3a403c3ae8f389103091c12288ac8af715ec3fac8810fea092447047f58c9253922bdc57b027e091c45686490efe22ca2bdc8d7048a22821b3c367004600440b0857b1e1e173411d8649113619343fa854f0ccd226e4c7813f11591fd64bd813f113515ee11d83670c9a1924011801102c211b446b88e111a23c3c2c2857b0a9e433a2bdc5cd0a96199a1b3c46d1f8a008c00881610af60d9c46b457b804600440b087f5132a0d9e2c28f0e84770d9c8cf857b133a33dc2368d7703fe0804011801102c2328c2c288f711ae08ec450457b882a1fbc2368d7703fe080440a8dbd0af623dc4ca88d7131e08fc3fa499d88da0d9c8cf8d7708de364c0ff8201133a079461b8cf7095e051c2fd8170933b11b46bb81ff0402328c2c288d719ee08f447b48438f02251a1b3c425082e000c58783670b02210c0018d1908da35e460f8ca49087000c68c846f1b2a107c23681e503b6079caa88d5b19f2) (q (ReplayFast.packedGroup 6 0x18646a9881b1b7e12c46ca8c8b022e14d240dc6c71ab6000c68c8417083e109499c92fd102e48541c59513198e0f2c6f9839f163520566e884b3099236546df821f2a8d1e6681c8de88ee70a840018d190ee6356ca0382af054630e46a0806d11fe045c9b08799023a1cdc6df8d79097a36a23b9c2a1000634643b98c3905661fd63898dd08efb35e4310841f1b52130464847738b7601bc08e80691b2a1d3e6d4853f18f51cde6ef8da900063464214862b082e186429a8c5d0632145c17c8b6a8d4f04c48d0840f04391a7621084130715006600c8a6b047a2b4234ac01101aa52da32cc01101b648e227cc4f91e7e384c0d88f0289f33bec6fe81af1c0d11ce1f883e913ad11b63be8772881b26f411e89a6853f3d6ca3d87f283eb003496d414797f2174c5fa4145a95a2c0411e8aa4803f1cd453540198486091c51e4011853e007c00880190b9a10342f189668033004414f801f00320514a788966828b0a7c00f801903e900462368473002205142b084f8828b11b4239829f003e18cc3fe8147002217e43fa898b0cb20512239c29f297a007a236c29f003e0064236846f8a961992236c29f003e00640088bc109f10d9e218932e853f1a743538815002217dc3d58367028e0064a0f846f106624544b6879d11da443a0fac5530ccd051e0a3829f003e1fd400c80111036265433141478022051c463829f292e1ff457b414780220a7c40d801900221a7434a86a70f561fe43c6900b201224dc39b834907ee36ba00cc0110d3a1a9c00c81ff028e20542fb864b276e525c3d581f52216195448c8937233e1cdc6f541f5828e006400893b703ea125c4a341f5828e0d9c34e86950e1605c400c8011276e525c40a85f708da11cc4a581f50f061bfc4bf847721bd11ce0a3836702e220542e685690f3a54220a3c01f028e090c00c81f511e223da0a3c011103600640fa94bd132a4e4a00cc147102a006434e86950e16507c14f81710aaa23943e9864908e619d43348de7233d11ce40a941f08de11b489789c718250a7e40a80110bee1a7435387ab2216246449b87f71211051e00c80110d3a11bc353801f028e091c40d88cd11b61ff43d5879d12a90066008846f08e60d9c00f8147048e0a7c46d8367003e155c1b3801f0032256c46b436786ce00422bdc10723a10d9e2fd881484d3173c319866084771dfc31e919c82ef16746f9410b8cae254a00cd4bd0fea1584134401180220d9c00f8019112a05dc0b882450caa2464466864b02161fdc11d4177902a25dc48a8975123223b4492401986ce007c40a869d00221a54385846f08da00644568887279619bc334919e80330d9c00f8815002215ec3e98919110207fc0bb8c130cd200622bdc69d00221a543858367003e1fdc40a86a70c061e343298815047619bc2aa892086cf196c2bd8011112a09242f783f10e9e0d9c69188cc8e9f196ca0f86a38ffe40121b3c6a30d2a1a9c8e6844f1536477c32880e3125a1d2c7d693350fe5008e21a845e80332054324934e8023004400c8815283e11bc0118367122a1fdc3e98c130222506a1b3c849004700642b288150bea00440118b1f06ce07fc32588a7233d008e40a866b0fee24640bb8c3a80331ff4011801e8023004400f80190047008c2a58561297a1d3c3304023a83e48f200cc7fd0023226c34e802300321a9c40a85f512e21f4c48c81a30f5600443358c1302ee108c20e8881079624dc5df40118aca25c4237846d09fa226c351801124a609a46368a9e8023192433e86230d3a1a9c40a85f50f56008c00c891903461f4c237846d09fa129c008816106ce21bc3f79497177e24dc1e6834910560e2a5dfd41f200521be34e86a70f561a54237801108da1044207886f079624dc7e88fc31c423e447d88f0d00b60abc63349718aca20542fa86950d4e1e343fb88a70cfa192c4b88367902a0d9c44048a78d3a1a9c32a87ab109224243ce88a6963f1864310867c86cf507c34a86a70caa24643c6867d0c960d9c8b5489b963e100c34e869508de11b438684fd09fe159444d92430c01226e58f846f08da1a7434a870d09fa15943fe889b003d2c7e60f8b1f0ffa24643fb4b1f963e129c60c8bbf09e20a84a0f846f08da4564744911121d61b6402d802f010e203c92c91db09312efe237846d177d3066237846d1831307e237846d1852307c44dd41f11364012614c46f08da541460fc01f183315945dfc2d909f92c7e16c93ee961f17643304a1d8bc6198a4d1d3cf054a0acc839499d98863e4a4ccc2b5056238ba4cac5e3163d23de9b788f6931f14fc76349638bde198a496c92d0e6a258a478c55d11e12616072853092f70a9465c4909a83e45b20bac79d02e908ee11d8c4691cb24244728d1311ad242621a823d11ee412c484497186ce40224adc5cf0cc1255624891129173395c45c8e6292a7041c5df44718a2a144c749426988e211b4134494f929e254c8af87bb2151254e3db87c52171253e85b916f0f7e457239bc73712a522e62568e7c910330f444088b89143306445049439f6e3a447ec49378f3e2552490c46f08da240e86790f7095a4492470c9430fa122b6237846d19c633542568cd891433134a0a44f988de11b427c42698c9e09a227cc4fb0d3a1a54237846d185213e2443c88708de11b47db8fc7095a3f5a44dc2491439) (ReplayFast.packedGroup 6 0xb065e7873516bd0a563618748852301b41649360849b00cc93892ee843f0b047c4417780b250c2033c7d50fa652a2020d349000634641de8d95049a37440208773194a0a446bc86c1052a36fc2558a2110a249640bb8d4100ce4a2c99885930b6637ca0bbc21f077a36541268dd100820a546df8773194a000c68c82911af21b042558a2110a2496416e8c390afa20341cf92df198e05dc5f942dd8006346415283c11a820edc6f94295852201041268dd1043e000c68c842b18720a946a0880d0d621df2148c041054209346e883bd043e000c68c86210c32189c3639215052240d43748d41054a30e440b81e90d623202148c011077a36541268dd100820a8410f86c7242a37cc36e8773194a000c68c87d70faa18843138dbf0b82165c14a829112d2218c35592cf0dd2350415280671872010c76b8cc70746410a14acdbf049a374402082a1077a365425c84b1187220846d44041808209346e883bd1b2a087c0018d190c42189c14a86e5076e50042d98d41072e0ee474e85c3108e0f149079215206a1b0c6bc95511bbe12a41318da90232317214ac041049a37441de8d95043e188431382dd0b82172c1e284251af212a414a4425902e30e425a829485bb37cc2d78041049a37441de8d95043e14bc66384251b7e18ac16382dd1a8230e496893cd194918ae12687f4884b331c6f9841f084a12e43158c391a820f4416e83a3165514be020824d1ba20ef46ca821f101a35043cf8e9d108e483c3568dbf097214bc61c46ad843e078430145af849a16bc6e845b38faa1b943d54041849a374402085af9bd21b8c2c987d5189d0f161268dd105b2087a020c0411bd10e7e3108627073d0a4694584991a8201944068cc680830044148824d1ba20ef46ca821f000634643eb87d50c421f4c31386e305b2243c59b92e30d5637bc35686c71af2010442f928b1a820e7e40683b70b95010601d91d3241e01043c28264852309346e8821f05b22cca126cde9077a36541268dbf0faa1884313839f1a82411412682911b7d0e7e14880031a320a9c25b8814849b0ef46ca85af18720934259839e849b087c12683b71a820f141de88328b5f087c12683b71a820f141de8d950976206a126c3c5077a365410f86210c4e37cc2158c390976093466385cb0b3a21dc59982bf1a8109361de8d95085630e425d8df3078a16bc6a0824d072e514a126c3bd1b2a12ec0018d19005a1b6435a85b328a61e8412693f524b64952126c2f70df2356425d80031a3200b436c86b508ce09343e987a10f364fd442f920f273a09943968355127e377a2d9c7d30f3e2f8a2d7c3bd1b2a087c1da82bf09761e7c593442b877a3654088811d0e9d0f161de8d95043e000c68c8621083e0a8415382b31a8230e4088806d03d204740538da919f245f496e84b32a290ef66618de8873f04746d442958d6236a2148c7bd1be5087e10f8d5b052250046f987bb109237ba148cd5b0fa637443e2954728a237ba10fc295073e36546a5821f1ba210acaa385af1b7d087e14a8257073e3654a7086f50522356c0018d19043e30e4157802d083e109436286c71bde35e482b88412422361c6df83bd29c60f2a1cfc011052a095c3eb87d5073e374437486ab05861cda1cfcd5b0006346410f8c39055e00b425d86b5073e331c3578811241e1e64132439f852a0f14aa34295872e356c0018d19043e30e4157802d083e10946a083c9078e20a46ca8e9d108e212c90792e920ae37046f78dbf0f3216cc13283650d6a3742148cd5b0006346410f8c39055e00b420f842505220e5c1cf82951a820f1c0cf80791b2a3a74423920f20ae37bc1b2879928be374214ac2911ab6000c68c821f18720abc3eb87d50c42107c039828d00f601dc14a82930472365463e87371ba212ec68a8b1704522aea39bcd5b0006346410f8c39055e105c21286c50d8e53146f7955106c62c721cfc41f084a0f2403b83ca8523356c0018d19043e30e415787d70faa1884313873700f601dc6ca8cc70f6a37cc2e5839f0b3a2cac5ef82912aa212ec63e86c71ba11ed63ea92368e6f1cdc6f987b5288636523dac7371be635046ad80031a32087c61c82af0fae1ed44258689063654dc6f447b59a821b8439b8df31ab6000c68c821f18720abc01687d525d237046df886f1bde415c41e875b1ea2331c2d987b50dd637a2437c7d328a11cde6a080531ab6000c68c821f18720abc01687d7252a211c90790571bde221c03c8d9510de1cdc6f4929705bd221e6ad80031a32087c61c82af005a3504029929510964ba46638881837a020a437d3292aa121263ea87d30d8a1e323ccc0031a321f4c1aa83630f2237ba315c01104ae1f5c3ea84b7095637446bc86e90d8e1aaa297c0031a3212c425b84ab1b5237446bc80f527c231741318dde843f04746ad80030a5e18aca038dd12a8e087c3cc8d40843f087c3e48dbe843f087c419cd95103737a440ac6eb2aa918ae008852f1ab6000c68c87d70faa105c3e9842505b618ac6a082a3121e1cdc6f986e50d561b14a62954b1bdd1cde20f84250f2e0f2492b462b822e23fc39b452f9b52356c0018d190c56107c30c84250f323504151881505b6206c6bc84bd095236fc6ca9351043e322c66383cb1be6377c297839f0a262ca240dcda90f32205416d8d5b000634646a082a30c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf476644dd89ba15e217ec43905f915de02c857692531bcc819491d83f25202487c43929191abe8318f868847111c357434d88460d32486c30f29a523c6121866485f7101c17d48dd80063dfa460c2af189110a61e9900c829f0fec0a7428b88520a2a45ec6370c662d1245ac7d328f9228ea51826b118e230a3d6c69f0d2e30b23aac53f1f99007619e86a50d3e1aa43aa801d11ba1ff422a87ad11e2091c8158956803b0cfc19e826b0c92007411e88bd26fe2302135c433086a22f200ec90d116a1a9434f87550d2e005c354801d10fa116404f83f904d61be4385856527461eac45184a502121e748878ef70a7e1d92486c45511ce223422e48e78d3e1a5c12b8255013e220c38593a905bd220e2b285fb253d1f5e36087d690fb220c43e48bb917608f4473487d916a090443e49058eaa33aa478c6a90d3e1eb43528755205623123d8c6a50d2e1ec2477c3df08b923b61ea8345291108be12c8255045d233e2268318919b0f4c23148af88063892456c38107fd229e34b86a9276e1e4a44ec3df1219225e2ba8ffc911f095c12c88a6845f1d1418c400f8d4a1a7c8a6840f04b2095419f833b001e08bc18c80e1022e046c3fe888f08aa49ec34f869704ae1aa412a815f0c924a7c38687ad2716389448683df0f3e42c2447c69f0d2e1164386889708a222d445d88f1111e0ec438082251ef5225e7fc8fdb0ebe3fc2447c25704aa37dc77182a51db9210e2ab88848fcf095c12a8f9b1f1a0a9c7f8422f867e223c393938d0e4e1f9a007c33b067e107c20e840f04b2005c12a801d0222043408a83190e4e223c084822f001e1f9e69582e7123a245c3a2815e801f223c007815f0ff5003e421888f113a091412387270d4a00743a287e70a1e18bc173800f002e0084354801d1302225c9d18574913b1c9c46987630e8a1544467488f8d4a1a5c8ef80ed0e8d210e34f825704aa3c4447f4451886a08f459c88e682bf23bc421845102bd22361f883df111d114634b800f00421aa412a8161248d057e466889d108623bc4698697001e0084354878f02be114445788ed115a223464f8ca125aa46bc22a8882919b227447788cd11a6241448788ed111a4b549218882921f210c2229408920b227442188ef11a624a4457c697001e0084354878f02be22b449f489d91de22bc48788d3285a2642421c8ef11a6241412288af0c8a210c44e490587a6008c46948f387d20f7c49e48ef91de46b446948ef919a17dc329869f0d5223bc885818b0f5a4e42477c8d3047a23342fb89050ca61a9434b800f0d521fdc33d874f11e61e34340874711de1cc48b34883848a08f4441493f911a3c7249cc563121124a6322825b04aa11141c6877b24c923a632a8234919b234c46686a90d3e1eac12b825b124e0f4c1f483cd079205ac2078455281223a411e822691f308f401148a3848a08f4451910b11f1233649488d307be0fbc4ae890d283a0cfc466492991a6249e21a845c924b0fc422e49158c6e4722466c8cd125122a6492887d048e22a221ec3450879238e31b926491a7234c68988e2918710c42198926911b230c446889c9187230c48a89448443194411048ed91da24f41f3888e926724cc49c8731125d24de34f86970e1924ce3998735130d2336399895c915b23343c088ac925b17b489e4921933e1ccc49948dda9624f6446e488d92422232492c249048a2372490c14310f906a60d481c5039e07446fe41a9835238fc0e18dfe835306a40e08f169233246449081b703823bf2490c9191bfe06bc7054919838a073c0dd8df8922b04f4469490f848a238a484c64722c123fe7c18e0f1f320a947c548f78aaa2bea461c13f0282230a478c25704aa389416f88ba91db0f541ee888c91cb07fc3e9844f235d157e2af8ed491b71a7c12b86a929d1235e4938781127123364a88783132122b63bf8944914f114c19c489b8aa241d244ac6e72789221e6118e4a9067004c004883291033ec47d487bd1f5521de28e860f0b1121be32a874e8a8f12442a3485d88ae041c118484987e24d5a419c655093e040c1194831848a20ae1f880228a7714ec3084823886a084240dc4490fdd20562b2867e849b13041264173805a0a9402c817325311dd6372877507b11fd604e809500491f5e01784c100b24f023eac6b90982314492e47b581620114008479b898a486a3ccd17d0efb103c95046eb8c921954227821d1c664eb490e8235016200420b4c6eb23aa1c640b442c983620b223b9c07523f1053696a814d1a1d1d3e32385630cf91cde0c1818d0d291bbe377832f07520a62396c0491eb6123436887f28dbb1c6c05a850e8023004441146af8022493a356c01129751aae00893208c5700448244627802245d22f9c011203d06660088198893f004424f42f180220bc2145c011051516ce00893f08b5f0044418459780224e1a2bec01124e914be008885c88570044772442580224d02105c01104150fae0088f5687c7004494d4169802205a21ecc0110d5500960088024878b1304a2343c180ae22021dec6db00b20abc01683bd25320f041f1808887831ad41ec8810877b016435a82af005a211c425920f25d209941f58088876f01642bb8176874301bc1d0436d809620aa15cc2b906d90e7e6308d0085bb17cc1e58296859300b402b808885830b04399873116ad) (ReplayFast.packedGroup 6 0xc42dd8069076900de01882a100ca3ec401b8f9105660a9c71082c51f3d00de36a9194806300c47fa80371f620ae40248065856205f2024c0371f6200c47fa8969057201247e880371f6201940188ff51e1a4bf4710923b097632c441c8f90857300dc7d8806500623fd42728fdf0f8a401c80592510ebe0322024c06509a601240bed23b1f21012603280371f6200c47fa804912da3882024c049006e3ec40188ff502fa3e7c2cc83bc82fb019426991f0809300dc7d8806500623fd47868cf30db21b6c7e88f9f2006134c15c8d6d1a9640e41978f911e9a164c710848b1a16015c0d88123072e05f201bc0311fea00dc36c859b1fa100de6798cf5006e3e7c15f80491f22013c36a837704ee014e18186ef2005012603280371f3e0afc0248e210e7a00c47fa82b31e1a0194039807b00ee3b247e88f4d097614fc1648fdf10221394907932912e1012602184ed03d23e2201bc0311fea3c3412782d11f220a9c29980531c4221342bb80491d2e093c1688f9100623fd4153853300a6388402c92ef00623fd478680371022483c427826305ee1d5e0648f53201515de12782d11f2200c47fa82a70a66014c710805919e21d5c74b857725dd1d5e12782d11f2200c47fa82a70a66014c7108f0d0eae21368038ca710824ba40bb475780623fd403286d1091a4e7c29484d31fbe3f44166c3b70e1d014e786803700ca010c27692fd05ae04440f48817014e045c48890071d923d340298e97194e02ac166453385a23e4403280311fea1664710804305ae14ca2ccc4a700623fd40328059097613347e88fdf0b3200249e890028b333054064859905f21bb608d8e968b3300c47fa82a71e1a00dc427883d0eb60a0c18d90030dda1d5c348939e8a67129c0f480a7023a01bc7ef84b31fa10ed608e8ec900de2542168c04f05963444064806500620b447fa435d823a0cd63af8fde85a3402c3af8fdf0cea1ff2032c0311fea3fac1da8fb1066a00c47fa82d11fa20ed47d8859b1fd601947108f0d19e21ad415985991f3e01641ae85328b330b447e883b50b323ec239ed1ab2005166e36d8f9f0b33400c03d84e7857e46aa1dac03112ce3fd2168cfeb00623fd44aa80311fea3c347f580651c420b4419acf91009e30ac19a42d180b61b6424781c9099e00ac67886b505660224408880f241e496413293f506aa0b541ae8f9f057e0ed41fe40659fd600c47fa8f0d05a23e4427383a11fa21f247d882d70e7a218c43392cf109a166c0328f4d03ba4f7c2018f9f072e0a9c74e406580ca166482183970142100a2cdcfeb00623fd43e1859b200d1cf60188ff50db2010c0a48f4d1dae13a40888fdf0e1f14fc7644685a3e23e7a1d0c3a10dda400a273c0311fea13241b0c11d1fbd0b460188ff51fd6255416883358f86401a092d2512015020e269896680c747c47e84031824a13ac01886851c4100c67868335024a00c47ef84eb1d921c4c015805505420b641618fb11f3e25dc04180631e9a4d4429f8fd0806313ac07a86b11d2e3ec4018873d1c4225dc27382a1059e3e441b0826089cf1b1c38741258d8e04942738e2089df1b1c273c4ef10f2400a092cfeb066a3b24786807f00aa00ac0e4812509ce0a8416c82cf1f623e441b082611fbe132c042853f10223f4490784d504ca1aec429811e84c33b2402a80f51d2e020c408920f04c2098c17b80c927ee400a273c6c709ce3b247ef853f12fd04967868feb066a3b24004898b1e9a01e47e88125127e264636384e789ce1c3e3879002824b12e402a82a105b20b3c9ea853f1f623e444088fdf241e03d463581251d2e0be4064498b9e1a3fac0e4802b066a3b2402a807f02d607b44c582a105b20b0c7d88d4f1f3d262e03f8feb0a2e3e444c58f9f00fa0a9437384d513b61ecc2658fde93173b24374807b0f6625467e8893f8a7e3f7a28bc07f203a145c03e86e90f66047a28bc4d524750cd6786833500e201a403a80731e9a38847e88f9f036200ac4c08f910a2e3fac4a884b9132249b4945433593163e4419a8feb0a2f13ac1678712866b33d4679898b1f22485c7e8893f1f3e013c78681111c4200ac0e484b9059e344480e882528da032474b82f706160c0c4c88811101e202492c928b05aa26547ef85172006033419a80a9021208b43154995859e139c389499180b202124c5c98b100e3e7a4c5c98b1fa213541a190029317261c08a8fde930f044471082a5096a04340bb8e971022400c9078335267a098c064498182223884152802d0d8e002403880751e9a3f446bf8feb09d64e7a4bfd2171fa125de0e981c71fd64ce47864975a4c2400a4b8cca7200d0ede67881111c4213341db496da5fa25a63e2900689bb3f7c26e900290a7214c06449678f923faa4aecfeb0f921f0c7d8900705a23e44153895b9f3e255e81c900292ab1f247d8495180e201d416a494b801247e24a3c44f29ad1df636286c30fd517fe11982310c261df22d3c37f1e9d15fe31785a70cd217fa0d9c4c50365069e0068009034d103620682410afe28ea15cc00305710db6001836c928b12e46114253897e094a49fc00323cd24f60018cd0845f1134117477584b61dd2375c8e50dd51d9e122942c852313dc14842c5858a1d9a410c1d925c11cf616d882084cf1b04133428b88360a2a36ec0031da5148e29186dc8af3)) (q (ReplayFast.packedGroup 6 0xc47e1839b05020c6c801933d0192135c80e8e96802300e47cf82a900b200c47e1802f24de00e47cf82a91d3a0e64344831b10e200ec7c8928b0022032499e9002802301640188fc3005e093c35c951124ba15a400888111b8a168a008cf4d04aa00c47e184650ad211e42d18a211e1a01a40259235015203dc0088ec8807700e47cf82a900623f0c017803b009220448e9920f1906415c17b80631fbe401c36282f700623f0c6d585112006022c039c0c909ae1bb2034c56d0255018e0188fc31b5614441e280c90d16400a024c0391f3e01640188fc300760aa40178086807700e47cf82a900623f0c01784a7095e13147e88feb0dce4d447a69183200e415c42092e9078100e616180630092255c71080311f8600ec78680390dd2201c764805500d220448e9920f00f63ec403990531f2101ce1578c2080d3409c042404992ae388401d8f0d038e06c47d8880d1e9900ee031803b0dd200c47e180491c4201a427884db1fd63f4416a805b101a4a147d88073036648a4803406980d240c47f540698076164c6a586e905aa01a494240498076164c14884f51bba3fac9b682d48077012498b8f9100c600ec71084f5058900ee0188fc3007620347a6805700f6216c40c90311fd613140df808480f700c47e1903129ea3fac6c3900680c73f7c03494fb2032018a024c713009238847d88cf3094e020c7e884df09b601ec80c8feb06da01cc7c8880700623f0c60090071c423f7c76480550f3632e440882f723a60f143ab4083809238847d886e9091e01a4a7d93bf250a0a647648f4d225206f449f84f103e2171c4ff80fb139901ce6798cf5055e3e44025882528da0cac1b882e880d30cbc801404984ae01b401f93bf00924db409684f509c600940808fdf00c71c3c7e8404980da4efc37493e31e2a012427a84e31fbe020c7e8404980da4efc67986dd1f220a447f580311f860cec031848f0956171c5998bc304be2dba018c0311fea01242778e20806f0b6c710403180d23f440248e21006e13a47ef870f00623e440248e21006e13a47ef83b712b500c601b80491c4200c4039900719fa23241c4930b01da02940b14073806e012471084ed057101a602483a11c4101260248ff500e63d340348fd100f2485a034c03100923fd40348f91262e3ec4679804d00e63d3449e8f9f0552016412793391fd6074c12a813908ce12e407a8ec90f6a004474b80a90052000471a8eb7101e16543ad8e9d073204aa07ac0691f2201247fa90030dc60b3c07a4073806201247fa93391fd601a47c893171f6233cc0b581311fa222447cf836d057a01cc28b4131806201247fa933900d23e4498b8feb1f6213548f287c7200d01a601880491fea4ce47f580691fa213548c58f9f230e3d340df81311302481a098c03100923fd40348fd123163e7c15284d523ca401c373802d02623f7c3d9826105b20d8c7d84131806201247fa80691fa2462c7cf8059054a13548f29007005a4ce47f584cb01122044907939720ae0b647d8406980923fd403482a1054a3e7c40386e91d9203d63d9893e80d301247fa80691f3e201c764853f1fbe0b0c4c84083900e1c3a034c03100923fd499c8feb097201340348fdf01ea31ac74b80c90d760be4369406980923fd429f89871d9101260188037009233f4803806909ca0ae2034c1491fbd01260988f9f00923f4404180691fbd05260988f9f00923f44034c53f1d9201cc0344083806e129c01884e50a52149c7f58e970192020c7c882b31bb206b40df82bf1e99020e2928529006e139424081311f3e01fc018804d00d2020c00a807703e240440b04131806e129c01886db055a04c415d8811101e483c92c82c902fa139426885290a4e3fac7e88e97019205241318f4d10423e420bec037059212040988031059a05f47c842cd9fbe0b2403f83b70ebe0324296811e859300dc0188cfd200e1f0c7f584d309ca4c0c7e88fdf059a3e4215dc037094e0aec0bb8f90857f04b402685290a4a404492242bb826200c4106c6d502fb0b2c8ca4131855a00dc25380311f620ef47c8817d02623a5c18688c912d105f6018880f0eb640ec3e28f4d200e04b467e88c901da46f2098c059094e4bba024c07b0091020e15d919480d300dc80184e71f621f247f584e51fbe1d7c64b80c8809301248014065854246aa024c04909ce3ec2024c083006f00c48f290070f8a05f47d88049006e0afc7cf40379f6200c48f290070572012416b8e2100b21b6c0348037006201346798cf503ce342494980c9066a0194294851f0a4a04c40968e970afe3d341318dd91fa2083441e4069809200c46798cf505ae388426784bb099a3fac7e88fdf03ce019468481310a3e14942bf4049809238840348f9f059212ec03142c980d23e7c12b803700624794803804d05920b44684939f25262cc434786910c0e191c3bf8783166e1ab458e42d18062479415c900680d300c48f2900700d20b260f382b880d300c48f2900700d20ae63e18fea80d301a40248e21006201346798cf51a124e7c34782b9097613347e88fdf0b56128a15cc031009a4a4c0648d090092388402c86db006e33cc67a89db066a0194294851f0a4a04c474b857f04c63f4441e820d025a3d32034c031009a00549118d0902c20de46864065809a488c684816106f214a429292a08093) (q (ReplayFast.packedGroup 6 0x41c45d4017a8ee003c010806307a651dc6f387d30d3e095c354825b200a03d400e91af089223cc00b83c707924e04454406388ba42cc461943b04d5008600794770d4a1a5c0318021085e230c1358433114647344448d0d02360fc43a5892f285e15448474021867a1ff432487d30d3e095c12d825508c211741e98017111a23cc04f88e708920e3416f8459235e460c3d686230bf619e200bc69f04ae1aa412d8017003a0f1c1e487ab033a064443e40178c921a9434f869704ae005c0108255239a239408b811b01c6115416f874b0e16251c01d88a70346236a031c7fd001e0d048078063121610cc8da845d1176227422988e480c71ff40078341201e1a7c34b870d0fa651dc0318111022e1f9c8e6888f08a209ac462808387b61172031c25704aa10a4031807b885e1172031c25704aa01ec21491af08ba114c4518082801f51dc34f8697067e1c3409587d3089a02a40078063235e01ec08b808a815302a419f825704aa41dc8309159054e245c17385510e4e44bc08d812482571a7c34b870d04ae09543fb907720c2456415389231a26246a093c4711d1d049612c8255119d04863e888e1224a131c73640f5889e1ec2054c0e5045d018e3e986a50d3e096412d800f06760cfc45a8063040222ec48240a5928611c459d408b84b2095420a813a81070a8434f869704ae095438688ae80f70a8412b8255126e319203ad3eb20d240941528e4880e70a8c839406da15241a4153902480cb268c9e79017055a416a031c1ff089646ba02bce290c5d014e9c48804809319343f9403b8bea4b3201cc79d0bbe1f3a01bc3bf077610b2018c515095236ac9928872802300447fa80311f8600dc2638e21097e0d8201bc0311f8600447fa80491c4200bc02b8fdf00723ec401b881123a63074aa78edb0a22032474b900b062a1d343f18968806f00440188049006e015c28184fd1fbe3f0c710802f00763fd436b8ec900ea018c02c8f9f0dea014a01cc0491c42004401b803100ae13f40418fdf1f8600bc01d8ff50ebe400c064900b00c6204440791d3241e1d6c995806500f600e41a082cb1f21018e01880491f863884017803b010d015e0188fc300923884017803b00ae3f4402d80870062152c7e1881123a6046c74b84d70ec5015e031803709b23fac0088ff5007600c47e180491c4200bc3e1900700aa05fc7868057183a14440368811241e1f248058fb10112032426b87351d2e213c0228c2b1f2101b60248e21007600447fa80311f8601540bf8f0d25da32dc74b81ad03a606fc0228fb1050a3d3202bc0491c4200ec0088ff500623f0c02a817f1e1a1f0c803885b10324bb465b8e9703a606fc0228fb11e9a30ac99b8f9102ee3e7a029c057094a16c47a6404980223fd4024835d019101261b08d031f22400c0088ff5006e012480387c31fd613847e8853f25123b22024c71900623f0c01d86cb20161f8c8e3874705ee1444638403b806e00447fa80491f3e0ab4710895d09c213cc01d404980223fd40248f910566255c710404985421cf415080111fea33cc67a8013001201b471082b51f620ddc029837704e609dc1b5868f0d2247ec14c82f5075100e690780311f8600447fa86b304ca1e0c80387e3007100de0088ff500623f0c01b8e21005e01248e98c1d0a224cac90786b30e0201cc7ef8515024e3a5c80180c920160c5438c92510e96401c367878304ca3e42039c0371c4201240088ff500623f0c01791d3183a1444805808b1fd61f0c803808900e5022e01b8e21009200447fa80311f8600bc8e98c1d0a224f0c80540898fc633ea032c0111fea00c47e182f7061e3e441598c82809300dc71080111fea33cc67a884700920a8415a82ad05663ec47cf8f912006019403d801300124bdc1bb87210751020e02c80571f3e4cdc7a6407b80223fd418d832f0e2e3e7a024c81100923f4480180311f8600dc710802f06864b947644049902200c47e180371c4200bc02d80868073474c9078dab1906144417b9304806f00e401b8fd080731a1401c8f910092340c064404980220d747fa403980223fd401b8fd1007203243af84dc807300447fa82a7006e3f440378039024a401a01cc0311f8600447fa87c319261f147f58f0d1f620b5c9b0403780720d82008c0111c4200dc27a84e300773f7c7e880398a7e044476440378e2600dc008c0311f8600447d88039098a130401d8fea807300447d880391f3e00c47e18049200601ec7868083263e3e42041c0590d820a941cf407ba00601240088fb100723e7c98b8f9100f60b6443d407b80623f0c8038d8710b620640bb406986fe5472031c1151d9101268018feb00223ec401c8f9f00923e443588fdf05b20a940188fc30dc6048493080c90e261a441e284df10a232347e8404980223ec416986c912e900ee3588fde802300e47cf805900623f0c01782a900763e440248011108e212c8e992e9107637140448feb035a071c0de8f0d1e9a04b49a892011fa2401c94586bd27ba4df2024c03b1f2200c47e184a7095e3f44373883e802300e47cf82a900b200c47e1802f207a00ec7c880311f8600bc0088fd100923d349a880791fd648246c38fdf200e018c35c80c92a3a0e247868337203a145474b406380623f0c92e8a210a26145478680c9062e3a5a024c03b1f2200e47cf82a900b2) (ReplayFast.packedGroup 6 0x4fc19b842b1342237c089898d0bd6174c45589971536231c04a813902a22534074878301b30f642524095866e04fc089898d0bce25bc2e989970bd622ac21589a111be17348e68a9b118e04e40a8894d0f0612941ec80ed01b2025449a849b03e210e42e383d3053e0da43d3834512b10a7e09f8337131a25343c181130bce25bc46f844f0ca217342328467053e13fc86284790f251296232846b0b1d10ae09f87d90ff10d0e0cc82308473195c0e38238866f0cdc08985e311a90cde1a18113066e264c31985e50b9e22c44cd812503f2241a19bc33702250ede37284790e190cde2f1842b066e119423385ed12ca2a6c8e693af076e0b341b6849b1f6903a60c780e8812b0254074d1cd01b303640748024890309848e644798d8a1b0c4a343378bde0cda1a1c113068610ae2ec842a86f309e4071864f290e05441bc442b8bc626221a1c1130bc60d0a212c1591db21dac130818f011e07b21a1c34305920ede121812511e90d0e08985ef06850d8607892ba8687044c19bc5e3113d044e1b0842b094a0d0c1db8113084a18dc33082790a9e0cdc4bc44258272120421244518cae0f0411984790f31109644f842502ae054447a83c123450ede22884d112fa0edc12488a51a4e2be449844d18c6e134461f88a489a321a4228c949228626221a1c343094a11444588993049253c2228c343094a10ac9d784d108a218d433044d18a9e114644c824929e225e21a1c4a508560d0ca78866307b24ebc4c943b7a9e226221a1c4a508560d8412183b713360d0c2a78450876f04944838a9b02720edc47a4125831646448d18419081e1344092821d01b6185409b83c089a3055c0a883c0894b10ac252813f131a11942358a9b275e04e41ec8588894b04fc24fc9a1027e344c4c6448188ca11ac31e858888f303440e344718ae206540aa868688a318d4232846929161472215c13f11be10ac31988d4885704fc46f901b116e0d8446c8663027e237c2338469049221fc8d180f10a91109631b901a8847060c0c6826087b304fc1ec898d0c76260a1f5c3c10bfd0f66319863512f10de6950840f078208c43cc818706f208ba1e0c10307810f168e883a3078303fc01243b788ca11ac31985888747040c89443798c3e049a1b6c44f0ca21cb4110804d19fa1234366894686d71bfc3e5416d8ac64a7a09fc3b7027e0de44b0816d02e2195484585cd06c225ac2fb836b275e0e8a0b6c13f06f225840b688cb06da422c2e680ed125610cc1b0896b0bee224c1dec3f108bd0db609f86550ca623ac4b594f71c620db20b6c13f077a17340b688930bee0d844b543bd827e0de44b0908b0ca625ac1b085d312c90ede2aa83b687470e8c4b243b788ce11a42a143b5881e38ca1cac5c30de20e521d1c8cb0ece224a1b6c893276e25021b5c9731a262592045c397011505b609f876712c904fe2b2839f02da0db44c4836b0c92220c94f813f11490dae1b5816c86db15941b687f70cfe0e862e6836086db15940b6839f0c92220c1b6836082db15941cf816d11f60d842e988f4873f17d401d8399a56e19fa1b5c46708d20dac2a480f1243a49ec22a816b12be1e7c1ef91b886d715941cc85f51daa0dac23584690c22344c0fb88d4873315942358469073e0d842e6836b073207dc308439f9a262622045c7af01150db62ef836c873305b41cc8ed51a2623d21cccd1311a90dae0b686450c8218f44bc88d50abe23d20b6c56506d60de4324846708d215240b6823d044a00ec1a1846b08ce1e742d2416d86d619242b2803b044e05ac8da837902da0e64050839b919a07c21ccc39919ca4ebc445882b117d0e6644c8d1b12f90de623384690aa2150a1bbc64b0cf10db645285d3113d0dae3fb836a85a7191c8f541f983f20b4a1b5c16d10290d8e398941c82db17342fa85fb02da0d8445243378c7a0cda1b0c46b08ce0d763ce859e82db17d41ae85cd02d90d762e6846508d6262409f899b0efe18f42c3413f827e18ec31f834392fa4ebc46c413f8b9a11942358589027204fc54d88d8866f1194235877f0b0d05b6235846702da168219ac58d0c12164218bc3a302e50be68548e7d055241ca174c2e921c612bc88342e9898e12ec86342d587de11ca169c46908d61842168c6490fe5049e1309279017902960528126859b054413042cb8caa066411a42c9886e546c31b845f0f8e1f7a162c1ff0d4e18ba15fc117057b0bbc05e42bb839e391215cc44b25410a6620c91b08523039498a4285a3be4ebc3d18a9e8503133400042738d961c6c09d400f801e20ca135c00f0fe9098e007873682d3003c0b44261801e196212fc00f0d29096e007842284b3003c3564257801e189a12ac00f0be506660078198845f003c24f420b801e24a20e3c00f0b2d06ce007857c8347003c215417f801e10920bec00f0b5d057e007820a8293003c1f5413b801e0f62012c00f004904c602785a682574c4c49c41258432086c2078613046903d62a986608153192c9d1408b8f420042031d1d50fd611243c9402181e20c8200ec4471a19005e2ab80fb22ee23c2007d4770d4a1a5c3548255001e005c3fb94a30e92418423091631266007468680e3088e3ae43c782f911ae45aa00ec15f11a6091c4904017801e51dc12b8255004241dc8308063002e0a8c44e83411216114c44791b511ca)))) (q (q (ReplayFast.packedGroup 6 0xb9a26ac63b0a0e153426a40978eba07e43b787790602278c2a882e7012e0fbc19e89d2812f1c9c324823d13522a6c4a388c908ba1d9421886f90dfe1c044f2817113a61c54a1780968ef31de44f5937f13911de63b7876d8a0e15443b6476f860226fa3b6c0fb0a891d763ae8a2b0eda26e421a833f240a11723b6d1df182e28e23aeca2b060227c23abc9f70f4a27fa3a4c9af0f4a26da3a3c79d13dd1cf617086ae8e2b111c079815504c24a8237ac5690c211bbe2e9947283f307e43fe871503f246d44f844ef86920e4a0fcc6ef0e7a1bd48da81f9235a26a20fcc1f9239a1d642a8811b1fb507e63a384ef03f246d44df41f9a36a38c4231932313ca0f7c4e981f913cd1d1e23091b5086a26a239ed253067e11849918435134d1cde2b2839e8e4b00448d38fe90f7a3fca390d30306311b1622687410d8a1fca38cd0cb222a131473347178e820b4238ac33b26f11c3e28781348dcf532c61288868247140c37384fa812b048c04a46ef8dde488451c9253236a27ca37ad1b513d51bbe91091ad137517be124849d0cb61ff42f7875c8ddb157447846eb821a4732371c4451d7913a632d84e88d3b1ffc8a7461986061a721f1c2ef0d5d096e083895307462174309861f0326049c12d42b981c2112ca0582b904320e8c30c815507c63af236ec635231914b62a782688a474eb49558a9a893b1b5c291852d093a45ca36cc43308622d5a36bc2490bde155c33343bd84920ef2367c433086a299222fc3f10866117a358c2431a7515fe2bf835e8d5f114c94346ad88662b12354c101020a0092194c42d06524012353c40505aa3eca352c0f105111a262f786888d3f1cc439a89f28d2f1cc439a8ad28d2b1cc439a8b688d1b4abc41a468b8bde17b42f18a1e8d13178c4fe459b886610dc5bc4533809a166a06bc3e301ad072e15287d6835306a40e54383870614ca165c4550595022e2c9808a88db06b4236423f847e2212343c63712c5008e1ee80228d0b11240d987ee8cb31cc4a4142ed85d60bb428746418c6a14b63198a268a4734ec24ec243049212744e4882d1395127612485230cb6490c2968471033e0ffc3fc849d0c4f1e4485b87810efe282a24ec7910cb628445198783093914b632d86270589148e12482470cb641344d98657248626bc1ef879f051203c4119816b237111c632b84710a46036c06883c1038e08ca291c65708e2148c1f581c7078214b2291c44702ba0862162c6570fa62a7c32891cd275a148c16284508c4f195c0ff87f9255219448e68a9b275a11440aa82c50a2e157e291855e8c130f7c4fb452da2fa106c29687988c0f1434a6e4221a1ea448425690cc808f09ec0258047044108e69c782388be7357489c45e58086123211cd445282e08e218bc6df062d13d627a8f648b8f388c1568fa08b8b266473e45c38f062c222d7c613263516ae28084fb0d8e49822d3c6930e2908e6a2293d30471168e17580bc8b3749dc8f287f289a3126c03e42a3a84a0a8c15593e685473e2c1518f9880e7010c953406d80da01cc15582b1202d0be617c84d11c920ab4834407380e6416a0e5d2c31bf6384c0e58e188b33080c90140d7804a035c05e4597899e130c72640eb888a03aa2cac4850da21aba2c8c72504b1163e32682588b1b17142e0818f08f90e560c58657072a4b2a2c5c3ff033e3eca2c4c5890b1612b4468458b9f96131c70b45899f6a3eec25d8e148b0f44c484987bb226515fe101944e8afb010c02681ec8aef48ec94983188adf1b1c246455fa5e2251a05cc0b90a1d067e1ef855e832f067c0cb80248abf0fc41f48a048aa7181c7f6454986920f42268c4d105f114ce00193ec84a72f1c12987e921750ba617488b88a5b185c05e452985da0c6228bc01b0ae23ff2073c18f0a2d035e06b80e68a4f106ca0683e28a4b18cc31a8afc829717e40a5451f8f0a2bf21d2c79f0749147631b86608a2f0614012443d8efe1cc43ed426b8bf20094135858a87af0f5c21e43538ee20d4c4a386932699059600a800902c913d60d88f2089e7389c6028a3489e30a4c8d944ef88ae1baa274ce270eb9139e2f18b7a81cf039c01244e38e4e1d8a26ec7410e7604ea26dc79f1655136602181f285a717ec16944d588ee1472235c48308f50f8622583e088cf119c23544d1856a38ea252c303061610b224fc79f2aa511e631e948288eb04dc012414d802a15d204ac095029911ae04a868c88d302544014467812a202a232c095246910ae078816b24f50296052894287b34c2468491e2874311d42c34045888e011217ed4830fba183417e43698f3e2bba19bc3491a2d02ce059842c808b192c719821d008a02c622a82cb0162487214fc02123a10a262a7907483f30d241fa8288827f1bfc089c5550ec903a6074813a812b044c04a846b08d24d8a089c13f131a04fc04a81130ece22aa089c1f907a6044a0fcc13f012a10d40fc8b39123d07e609f809503f2256419e893b013e0a7c06c8900853f04fc0c48455232207c41d0899683f30f7c089c927012903a62b7877881b308f41144095812a04fc19b88df01d22bdc54f86cb01b2240408985cd131a17ac2e988ab132e231c92187930eda1dbc96540e9827e0cdc24f40d9866e04fc06c89a103f218f44c640d9827e0cdc4c6809511be2bdc3bd91cd1536038c09c80d8812b) (ReplayFast.packedGroup 6 0x46fc3fe844902d247542d992248187163c16291b500be273c0009383236e2b9c22487d30ffa09746f3873c80bf0b141189383066e1d6422e805f0f4e11241aa833708ba1d6417180010c9a1ff495f921923aa0a8404f87271d122a64a3087610ec60a0406186b52631017ea4283e5013e0f9415082e327060c8418f824f00be03dc5448bbb03ee0c7207bc2e306424e0c1ea8a9503ee03dc29c834706ae0d6c17d835901861194328433791de286a118c2310d06474422a83a3031203fc39f83f70df622cc19b473fa3a203c439f45478aaa151a39fd1b725762e32341c231236a163c00082c527062b64171868315ce09761fb84490c9a1ff48ea8b390e4e1ce40bc876128c21a1404f86f904ba51ba341d383232519467428e2d11923802118d1b5058a4134500845524860b8c51a832101e208c40b58599a77628c22c7c58f236a0b1411e938308ba0cf49ba458f858a46d411e937f14f514be1fd81ea83f30fa40fc444b84be047a162c2c5089e112c6868b768897113c686844b089e194416287d30b1e2c0454d91cd275a14bc5f283dd26ad14be06881ff08aa0e8c0cc82310e2a14bc42e80f10b322e9c17083208b1f10cc225845b84821182225c44f1a1a0002215c73f0b1d0b162888001035a10ac916844b06022d9c56887fd0f3e1a0c57b82c515361ebc45690b88857116c3fe844b0a220004568842b0d0729ac3b38b7c885719441d187150855116e39a87fd0896144400083f1236a09143e287d303fe113c54f8af7153647343bd86cb027202fc3a58a9915ea1a8438e845b15b21abc573445b88aa1a0a225c511186a0002023c44f0ca24dac0234395872a468a1e2c0ff013e035e37d81ea80030084000801f180610dc06b8b01078a1fec2258be5067e116a225c33b174e10dc8e880f10eb20c8c19f8111167a3a24154845c878b035c5808c03086e0f14a3f82ff8e9a1fec0a2c75922c5035e60180d7044610dc17f8bcd1a4e051423040d7980610dc5bb947f08962f9406b8ba7067a116e0418b3c88972ddc225845b067a46645e683f70f61116e5bb8ba70682247404f83f90fae2f32225c223028a46d217fd14317f9035e11182e3236a051417e8bcd231e18c4a41401f8002008400f8b0101ae477c552843505fe0cec5d3844d0fa60a7c1708ebd179a0d9c19f8b3c81af2ddc21980d7078b15ec17fc8ef17c9035e5bb8433174e0b8c14f8be508ba0f545e688c7154a07dc190831d063d007e00080210446007c0a291df0fb9007e8da8b7723be46b45524001803e0f1417f801f0042000406b833f182e2c34559843508ba226ca4787c281af35ec2258d2707c2038430b821902a20cfc0638b0d15ce2b0c21b932e818f03841e083eb030e035a000c2ff003e1fec010874d28fe0d047ff82a1013e3a0c0008c171c562acc5d980c717010006a3f874d040e092c40e88130002129c2ad937085ff007c17f83c5867651fc17343a582ae086a17fc01f00420bfc22d83a5047a0f1222dcd27067e305c5a3836717b10bfe3fd874d28fe0d047ff845b047a1e1417f879a88b73ffc11e83a507f242bc22d83e91bb61eb23ebc76b02b2108c0f547ad97662e045ec87ad26850f168d683a5982e2aca00fc021003e1f5c19d87d723be0e941e983e926ea48641e283ef15861f7c59143c5847a1f421d2c7fd0fae11348ef83c50fce1fcc4938a7b074a2a523f9ca5b165a10d447747e78fce461430991d50e4e0b9a3f4c43516711f9e4938a4c878b477c1e287d08fbf115419b47d786821f5c3ee938308ba48642bd920a8faf1f743e2869f847a46b200fc0210fae0cf419f801e878b08f43b68a7a803f007c3ee83c50d3e0f7c1808b668d3f4e0c22e43c58fbe027c1fc869f08920d240a78189078a054c0f547dfa7062b645688a4d0e6a031e06393428d3f1f7c34f91d08fbf2b448db8ae6803f08f4111809f0fba4e0c53d8019003e0b8c9ad934328720c823eec8c70fb71ff421547d7867a1ff49bc47d1a35a4dd423147c5803e0b9a3e1cbed07b62d1a3dac08f00491ece2a8851a8f630d24a2c47ad817e1daa17fc3fb215e0bfc3d3c3df17310bfe1ef8a9517da2d9c3b582e3017e0bfa3cdcbd915f22d723c2c35528e24bca3aec115225d18260a1860888cb11949fd46fb82a6056c01246098f0623b224cc651231e10ae54f902315ed101e1c887e31ba507e61f78b22812f1e743cf8a1880431d74010809724a626cc21a845d07de0cfc4ee40f987be1e7c22e8409080e0c8421583a6812f00843ae81f9012e403c92982230f0a18243ac879b01f210d422e83df07de0cfc4ec40f98496226c28385510eca20dc07c86ff0df6496424c85428f37494c2c987af0f3618264d58609124d1e6e929879b086a15443ce845d0eca44b41f786ff067e15944ed479b935e0e943c7c33f134d1e1622a869f24390dae3ce85dd06d5025e9298097139208f44d94097a4a61e1419d80968f0b494c3c2823d0aa246a419f89bc8f0b1db44d24097938208f44d540218eba008404b469f8aa203c483a4021a01e1a7c4f589fb05c600849d58a148043403c4fd84550042487234fd00f05ce1a7c39a86490eb2141c2a8854501e2487495684550dfe279c4f4879f0aca00ec3bcc7af22591dbe077811e812f1de404b89fb13d64d5c1f7833d13b9025e04b854d8d3e)) (q (ReplayFast.packedGroup 6 0xd5e00b8210859303ac10883570a5e1fb41648a4e8a5f03ac10883570f1e149450e87ed14910d5e00b8357236a2b3c69386d713990d5e1ab8d270b150d5e1ab8ed902b21dac06d80d104c2039c047852f06811936463858b803a12721abd1b508c60fc44df4211812a03ac56a8243012a1e1404a82110cb654041ab4211812a08444218a6e842302545a4843304222e3c8258b88842302549d78356829f0d2422381590ed6108c1914095829e03ac04a82431a262b5a04ac2c9029d017602e80950421053e2c580eb029e090c56d82470ccd189e31c863314ed08fe32d864c829f162c0758627029e08fc2f18bae847f08fc69d8ba8847f21a46918a7c829f162c11f858b118e348c0a7423f918e155c2f1823f14ed199e4638a3e8c4f546456b458b8b161b5c4fa458b81d6162c24e85ef13fe27044fd82430c6a53f22c5c65b0b16175e00e904c8b17155c34486668a5717649c9445fa476472a1f0c69b28d50a7e29d859e8477389c33040eb81d60a7c22f8b870c6a08ec1f0824714de04941de8b8a87c303ac14f845f06af34ec5c3429f81d6196c3fe823b06ae117c14f83e10a56031c24c452b950618d42eb445f86ae08ec32d87fd01d60de43ac923d0ac204fc54043578cb61ff41239378847703ac295823b093a17bc5048357141908ee11d865b0ffa4ebc68289ad14be092422f429f87c20a7c2c5949f018e2a0c2ebc3bd150d162e5ad8b5706af176436e429f85c64eac14f8bbd15f22eda11dc65b0ff2175c07682790272162c1ab82491422283411d8a0a86af1c8434383568b17490c0cf83ff0b1609243138a108baf26b454582490d0d14ae123863901d6258c33185e31415148654385d715010f8609291a30d4a2a0a063d17f1af60f840a88617018d0d5e8da8b5e840f155c9b7414faa3229da075c7ed0cb61ff4103818904ae03ac3d78759029e1d643d794c122d9053e3ce916c81d708041ab865723221e9c04c815b0832103c20d85f9029e0d04137839301d603742ca901481d709bc04c80df0c9a03ac80a87430a56148492443c58bb2178c55443bd8bb246320c4c455069247441fb81891a2e0e8c1e24207840e1eb424e85ef1c4e0ef48ef94c30fda46344d943bd8cb6081c3fe87ad093a180471385ef077a1f14873914a8f5b081c3c7c65b0ffa11243f887271a550ef63f38247093a1764a4e8d2f1451081e3c783bd293e081c2f7849d0cb61fe43d684370f620ae43d78e270c02025c8a84207840e091c16487de8f1f0ef407687ed0dae26ec21b845d07de1e3a1dec3bd0bde1f5a1dec01d0fda1f4471583bc8fdb091c8d647d78fae526c3d647d7848e0b243eb47e7848e348a3efc5ef145a26ec2ae87dd848e19923e8c7d113751f5e5168d2f13e51f46a7989a888d7158408183c104be11aa3e2c9b313521f0e2ae935a8f63376c4d947ad937611c42238d0d293e176c8c68a2c84af463c3b580db01a2095a3d3c35702b60d5c0c5809903d91e161648b8e8e430b24508464d8c9a1d140b444758132078c23a41f98e421e1419f81f88f3708f49104785892e00045ec8b5d0e6610dc5e8873f8c7a1f8239ec23d23691c8624b800129222f6235ac2e3053d1a0e7308e79095a3952244c5970911194620892d88b33003400481aa8557166432882ab056a38da328d071055239da2e5cce1181a0acc66445978b96165c38c45cb897a13242658e508b6701c490f8cb48b33428472182ad20c9163e7838ef9037e37ea27ace67295e12dc72c4489a9de3992232c04d09110f1e005800918bd0d1e005942a8687026c048802484ff0f9c22e405f825a4a0200fd38f1e6e047a000c00106761ff42c7801f035a4814000834723be0d0c201859904fe017c834865709164e6414b8f3700ee172c0048e4929b213d21a1c001068e477c00f83c724861dec1a143c7868e1ff40008465089a1f4c75e83070fd9017e0d687af0f3e180402f909c85bb0b741e3427f8b66166413f92910ece2d0a2d9ca7b0ece2eb22ccca950ece2fa22c7c33f00010d1e00f81ad068e4134000833f0fa1017e0d6805e88cb000419d84648a73418c39044f385da18ba232c7fd003e06b450780010eb242cc19f840487cb07c41c081ec834706340d143a1830609720d1c18303450d6e008910521c2448c254817086b301dc0f8401f8002540400f4357a3463b641e04257845e185430982350466106408183c104ae04da1a3d1df00010d0e4188aaf0f3a177c1f887cc866f18fc2e985690dea14141d093fe864707ac04f9454863f0f7c47c431d88924cfa17dc7a907a10b1629f908685030a040e681b91c190a0672281b71ec509f6171832101e21d8ca1b934284bb027c8c44231a3d201e427d40c388aa0d0a02fc5df09e5000616293830002030c02f823116cd008e122802284630cf49d8845c80bf030c00082c514d6017c2bd883113e1017e00082c500bd030e00082c52706030c4778b66818700045a882c514d64e0c02f846108ba0f4c061824513e1030e22a91d1031203c4191827d281e125c5ae405fa70600642304001858a00049c1892480030b149c1805f0002030c19e921908b905a6224943481ef02842b0811e818721740b5810b020e47442cc8a348003163c162938300022bc422e40018b1e017c000864d058a4e0c229845d07a646dc57380c32382) (q (ReplayFast.packedGroup 6 0x22c31c86650a96047c05f821281172a440458aa881b7025406d885d0302061c47e810703b200ac00c81691a7618cc31b8bcb0286208a0b4c63304be047c2a587dc81b721740c0818711fa041c0ec86330056036c0b48d3b1545036e12f846f023d00ae12380db0056530c5508199077a2aa20ccc6a52345036e123802b2986066406d91d1248603c40fd8289154507ee2e7823b04d21ad42a78a7481b700aca61801901b6178c0fd823ba31a29920fdc6610a9e10e4a838a8e833300ac47e816915461f0c53441698b9e530c9c940db950603ac47e852d150d00ae00c802b0c7218cc32e8a670c7218cc54286330c72182c0cc8a9101b62aa40b491a28333182c8e8816981e2151206dc60d068a0f5448793010c4e05ac42e402b80560252065c4332a0d025624b80ea805723f40ec885d020e04040c38181045e097c07a811f067a152c12380190cc214841b38b40803300643198635012a00ac2f78a26805702540158019003a18cc31c82491369025601580190cba18c48c786310cb62ab427181688033006404a849d0aae08ea04ac3550032084432d802b0bae041c42e810b0202144418d809501b6066401380df01ea18140fd8e090ffa3bbc75990ff0156018407e88271012091c06540f581be158404d811e81b70d5400c82110056196c2eb810b003a1ff43d78601048e09243a44019803200ac1aa80eb10ba06040c3810703b2095c22b919101b6097c08f854b0cc2091c1e240db86aa0064075802b0af6115c8c8885d030e254c309810704ae196c06d80f529e6091c32c8a6481eb1d343d780f5048e2ac43ce80c90e6a2a9a07ac24714d9036e3fe844902d21fbc3d191f30f121e2c1458cdf0671006604a801901b6173421294be81b7036c00c8869118e025407a844105ca412c57e40f5a31a2c0a06dc019118e025456984370bd900661aa80190056036c9c9859329690066015837b020200641a483f70591006600c837b0056025432d87fd01ea0feca598701065a05c4389892c865b158432d87fd06e6155c88e40f5867a2ae41b9909e803300ac32d801901ea0f4c9ab40f586f6040401580f506920b2619e93470df652cc32d87fd0e020b2438983ef21510b269a38453020202842b081eb0306098c01280f709060cb423d83c923c20be207ac02b012a173416480f502e10b2632d87fd0bf20b243d7833d15721e7485c437b805652b40158095231a0dce12394e6863f1664a7591f501dd05661238a4e813b10cc59c4095848600ae1aa802b01d6036c04e809502b2164ca5f8662813b0d5401580db01d6025404e84e9118e18dc52442298c6646d4533409586aa00ac1148094813b18e41aa802b29fa036a015c4e9013a053c18f802b067a49ca18fc373236a0c7a0a7c3f7029d0c7e2e684e9013a109418f437389d20274983901a813b00ac8da809d2a322b3204ed1b5075a0e1404e831f8bb2139a04ed1b5075a0dec1c384490fa613a476c831f06920fdc9a382f1057e064404e8024863f46d41d6831f06e50eb642191b529e2299a1c3caad22e50e162f18a6686f7178c2c543738bc62d92194c38d00060bc2157c2af0b8a3922157c2af28d24092157c2af1332416a178c349268e1bec15fc20507c500ae274802b03b321744a9861f020e026415f822e805713a442e81870302254c310861308ae464408382010cb60ca41fd81e1005611243fe81691fda1fbc365878906de0dfc17891fb0f46267412f80f7168100ae274885d065207640f0857b08ae46443d7801112a618840838201063606b432d87f91c463b2c787805500560dcc1b7837f06f647ec7d0899d0dbe4d2c14143738cb61fe47f687b920110ca61b9844909d221740c389530c42184c22b82010cb60ca40f986fb05de07bc656432986e6112427489530c42184c42e84572322041c100865b03b61ff40b48e231f661fbc78783290bfa3e4c25388c11f8a13947ad811e86e70cf4274865b0ff23ecc2bd845723221ebc00883730f823fb21b9c4e90cb61fe47118fb30af6115c8c887af0022254c31082010b9a0e1c1948f93055e22f43314329870a0dcc19443879f661eec80441ef870e0eb204ec5f9013a07ba285c9cb0b9e2732149c45305261522274c50b093a13a2285c50b0d165414285865b0aa5142ea8285610aae3f82080c2ef0202142c06a80bc88571a3c348842a8dcf18e431a89b28dbb532c3738c25128a306a36bd1f306711a269818c068d0f12d487c4667807e4912300c65b0c02389c8a8407585f2209403a413b8e0e1c2409d464d8e96548c3174525a7762a42108c0db042203ac32682490a4a090c333452598c62a6c09c91df0cb6175c1218525139626fc8ce82e308664eac3bd845d138a2bdc4a383d306920c72333c9cb1a262742326c0db0b26196c3008e270eb23f9a31bc63329f913a632d87fd09d117b68258acc8b1717b45b6405d80ba089a297c0990f6914762f1901a887b178c5bf42c9848e292a103c6390c6629220acc6370c662c2206dc0eb05920924121824701b627345258869118e2c1457f843d1615036e12382430cb605643ff80db29ce090c123865b0ffe036c52785570a39056612382430c9a081c52440db8cb6111c686849d1db205643b5842501b6034413085f9090e039c047817103d60fec389856702410b2616482290421) (ReplayFast.packedGroup 6 0x1bbc2b180bf26390b96219879d08ba0f7c1f78a7f14a22a142b485d32776167c0b5825d0bf61244540405d83ee1f640d68d1304a220bc02e8242852312fc0b842478c8e2612075c497002e07e412380eb150e2f5c3cd8ae52216403c1b040eb8fee0dec0fb829116be0b9443780ea852310d40fb8251035a344c1b1941d00ba1c9c148886f17910a465708ac50ac60a443a7437b9516344c5424373802e07e202ec4430c8a0172172cae901b20cec5c7405d847a01748bc4247848e125c00b80010c920dcc19d801700020dec5378a410eda04fc54182e515010dee21a8b3908c208f419f8ab686e7003c885833b110647e43d7835706c32ee407c8b8a86af1d643ce910f09222ed407c8b8485cb17ec6724247892e2d6c52f801703ee0004324879d16b215a42e9863f0c22167c14f850709222d5c5aa85630bf6220c1234249847a1182123cac5047a3f520bac17514d1090e1218ae30efe2ba2121c7810b8508a611485f31aba42943e0915a84531dec4328d5d22761f1c853421189120b94108871909824342108c4cd29a905660ac8b450f022c820acc77f0f062c920a5c6530bee4e92076c14b08b903ae5e793b517a5032e5708ae315be11dc31d86ee81874bc43a940958e661cc45ba401997d6005e1ab8247012a092400b8243134a03ac4db8019135a490c04589ae812b03ac061801706ae0924121801d019602541b989c2819705641ab80c301da03ac00b82490196084408594f313dd08461ab82430492005c4e5914302b1032e0ac80cb2286030c327835701da038c0758017049227f451789ed0cae0842065c15906ae030c0768017049253cc06541598186193c1ab80ed01c608a407580170492056451b89f30216195c501821186c21e62075c0c3002e0d5c12482430cb603ac826801d0452270c8cc81588033005c00c821086e7042c50643678fa615fa1abc01709d102d605a8134858f1e74a60428b8f2a3bd410d4289a75e477c24c426b9a1a4132056c183015909a63078542840f1d1476f40eb8186005c24b80eb0032081c9d780ed142253cc4f24207802e125c0758019040e26b200cc33b003108a69d780c282b3090c4e840cb848626fa061c01709d2090c00b84e901860cec00c8159002e09a4065885d0a4608a416082e7141108a61b982690a99032e061833b00320cf41348017137a0d9c4e140c3802e09a404a8159093a0a2c06189c90a164632061c01704d2030c1ab8017093a032c32f923f0bb5032e00b837a8187005c1448269051612748e693ad0dd6034406180cb058e1984114826a8513005c108849d04d245fc8ef80e11af60d5c309828901e217fc8be92ab08aa069a1bdc269051646321b9c26906af289c8a18a2c84d74d6c4f740cb942a032c4f5422984d2173c2189507142d056600b849d04d2056412389b682b3005c1358269058e2c3a04ac21101d6270a00bc0951086005a015c79d09b5005e0ac802b1af618c407691df067608a41ab86ed002e2ea48a18ba28453056404a802b1af618c407691df1a4e031c1148d33070d08a69108ae882b3125c04a815906f60d5a0acc02b04525464524409586e6056404a802b23be349c1c282431af618c41c391c9105a2c221c3d1c916050e161218ae1182e2ba21b9c15904860254a56855d0c6a0dcc33041598056125c11440958cb6144401580ed012a1f643fd8159086e155c1bd8759247a1d9408e833f08ba3a2415a817886f70cec01541598a2200ac076815882eb174c0ba42f187ee0bc21a2c9190b1d0cb698485388477144c11d42e58b9a165a164c00309490b1e2ab8020829f349c0a7428b8c820082135c2690dcd06262bd818884230d541084269835a17ba11fc2030a2d08ee01787d482b302540158915045102560158159092e08a404a415980560d5411494ad047e090c0ac4229867603aa109c4fb112a140a103c6390a55066621d915282d33bd448981f2824f16640f5410f88822be410340f7a93207c406dc12d035500ae015819901ee006406d810f024e18d41218663122a10f2093c019258a2d7c8258b58821f2d5c48a8b788057066407b802b159618d400c8ac504522b3c0b4812701ee00ac5658a9b239a043c5668139017e084c5644229833200ac07b8acb0c6a0064562812702d218d40158019158a2a6c56681390e2107ee0c89188833307ec358819882970f7c5de410f95364734166808f275a0344073815106da17e40a5826b093613ec27f810f076e0b1c26842138c6a156423b85e110ed07ee00c802b01ee036c0fd8433293e084c28e891517fd084e5e78207a0962f220fdcb0315f2238c28f8ae0833300ac07b80db29e6155c9ad8b0281b703dc06d812681ef049c686842f01ee11820b4d1c915a503de1218127275e00ac00c80f7158a2b4c8a18acc81ef049c01593af1a1a104c13c8151290e038c07b80f10d5253cc12192bb15b503de015824301ee05a40b8854b29e6490458441699d3e1ed408f4143a23e432c28c8ea8824f050c42181690286049c1c28143236905a60a1802b040e45ca0a1c02b04860dcc0158243040e4e4a093cd230452406a04ac243048e2902045c4312a0d00ae015808b0129036e00c865b0fb5022e4a9885d020e184c30f81870302098409383a5004900ae045802b1c6203aa045c0db005623f40ec81070af6))))) (q (q (q (ReplayFast.packedGroup 6 0xf743b385eb0f3e1f3c37f873714e505be3b38a70824b030407e924300c2403c9298471024a05bc1ee83e7170505be0b79357169505be0b783d726ae2d220b7d35716a50496238864b0caa1f4c9d7835f06ce47342af823e81fb018480789ff01fa29e49298b4f26ae0f741f38b97008a2e2a07ed00f00c21d9c4ff40c58c92180c94f40c18ad2018480787590182144431d85070042175406286111b6619d46f240c58182141c2a8863b201e1d642b48da10c2103062b4859300c2403c32a80c10aca158c0108b9b0baa03140b78b9308aa4f6c2d040c18caa03f4060823481fb403c207845501fa05bc3b38b931a1a29c207ec455081e403c3ac85690b260184010810f1a1a1d5c2e689ab03ee18fc14f8778818305ac9dd40b5a8c602d41c74061a01e1d640fc800f2216195403086470ac60de416993a323f21ebc060856904ca2e4453987a503ee18fc896853b221d03063d78b9f093e1554896406180c2403c0608ba5234604942188a748183403c8858b9303f217445cd8565110617ec76a864914ea40dc5d44061a01e1d64283855103f218ec0d682230602226c07891a3182e150c03080c10dea07dc0fe8ce9049614f407e40c183f2003c8078b4f176205f43248a79110603045cf41f9a01e09440fc8bab0bee468c08780f111362e8a128c0cb201e2e72062d00f09222e92060c4350ab611dc283864303ee135428d80c501821cac397861104a215ac2b6854309261254233443181e2403c2188ba90c9213c45cd8547174a490c5c98023174600842fb87a70c122e1a278d00f11062e8c3b380208863403c6898ba2879348840ba427f8ac619da0bac001091102de05b89a9002e10c413f40b789e228f405b88fd14ba0f2488580f914c102de5338175002f005c29c8a6c802f0f242788a3d201e297452f83c909e228f432a87d3089203e4530845524863af400b80b722f914e66898a6686530d24194932c89e313c4532853914c61bfc2ad87648a7330d44d483c90bf615940508a67073e14e2278cc3513520f243238563274613c453185fb0142299c29cca69186a26a4a0293bb14c205ac0f883f701d513c61e48647186a26a42b193a314d207e63ce81f886b34f8c1ac9230876f0edc27844ff85e22002272ca650e662a9a23ac69715961ccc58144699aca07a4450444f8d5e166431540b38ee24bc405944018efe122213ace6b036e3dca126c2a5049909b61f88001093a344c27240e984da03a2127c387047a147210cc0dd29d907761c28d1309fd05e638980cf00ca05e47fb414183ba11d2099c573294d01a61508fdb027a3e343648133181e3e6c1548faf262e3c2c0e48fe726b23efc35c86bd1ff201a4800413d854a3e6c403844f1d8e3f9c2da84df0ea904ce1508fdb0d92303c7cd82a902663ebc1aa9317203a547413a84a11e16029423d830b028204f410c8aa082671b240d682a1049e0aa47d793171e1607240d88fe71e9240b47e686e126b23efc0998071131d04ce80e8e95262e3c2c3648ceb0a2a4974428885724b221d49fa859302661c34986869b0d320044234900106fe332c200946706060ec445a44698b0a1da43c384690fb21ca47fc830f0529113e0e981bf1f5e20347a44309928e113c18491cc87971f4c09a94da802f1f4c2248ebd08aa1954100864906921a8434c871d0e461eaca6d862f026a15d41e58549002a0fd414d4001802e0002010c0170041051e00b8146819f005c067452d802e417a295c01728fd149600b93b28a47005c4f84521802e2d4228fc0171765147600b8ab28a2f005c5cc450b802e2f82282c01717d913fe00b8bf489d3005c5fe44e7802e2c1a272c0171461138e00b8bac89b7005c60444d1802e2aba125c0170495129600b8b00893b005c51c449b802e288a24cc01716cd122600b8b8088df005c5684457802e2dda21ec01716f910ee00b89e08873005c58c4425802e2c4a1f1c01715850f3e00b8b468793005c53543c5802e2a721dec01715550eb600b8a5a874b005c59a4399802e29ea1c3c01716190e1600b8bfa86f7005c5f84363802e2f121b0c0171741089600b8b7080bb005c54a86490cf2194c00b8a9515261e743d786490cf24a7c008861d148609044d7805d03f22a340508a910a4a174c0b58225229207b4a538eed0eb2056c35441f9892217742aa81f886af1014239846d081a3c0a172c4fd0cea13fa141c017048a0082134c241048a293a132c4910aaa43d20fcc2690b3d05b608f833d196900b67098f851f2a0b7c0fc8fa3054200b416f8e131f0a3e540fc8fa3096a05b2016c6e11c26016c7c2802d010e2044407920f0eb60a0c18d82651f5e4cf47d686bb25764952132c53f02db05b47d341f9854212bc36086e100b600b466781f90eb60a0c74e80870da62044171920f04ca10e41e741f9895e203c0bb416da58e3eba079c64b01e5043e323816c81d7005c08780eb00022f5455791a5181503ae08781f901d6442c80791b706c107e608780eb236e2b9439e8a86821f005c0fc805d892e0172065c5650bf60e64441405d80ba442c3d7900f001e03ac0658649110647e41ab40cb819603b63fb886e819710cc08780ec80bb125c075843305ca07dc39e805d08ba2ba41e983df07de192456e8ab7013e2b8c31f93bb0dea05ac282825d03d617ec09c80cb042a) (ReplayFast.packedGroup 6 0x48ec80c82e884970f0493d4213a84e2af20c5c213023d05fe226873b0a5105f694f8c5e82df0ee43924133884e13ca063c51d01b2147a052c17d023a04cc32493a302fe03ac0be81330c92031c0c5811d274602840bf809902de092c0f280a4849705bc0be81330c92031c226811d0222045c0508099011e0cfc19d80fd0436187431185a30a5e1aac12a94a703060e2c22c82c882df05f40888117023a07a40b7821b0b45031e08e80c7253d0126949848725f60122052c33f0e26113408b811d0c32101c2bb8d03121a536c3bd8251014a092c12bc257047a0dac5514257957a1fa452340a5814a0dac8d68aa284a305c40528b2f152e2bcc1f788f884971bfc0f0413382fa044408b811d02fe1fdc33f85f703d207940ef823f0b4603ac2228132847f185c94e4225a01244c48ae829121d9088e323874f262a187c989421b8c2e47720fec64728ca422a0fcc03726e507862ad814282670264047852f0d5604ca0cac6ff15720e7484a418b82fa047433f81df03ca044408b8649089a19f48ea87ef0c3a187c3a08307017a14bc09b94a706a21e4a0bec0a1067e003c3898001023a028419f87ff019e44947fb855502e105be2978ed90132023c355811d01420cfc0a081e90e26185430e867900021ffc0ee80cf20b2449489e84b1220d05262b281478bf603f20a2c5d30ad20d72089d3af0fed035e9db801d004101ae324881a808b102c190403d86e6000400780290ff600f43ac8045003a01ac06b810b816e148c12283c881af1d6400087fb200a23dc05ac51d048a1272035c01d0eb200043fd8555225e0cfc08e90051d1201ac1228081075901ae21d8703022501162b38146807b00f400087fb00520cf44a9885d0216184c7049111008a3a2408b936d04360512022c4b9097612d48a59159206244ba01ec33b10ba254c2de861f0c2646fc00087fb001e00a48e3804500d60cf48dd80a7008600f429b85670aaa240a022c33d10ba254c2de80010ff6003c01491bb05d211fc0228e750ace00741978065029101160858604801f003c0008045016a062412b80d70eb20cec0ec885d030e07843fd833d2376384417c8149879e0eb48cb842481af00a400780010ff6035c08a81478aaa44ba0a2d00522223ce475c82090922134206bc00f234617f402240c7811e02640ef81e5022e04440a440b5801e0dca030c68300c212ec25790dc80c3440c26390c2808b00a40078001008a23f40c591a3072a1fec3ac810301fe15c48a5852f004a3a242be84c521d50116014800f00021fec02280eb018e0de4295874d0ace15548954045801e00043fd80290312011403080b5023a07cc0f8812d02b6061c704822f0782097c86c8e9f23ca117a05ac00f00021fec01480b503b241643ac912f229612c48884061801e00043fd8189008a00a42b38061013e02d673a8e0903e10186014800f0aaa159c00087fb00c2033c89240618052003c2aa856700021fec8dd912e808b0fec06787af00321c4c8af400f8052003c08940298052011406b816b00c22f7c3ce936917b9018603080f9004500a602280610046035c0c5802901f2284a014c0610052192406b8195024a011405a8022824b4eb422840b581f220c45464029808a00a403040458082018422a921d01e2442c011889b25760c8417084092a2e11740928045028a02d412289e8808b494c9d7804516da2dcc8a18b54828b02dc4d886e307ce2a02092c02116d609149298a9681af01840118655046a115411980ff020603c4190840908ba0f4c37e811101ae51d207ec67f256e19e205ac06108aa487408a80612216490c05a80fd048a10d4a1480c517ed03f651280210ac6031205ac06108aa4874078910b0046191402080b506420b8437191c9140d02d6122922080c301841b080b50676089205ac06106c202d4285857b01db09b49ab40b580020e14399806106c2041c05a849b03b221740c081870ec62be42a5844b06f502d6000838508820302030c001070a02d41e28061044a0b8c39982fd06c6007457c837a80c300041c280b5078a10dc030850b018e126c060c3dd08b902d60008385016a465c11240b5800201842858001070a110c19f808307490186030838506c61e0492185fd0f22051c34e406186360e140c4849b07e201841e282b9003a1d343ff852d028901861c2844308b900a60768023005203e45ed40298046305c07c8be2801f442c01186ff0e02003c07c8b26801f0cfc04f86ff201e1c04007910b0eb21954100802924f6487411b91a30302106420f87af01821fdc324848100c24a7c08f81e103b6097c05a80ea818345b43de87bf2296078485940618236027c0d687f70cea01848a487c921620fec07540618f7a1edc3df8e731d5e451c84c87e3199644fc6ec90508053403c3ac86ff00c2192407f809f001e442c32a86eb021a045433e93a3253e1ebc8fc80290ebe03ac37d83fb03d608bc9a987e301921efc8554029835a43d48968e6b1d561efc014908f0b9207847b940618fee21bc3a691630ebe1d72011c061201e195406089fd00462e5422a83a3046a48740c980f111362e8c418886f04be29dc8e687f680470f740118a7726ae494c5a640c180c2403c06080fd2486049401089f70c8e158c087803b0b9a27e437f83df0f3e1f3a092c125201e030407e924302de)) (q (ReplayFast.packedGroup 6 0x32d41e882278f2e1f3210fc0190042158c072931500cb0064010874504320784929833f067607f43fb81b124ce019210cc0190042158c32380e524a60cfc19d801f043219fc58f823f0e9e14d4311830706260ea40d882af008613b410f42198676006401080e50ac6191c0fe87f702f61d1497e87e52846047a0fec56319ca4af20f0c0190042158c32380e50e863b7c29a86d1047e06d60bd87f68367103c99d41b1937a269c06c89d48347058c1ab418b991210320bec065081905e67df82671f1905367a381b11e1105263af8fda81ef1c0401cc241048a00e452540cf8f5e00ac00840cb8f5e0fc42019245018e11b478f8f03048a0b1a063c403071502960108269048a0904042c4371bb6291a024c919068a01240d881c91e89012670c81b51c05006606780cb088a031c04280190092159410d80a50676192467293a30eb203dc3968305062a048c2c840f799ca159408f818b068e12349538716819f006404280490aca4af2065c0c7010a494c0248019014a0cfc39b80cb07fa03dc0f940cb8676029400c8049010a494c39b856501964af42268ce5019e07b4a4c91e90e5a01348c0817c819f33942268565031a068c0be91e900160bac981848d0e820c62065c049010a184c0a440c7810a032c024408586e6006419d80850f4e0a42042c0010676021428f8d1309c50216000808509ce344c1c3408586e6349c000833b010a0dcc69380d91a260ef2024c019014a0cfc19d800f009200041b98d270ffe033c3898ff7227a39f40b884c50972438c883923b203205e2042c0c7070d012602486ff06760cfc04287130eb21fdc8ac40858676029400c800f010a012419f844d0eb21c4c37f91370172437424290630da20b4205cc4c3098a39e2024d253001e006405281710092089c0b5839a810b158c072890903fa047c1a39292809305c48d68a44803300642fd800f010a1134324833f0e2617dc92980a50676095419780b923aa536c33a877b0242165410c81990dfe0534069830d00920dbc1ba86ab00f207aa0ccc6ff0331048622680e5040e095c08f404980320214324844d0172475433a804904aa0cbc128833b0bf6003c22c87d3067e1c4c05281ad0b2a048499380af27fa35a46cc823b184d048619780a5003217ec04286490172536c3c4844d23aa19ac33a800f0fa617dc19d83190242047a0a6c5950e260784170412185d604cc0a68108817309541978251067600642fd800f08b217dc3d780850fa60cfc38980a50e8a1cec18a830f01721f8c0d987590dfe04846e791ee82430dbc1ba81eb2926551437b40b9889a19242fb87ef0b0219d4335834d0172047a024c255065e021422680190c920cfc2fd87130bee0294381804902f61fbc16885950cea0c541564049865e094419d80190bf6003c22c80850fa60cfc38980a500921d1439d8307061e00148f781ef06de524c712404984aa1c0c1978085089a006432485fb23aa19d40908253247601248f280dd080d04863bd8255065e021422680190c920cfc2fd8713014a0cec1bf836f0242109c6328319203203943968468824300640428649089a475433a812104aa1c0c1978251067617ec00784590fa617dc92980a5067e4c9c08f81e1040e095e1a3804883c31c4c2ca81e104ad048612a8703065e094419d80190bf6003c22c8085089a19243e9833f0e26029417e8121063633842b1867506de4bac8f791d484ab094419d80190bf6003c22c85f7010a113432487d3067e1c4c92980a502e20ba4075825506360dfc1b788ff0b964c9c9c788b5023e0c1c63a431b889a192419f833b0fde0b4433a8315061e047c9c788fe84ab4fe49609493061e537a128c33f0032494c2fb85fb001e0214226825505d205c43248713014a03ac1fb834925820c6c186830f23aa19d4103825085d305c48d68a5284ab1bfc00c85fb010a113419783f706920c6c19f8713014a0cec17482530cea0952174c0190bf6003c042844d065e0fdc1a483510f120c6c19f87130bee494c05282e903320d742478ac1028a2afa174c44d0c920cfc19d867523aa137417486f12032341c1e6435d85c2066411e848f14ae051452c4351889a5064168425380320cfc2fd87130bee029419d8199203238941868252865f00642fb925301d50c6e91d945b00910bf69fc92c1203248ec2c440858fee0212170ce1b1fae13047dd42ad8332094e3b9811e8243386c7eb84b509823f2c7dd9019247623fa042c1210676029400c85fb04ca0cfc38985f724a606b40758595001e02140b8901904a5048619d80a5003217ec1328041067e1c4c2fb925301d6165409082e9023619bc33495451ac250cc8f891f90d361a6400980150a1e15d43178cf71a7e331461b8df11b9e3114156886c84cb158c072886f023e0d1c11142538e263fdc2e39221166d06661298199098212a472e41999ca212d485f408585ee0ba40b88ff71fa63f14711805b0d6600bc042881123a6483c9be925d0332099c7c9830d061e3a6428c8ffe80330cfc19d8001003217e43ff80cf0e264d9a00cc3731a4e0004052833f06761ffc148801904c90ad68b191590ebe44ba138d4a1129d00663ac8e8900320fdc1a490b3056a0aa48ac827120ed00663d78018852300043ff81890f5e1d6400cc01922d909961f1843901b20eb212ac2af05f2) (q (ReplayFast.packedGroup 6 0x1d64022801b023a031400fc6752009006e19d87591e9203f4802833b0eb23f6c0018fbf00320cfc17b867108061fdc202844d040e0d5400d803b0e263fc425f801f05a20c541878e951f1a05e4018d1cf0065007e04481491ff1006e1aa8fbf05ee006c1bf80891f1a05e43018ff91082129c9089446803711346768ceb05ee400416886bd062a0c1c1878e95256a0ea47c680111f3600c418b8fcd1c3a001e27090588007007c00d80fd000e013400f801b000601149298019067e0cec31086230ca61d640218067041a21ac048806d018b3f9c70e81bf1e9101b6036840c812300640d2815f07624c42036c06d1c1a06ec739406d836e073c7aa82a505663d747ba86c70d6d019e021833b0eb2001c00d804524a6019c027806480cf006402f40659fce3ebc0e98e1c809f01940274043803607f4021406583a206e47bb404fa13206ec7b14043800e33f400f801b257a113416886cd0bc9001e00f801b000601149298019067e0cec0328111009e12840fe840505aa354c0218653050e001c033840d0189019e07b806c8087354c20284a1008619e432486810346121c033868f01220a6a039c6151da101b63ac80c505623fc2033c0a50545013e027844500ca045c00f801b043604442d181fd00e60e441c7829d06960d0a027c0650036006419f81fd08064c0c039804e80cb000c00f801b008a06a419d833f003201940fe84032606031c027811f068e4a9a032c4050351006e022925300320cfc033806509da006c0b1840500d9006e03284ed003e000c92980190676034c065928128ba33f400d80e518bd032e065806509da019c02283f109f1034e065844500ca13b42fa8067003e000c022925300320cfc06984f9265a0fcc20680ce81a7111400c833b2502517400d812f02120e34186811e8197111403284ed003e000c92980190676032c02692810702517400d8109023e039418a848d05a24abc05287f72009032e19f80cb0262019419d8003003e13b400c8403018e047c1a392a70da20f4c27585f5008a494c3ac80ff1a0a1e3496b80d3081a401207fc0650676000c00f84ed00320cfc20180c7023e0d1c06592a70eb215e436886810ef60f4c27584d30b9a1fdc92882590fca508c11386f681a703dc47f40cb80320cfc20180c7088a007c027830f26064c5416887f70e9d031e07280dd061a4a9c02740c59f4e3e9429f8ec480cb019402192fd022e007c243817b0fee088a032c01f00060cec032826502421fda036c2d509f1019e00f8003067e0cec40b806d00ce19c403280e5023e0d1c65a92930fc901b600c925300be0cfc40b801f0006011419d85f509d606940fa806d01ca16cc08f406da6064a9c246804f0d1e068c20292851c49019e19f8817003e000c19d826500cb121c98483c6809f1114277401f803e15942b18675053a0474001804524a6006419f833b090a121c2ca88590d1e002414d817d11fe068a00fc5630aca04740228019067e121c02681a90b2a1012001c003022a158c2b2921d046e106c1964003803e01941008019067e013c2018455080a11141a492eb0a1e195411a8003059601341c9924306761d6407e80670c0604d48f784eb0ce20ad2027c01f00061954022925300320cfc19d8065009e0c4408b80dd021a01b4058921d04664dcc20c81c7261213ac71280ca809f019400f80030caa01149298019067e013c088806d018a19c432480d3036608d402f8dd3018d034e67d88610d120134063c2d50d4e3c840e08e48818b1954100867d0fee1f4c0bf850f0c5e031418386cd20c6022424685f50d120034026857505aa1ddc27c822d1169031622687d30caa08040d982d1046a16a409a406d8caa03f2027c655023e013c11940658caa0cfc005801b01a603fc125811f009f205c07e401f86761d64072833f0caa21bc001804524a6006410f87f7089a1d1418c842100be007c0628239033a100c063847308da3c6a00fd25300061954437821f0032043c3fb80e50e8a113418c8421067e086408f80ff26b2011419d85f509060b2c00f806d0195000e32a833f0676000c186830f06060c2c36a804f09421a0409f8ebd253e19f400f93590eb24e7c98184d30af21fdc3d786f704b1011600c833f004203943238563008a000c187830306161f9449c8edf0a6a4c5402784a10c4a18b411f80650432047c08183c10d5618ac1168137071206d2032c0190042191c2b181e1008a0c3c76f804f00ca04fe01d939e80cb0cec19f801924a600842b1864701ca01141878535047e06c476f893926b2142425085cd0fca1d643fb817b04b21dec97e8603023e134ca1186f70f2e0fbc3e64045803200842b180450c8e0394298823f040e1fda022c0190042158c072833f0676019432a810f10de4d6410c811f01e203fc081821f02d604fc2fa848305960a5c2018e2513aa277c4ec87a107be01141d3413f80ca04fc01442398ac6039419f8655021e086408f886f043e08b49ac80190676180c0ce823900d9087e07282350fee1d140d942198222205c119406580320084032833f26b207f2032d25300320cfc19d81b10032008410c806500db006419f81fd080601b471287f725fa05ea032c219003200842b1864701ca494c19f833b043e422c3a785cd0fee01940d8844d02f61f940d983190ef64bf4210811f0852) (ReplayFast.packedGroup 6 0x11c415c83eb0c26057c293852503f24f94a2490b320ee047c744911107020df42b3916b20c2129c35f82a50da5000e022833b0eb2006c3298655004e00cc70e80031fb619a47f381d308c5000e001801b0072007c013833b0eb201143298655006638740179253067e0bdc2a584c100763e34186830f023e3fe40a48ff1200a01a444a866b09f60ba201dc4c118e204f41598ff08073011400d86530caa00cc00f833b0eb200e47ed85130a2a3fe418a8e948073011400d86530caa00cc013801f0c46188419d87590032046c3348e95018a019428c81a507563fe41d8924a806b09041228a4680670cfc00c9253081a0fb407b4027803e006c32a861f06761d64001804524a6006417b811d022e0444123803b00623aac77580270a321d8a013c245004d00c614185510482291a013ca7501f6291a00fc01b0caa194c30f833b0eb2000c022925300323efc00f8e55023a045c08890cd1dd2168c01390590a7e430a013c343004e43540e281bb0069009e33590ea803f07040db8f231ed25174958401b86761d64001804524a6006419f801b003e00c483e8027219a047408a85651caa019c02181cf21aa40c468380608063070c0dc81cd1e463da43338e54804f007c00d833b0eb2000c022925300320cfc17b80311caa07040db81cf1e463da486a9441025a41ac019882102c605848178355004e0a94a0181768067129c25a9545218500c62a5801f00360cec3ac800324a6006419f81110066019c01890c309661c4c86e40359e4604b47b440319d36437425384c920b243542d882330315007e00d833b0eb201149298019067e007c08e8031007200d403384bf0952013c8518e9b210d013e0e181b9009e4db47998e9b1e51013e7bd8e9b1ed900d619f801924a6011419d87590036007c08e80310072044408b82f70136016401a9245046610341f9801f008a00c419d87590036006404d925305ee045c088811d0072016401a924500aa013a02cc1c50386426402acee709c20b1201acf1b1d1a3afc0e880350a2a02ac79880cd09ee207c2c18f328073423c0e181b900b100c600f811d00360cec3ac8003008a494c00c833f0072015402d91190062019c82c87130441016e0e281bb00b33cbc3338f7280ab03f42fa806708061c4c92191210e0a103201cc01f00360cec3ac8045067e00e403384bd097e12a402a8e9b20b201bc89b85bb0b623ccc0d78f7a80ab1c4c8814039803e0474019c01b01fa00c604d8111022e04749298019067e17d42018031047e19f43a785a30c920b2c0524031867e0064202844508060f4c0889349006249ec0c985271d7900c6022925300320cfc07b840c803f006c19d8759000601149298019067e0bdc00f854b0066015403380fd0bea00c42028403038206dc1cb803909fa406402c86710fee4d24103805b1e023d7c7bd837d0d661b6c0b98f5880b70d2422283b11b3a10b418382ed0795016679c8f8122b241dc41086b30db605cc830403980320cfc19d87590036007c0199253008a0154033854b01fa100c2028349006206dc0e085f507a61be426f8059163e19f430d8f391f02444401c93172882016c993906120ee093475c40598df2006419f8403080a0d241e9801b06761d64001804524a619c43fb9349040e1b14986937b0e1a1a6c01c85491c5204cc45a86e30406326c0fa81608073115401c403185ee10142018355069200c41d783b10766115471c8e0d1d0e10340d78e0100b20df473c82a71c59016626f8e6110e6217c98b920f04ce38b2018c355186230bc17b88dd264e38b46fa803104cd015625384bf09821c4c73c4033808a0a0401984a7097a13042548e732a8a3982019c0450502152c001925300320cfc19d80670066406403b922b09f900ce14080330382073478d9067025a05840b180dd04de3a8c8108515039500ce14082f71c7239140e18e01025a05840b180dd04de37d471685152081007e00d833b0eb2000c022833f003e00cc02a856500cd015614084a700a9007e19d833f008a000c3ac801b003e0bdc0368e6b04ea41bc0e081cf1e5e446402c84a7095e551487a405980b220844bd808c80db006c19d8759000601149298019067e04542b2804300aa019e014817080ab1c4c05c80611a0e39cc2639136808708cc2068171010238340dd8e7320621c0c73c401fa032007c253871300c1007e00f944104ea04542b29520803f0a049b983bf003e00ce73581cd211d007e08a85651a29006e19d87590006011419f82f71f7e33ac00d801f1f5e00cc7ed811d022a15940328e1d1d8e551402a8fcd095e010c7cd937300ee0eec1df922b05924b0403340339f5e33ac19f833b05ee00cc70e84c100863e6c80c937300ee0eec1df922b1f9a0b24960805b00cf32e47c64043805e0bdc02c82a9010e32e44088f8d23a60c341878e9509ae3fe200fc01b00060cec3ac8fbf008a006419f82f7003e3f6c0218033822e0444019404386761d6419f8019008a000c00d801f1fb633b46758fbf1c3a101420193df07560ec47cd88dd264e01647c6824d1d29007e3ac811d0aca387400f8fe703923c2c20284030e260e040b7401b80060cec3ac8fbf008a0bdc7a4804300363eba021c1bd1c3a00ee08e811702223f6c019ce951d8e00d428a80ab019a207c42a8edb1fe23a6c3aa401b8676)))) (q (q (ReplayFast.packedGroup 6 0x3fc49528fbe83631ebc16380111d0e45b40e78675229101961ff819f00ca0aec84c41938caa115490e8235032611aa0b1d45d02c60fd49e441af9fb6073473541a99c8a423c0999086834b02dc39a84e4834710d421980b6829310143898e408263090407f4123824604c47dd810f1f9504c60a481311f6906861fb834903d60c8c04f840f05b905be0b781212201048e7e38fb702463f5a0cec0b90ec9066e72a816f1cf1066600888810f821efc7f141958cea39f20c4cfd702e23eda0bfc17f0311062e80991c48313385470d81231c2d061e1c18166826f04dc02684d882ff05fc7dd812f1f9505fe09f81711f69036606c80b682fb05fc010845702fa125c1ef8b5716c6035c88586cf016e0924565417f82fe061c07cc3f108ae1174231842f0b36090471993ad159602c407c8b62830f008c61a8aca82ff0fc40bf4181817205843b2417d82fa05fe367845c82fb115c06b86d908b905ee000864b0caa046c08a8798828f000432a8147001d050e052814282eb53ac08f414fa57628fa081c47f20aa30448ec40ff81fe2b8c1f4800326ae2b3207fc10309ce03fc5249253003a05d4566410382062b5c19e814e8207000c56684330892139c324814f05c64eac576817b15fa158c00e8a49020609144e5809f27462c1419080f102fa09f408f872704c64754335825c82fb1e7484585cd05a602e43b0872701da1dec3e5417b80060c04566417586022bf20a7c003159a027455f4103800646d456640ff9612000c8cb8acc81cb1a7c0018001067a01140168831086a2ce44de4039886a09244df402d88921f4c323856306920fdc07f82f102062fbc23f853108f61f8c11f40178602011419e8003016e10d434f8b391569000600b803902ea00b41b991b500020e1c1278241029e127201cc00102f6000c072402d807200b40bd8003002e129457c846e805b0004016403982ea4dfc0ba800100720cf428f8517088223ba01cc00302f600040ba817d0a0a00e41e7417d800203920bac00302ea05ec60b845682f700040be837302f6005c434851d0006122421f824f08c105ee0be8373003a000424e817b0ece14720bec17b0002000c0bf873302f905fe31e840124c905f6001817f02fa1cfc0bd417f803a0dca0bdc3730006005c0bf801d02f505fe001800109b610f457c84e882fb110c22080b682f710f41de873d09cd05e6363883482ef17dc07541738e9a1e4401d8159228104de09b8fcb1fc604847dd413782e604dc0b78fb482e73f240918fb8809f185c02741198d520af2068c14102be2c1200dc1e30c96087420891e303d204640688073003500a6262802882e3131c014416f898600a20b0c5550051057e2f3802882ab13040144149897e00a20a0c5dd005104fe25d8028827b12e40144137896e00a2099c4b5005104c62598028825f12bc0144123895a00a2090c4ab0051043e25480288217133c01441078e0a00a2081c3f709fd00f601e90b481ff0fdc194405f83b6017a07bc03d0d0903d601e825880d701ac00040238046005a076c03d29b501d61508074807f192c8f1803f2021039660b852b08f213a2070c00306810376323827e81a717a401440a98aca02840548157091a08c202bc6a10e36015a066d1f91c1207c4a2e40cb83e606a401040c7805217048e286dc818b18a431282b70b6e0f42060c1c1038a39ca053c09f01421c4c014808f00e606840a0823d032900360068015014d02e637f8028806700cc05540b58e26020a055c2110a0600a2052c55b005102467358fdb03823cba046cef11fdd021e12081d48103020401440198a020064014408389fa0664014406f8dba00a2034c4770051019e3ce85df0f99016e2f8802880ab0afca094029805210d4034402980ce46d402d802900aa035c92980671c622d52036c653239a046c1bb406980ce1182030c6530bee03f202dc00103b901668fc8013002a225a027c61f0cf500a60148171009e38c4540404f805205c402c9377009d016602c802902e20fdc02d846108660cfc531405b805205c4529871307de53fa02cc9b100ab00a40b88d1e809f019c28591b516c2494c8d68a8c808b403c00b402f817610b2013c6570206066a00dc08f0281006600c8027003600bc72d40438d2654e201ec649000100ee01d8b15167d00ee3998731162100b600b8386803f00b47d240178076005c8cb8017003e0dcc021800310620a44291401786e60d540018043000200f400b801d0a560bfa01ec03b0e66011421b8003008600f41a080a304f9011601d83730006010c00085210e6601141cc801d05fd011602180030a42465c01d401f80760dcc00f800f0bf21e9a021c03b086e010c01e8003182e115c0228499009e0304291404f8202041c42e80f5045d01162bd810b04b60dca021c0ed10ba00ec3998441020e07640c3818115f6152c08f87e104be0984827403b8002000c244843306e64eac282818904da117201cc433010500ce38681230e2500be01384b31cdd009e00c801b099212c472e401b899a132c343401989ea52bc26784b921e5000e19d8003000200643ac86a28033000c1b984450002006400d826b004209041c38c170949006e00180010032006c05a801f84da524200dc00300020cec3ac87fb1bd208041b9844500320cfc17b801d281635ec070917f02aa) (q (ReplayFast.packedGroup 6 0x1f2025c0290042001404f833d0002003c00181f1019604b40d58013009605b4a758217008207fc06b845901120d4c059830881131d64001874d0016018c16083d5035101d600182c10116018e34a8be70e662d8a025c54b033900a60108005013e0cf4000800f0006194c2fb81f10196063c0318075005219249d1916508b215940468185031e342405885c1001618a43d1808920ba47b416f804b1d9e061c07382f301d10236245918723ee0b7c34787a300962324076827a80530084002809f00c600042fb81f10196000c3a687f70cfe1594684800b230e00a4741407785be1a3c13d40298052434c08590da805305c40149134801734240054075830a063c03a800080c700042fb81f1030a063c03180758c9612040a540638002018c324802a80c700049d1854b0aca067202ccaeb0e6a2b1a017c1a308b900ae0078003034601142304027805e18ba005c00b1cbe39c40908e528017002c869813d2181002e014812f21f5001e0a891e2800b008400580050142047408b81110e2600ac02c81df03ca3b0c01380070245009e00091e300061d34389800f0172009c0d28143011a291a013c00f004d016608e92bd000100ae050871301c2023c04c811d022e0444000800f239a1ebc015821b057a47e476180b901d60d6c35580a7058d00ae08e80a10e26023c0018ec30056033c0918d4b09460a8c3478e808057079408e87af022e47340508713011e003c05c91f906b60b1c013c23d15723c62002c00b0042003c002859903d6055c0ad80ea800b009c00080210bf61c4c007800b00ca0164041866f0cea0014015806319be1bcc1384063800600840058001004e17ec02c8713001e019404186750cde0014015874d0f5e01d4060402b8e26003c0328083022a038400180b900ae48c40318d111c4a1ebc015910521c204bc73d4063a3aa1fac20784130892030c19c40578d361a3c3d18062800b00042fd8713001e0194041866f0cea01040708057065601dc19281eb0f5e028c14494990172112403591d503de00140158dca81471ebc38980030e9a028c15780c1807600ac06440a381c20c941958713000653e41c180b91b9d015e00085fb0e26003c03280830cde19d4334811500820384001807d0172015c17c809080af004c05187a300ae107421386d680af015c00a80130a1e1932051d1d50fd6105422492f10e1d02463a6803b22a901660008021004e17ec38980410016000c6a580910cd219d433791f925a6002434d868f0d321e8c13b806300b2389401d80ae8123000401080270bf6002c4a5800f0042000400580270bf601940488d4b0e260004007800323f21dcc9698013023e1a3c077827701ae0a1471283e102b20892048c0210016009c00085fb0082000c33586710121025e4a58091a3f21dcc9698013023e1a6c34c80ef03fe0162032c4871a12049a013c02103e2002c00780cb025a06ac03b807900ca1ebc01340658002000c32580d70516019438983d90032389408d91cd0e9a1e4401d815902e605bc87240658002159427d805386da4af2013c00103e2003c065812d035601dc03c80710b32000c18f811f0aca1c4c01393f91c4a05a49c2838906e200f41558045808a11d2013c71300a6009c06540538e26003c001817f00a602dc11e8ab480a70c04109400b8002008400780030ca617dc07080a300c2159408e811b022a07c4065818f030a024400582ef02321894286805300ca0ce42078e3302cd02460c2818f0bee032c3898653004a3424058809123ee484c11440918bee032c0ab871302d204dc114921306b238940488097042502c62d385b90b7e031a051c02101c200042fb80d71db2028c0888117023a14bc10d82bc81473b6407080010bee194c007800303e2032c0c7815b0df61aa403085650236531c38982bd0c4a013c286805300ca0a643fb803d0f160e240638e251052024452a8097860202da048c713033208f4109830115690196199858d04161d4a030c0610001011611e81a4804f33f41144023a122391c0999088801f003c011804501c2000432a8759004e03f4032800302c215440518091124a10bc0d18d0d01f102460b08433236a4d5c95d827d039a14fc3af8e6109be39e2032c0010caa003c07e85cd004e01143ac80650046038400180210e9e1fdc9d781a302c2028c1cf845d01224aec13e80f10e4e1d7c11b917d03260b4420d80970f5e067c3c490470276455a048c74713de27b405b863f0ad207dc14f4027808a1d6400780650002009c010819d073e1d8c3938193012e1de2013c0450eb2003c07080c100ca01143ac800f225e000432a80fd0fee009c7ed80e101460e7c0d7809104ea058c8474027800219c4007804501c2009c54d93ad239a4ebc0968117016204940d794490c06423c16c836d05c903061f880b9211e0b648904065801e051a013c00124f623a408683b4801f000432a811522fa11542b18565001e08dc93d80450eb205ec08e8003034e009c09f80210346019406081cd08b903067448e610ce619d43fb80c11ce6380409085331ca901960109545230e47dc03280c10d1e1e8c0d88e731c0211940cd41b1839e07348a58f3121321fdc1c080ec827f387409f8fcd2a8a461c7f3810b1fe104fe09f812f1fe221647df41a7804238240d381b1048a38747e6813f025e) (ReplayFast.packedGroup 6 0x6e0008ec12579001e00380010236043421181ed059a04a407083b72579004e00380010026159402980aa8027000432581ff07b202ac037811b022a47c471980e10822103c2098417067211f478980130ca6031438f40078002044408b811d0132023c71980070436009420980bc802b002c00880050002008400185fb0bee005408e811b0cea19bc0708713007a009c14591cd1c66478c3a6841103ce006c03a82af0075009e010800b004d005600080210016001400a85f7008e03aa00ac021000a00440058015006e00042fd80b5007b00042fb85fb07b203aa00ac001002a192c2fd85f71a9600f40f3821d215a194201ec0010bf617dc6a590ad0799005600085fb0bee005401bc001022e07948f181768017004400280010042000c06b834907ee002c08e80a1011e00dc2fb81df03ca3b0c19181a10892006c3a68713024602e4014911f21b6043c8804037811e047408b81110002000c039821b006e14bc37d80ac806f0fdc1a480bd057a106c209945503ae50fa005c021000a0fdc00080d7002200dc0f880cb0322063401e8043108a46ac37d815b0006006463f86e90c0e03d4015800b0ade47a2021c0010aca531c704871300dd00f61fb81f1031a032c37d815b0306064407084530d520bbc9129233067100de010800507ee000406b80110bf617dca63834900021c4c07080410036020c0bf86750cde02e401b807d089247ec6c18c27025e35a201bc0e108a60d240019225006e1d340488029055500de01e805726a9006e2298d4b1ef24aca008c00500020084001809f07f2013c02180d7069200442fd94c7003600dc04182c3059e417402587f7089203b41c5836503b60f32025c00123ae01f201bc01b07f200042fd94c7013e000c08d81150cea19bc0258037008a01f2025c0010cde19d4334811b00360fe42fd94c7013e013c0c681db0306012c02882050049012e0208003000201f48eb806b00ae03dc38d8134806f0fe4a638001013e07ac01b828f051a1bec03e91d701ee1c6c38e80bc806f000c16f88c900d601f200dc0010bf6027c02783f91a9600546838d610799005600180148023001402183490002035c010809f009e0fe404980590002027c027825d26be382400180111a1201bc82e800a8023000404f83f9009e4d7c04986fb04ba006c025872700823424102833d0006000401587590c9211241e580ed019a02ec464806f006e0d94008404b9a120cf400780cd009603440a0815f047a2aa2025c759009639cc09790fc8037342419e800f000600043098759019a01bc37c82c3059e41740058607005603d402280ed0dca19b43bd801100ca08f405b873515422a8c0af801a80cb034473990d502aa4462008c01f00221f047f34063841e085411e863f01fd016604f800126be159495e91e908924c0ca55404f8bee07ea023c1db0846478a021c021000a0fe404f80010006013c2fd85f702ee0f6402180590cea1fdc04180471a960b7a02cc33d00420014000804f008605dc9b387590bf60f6404f8e8902e243aa021c0010042001402781770bf60f642fb83f9067a000c37c82c320ba010c3fb87592a0644443b2810f21d5013e1fc809f0002024c1d081fb019603ac240826102ae38cc0128413257a045405e87f7009d012e86a90c3027a3952021c0430dca484c02540438e16460c021804b85a21044935404580ae022a00dc79d0f950016001800500360112013c1770001006e00d8021000200140f3864b043a10bc9d4401b800a0f4c00080270036046c03d8e32803700840008005004e035c1fe80010cfe006c16c80ab06da1fda022c3d3005d00a600780030089009e00283d3000600ba00ad1f90ee605d2002c0010042003c0018005013e00a400a85650bf645c40f8804b025a166427d801903561b1c009807101521dba00ac0290042001404f8001001e000c0138d4b0096005406b80592a0601dc96940598b32055c0f5404b801e07c4065807901b5005604f804b01d6000c6a5833d001e540c8fc8e091e264b4c16f917b002600540f5869908b20bd46f381868097000404f8041000619d43358671012d009e0148021000a027c19e8001001e000c025806500c60224324802700ae0162045c77d0e15016600086490082003c075844900d6475c07b878923064ae4139871d28ae020c0bf811b0cd211641a6842d1be20b1c02c81db1936082462a4059858e08f41b48cbb0b3a362a013c0010c92003c04f806500820cf400186750cd6020c22c905d00b202bc075844901da1e248c18699011607ac0a9877103de15d401382f48117003c001808a80b3000433a80eb0006003c032808320ba03b43bd8059027207ac045c31f0b5a047a02cc5cd001e000c0d1846100b2022c11e80ff00d20cd2045c0030e6a02da02cc1a30f5e016411e82c7151e008e1ef802280b323bc02c408980c6003c0108029000a027c03287f700fb000c3a6800f00ea01147118fc5025e3f4a03ace83221a04bc874406380020014025833d01ae018c08d8675239a1d64001874d00ea458a031c021000200a4002809f001e0194041818b01ae018c54d87f7238605842c340638042012c0018005013e003c01480650106417416181db02a20224031810d00fa0b32031c001000a1fdc19e87591c6610bc8b1800311de018a044c4810dd6))) (q (ReplayFast.packedGroup 6 0x3c0028735016e004c3b388f901fd007e01a8735048a02da00ec0010012194c002800f000e00d409880fd0aca01a43d9401780b602e484b935d2269001e00080090ca600140d6800301fa159408e801720c641743d1817f000e47da00bc05b1fc9003600480010ca630cc06e800d0c9200140078003002e09a400cc1a308c1005e000867f00061d34002800f0002159400b80d3026202547ff401780061d347f6802922890036004939b0001002600085f5000a0034070801300120b6c16c80170032007442c81611c7a41e40db812f1ec216c4841401d800217d400680e10026002416c801705b600140d6801d003e00842d884f928ba481a010c0e105b20b6c009868d0351007e0018001275e038ca8791d90e360a5200ec0e105b20b6c009817924c606a200cc0010bea0034070801300120b6400b82cf05860b6c05c801f24c6008c70981551f45005e002800f000600042b186750cde41740228fb3048211d48574009800217d405c80050012158c33a80271fee07040db8f351efa34242d890e3025e441a004c0010bea003407080b9002600140048023211a0b5c7338017003206dc6848f6f00be000400680e10bea02e400985cd000a06b4007801d275e038c13c875102ca1e4409c8109023e01fc16b80870486429200cc0191fae053409985b11f9500660e081b71e563bfc09985b11e4d005e03f80830b62005c0db8020802f3dbc0aa8f66801b000c00085f5067a00140128081020e0fb4006802f000a06b400e8279029205949b0400d800a009400085f5067a1c4c0838081004e00340b08fd6801b00042fa833d0e2600140128081020e009c1f681ad001e09041228017080a05248468117001a029401f8a46802f00141228241067a00042fa8713004a041c1f68081004e06b400780170806423472080a5022e489c5234017800200142fa833d0e2600940408107004e01040d6801701e605742239227003252e402a8197022e020c6b08292802f001400780170069009e000811d0329009600085f5067a1c4c00281ad001e000c05c80250ac6046c33a8ff7012247342064025800217d405c8013000217d419e8713000a06b400780091fae4234120840d080a03fc00e94b9157a01a4865400980120002011cfa705b23f5a010cfbb02aa062200cc64b0e29004e1f880048017002c0028003002500560078085149d004e1f8802e802330d4002400b800a53dc0058005001e000c1f884970d5a1172005c01d0016000c00882e702f90046424800480170014a7b8727003a0014007800308ea251c1f8877b00cd001ea2e8079009100160008007000a17ec0c040098bea0582002c011000600244f98003000a4ebc05b800f007100260088013086646d4004800f000608f400589ab067a2ce420640138002035c00293af236e2842008c4370012000c0088013049202da009c0030002035c4f2914313d90046004873d0002004406b8d13136900468cc8d13141500260078003137e10cc0038005000200544e180d7134a07dc8cb89d111de271407289c1257606042fa89cd139605142b4863f0a821842003c0010012001c00240098022004c004800f1386002400ac00f000646dc4df40138012003c00889a5002627440078009000200142b18003137e10fc0fb908b0cfe194c47789cd26ae27141e9834901ca2704171831d01da272c3bd83368027003c0048011000626fc8cb89a4802300240088003016e4dfc4d5833d013a269a008c00f000608f48da803880130004002800901ae006419e80010ac6422c00a85af0026037c08680250022191c9d18003257a00b421580ed0f5e4e7c1f28021058e032401385ab0045009e9cb85bd22ae1d7c89640198002158c01280110c8e4e8c00180e107f607c40b580210031008e77b912d0a7e443a010c1a3049100661158a77277629e200ac01301aa00042b1867f004a004432393a300063d6c055901d1ea61b0c95e803308921ce41fd8015071a13ec1a487750346118411e82c700460172009c0010ac6009432393a31212047c00c832701c20fec00981f10692038400085630cfe422c311862100060082012c0010ac6086c32381170142026409540118002422c31186210c8e158c9d180030022242408f8327003203841fd801303e20d24070867f00434af47a98449071a10b416783c30451006600085631212047c193908b0c46188432393a3001e040408283310df607b422784492579004e007833d07f616b40f84011801e000400880bf01aa000c0d186470ac64e8c00c8013004204e403180b726ae0f4c1ed81f104c6290a010d3a903e5006600181a30df2003c19e935f07f604e437d81f1031a05ac00c80631495006607f85690346018c05b8a43029e1d943d2853f0b49004606a80bf001e00042b180030032005410d86472746068c0088012802b4d7c1fd91690df5004e0d18a3b156a4d5c1e981f30272018a008c019108a0a84081842908b9002e07d92bb01b1002600080050c8e158c9d180eb0002001e2b181130cfd00160008021000a00440058015000e004c0128565023a045407080eb032207b40138009009a01bc8f891f708fa1ea48d94027832207b42298d0900de47c40b39499069e0bec8fb4025800e018407540138002004c389839f000e03aa009cec10001001e0098007239a) (q (ReplayFast.packedGroup 3 0x3c0018001001a001c00a86470c9619cc3a6802b002e00c400e9117039e06ec0e28e691ee23cb404d9244802f0004001864b0031005600380090002194c002800f0006422c33c811b002a38cc217801708b611d200bc0010ca6002433c85650006001c845874d002d00560008653001219e4003908b000a006c12282410029006e00980010aca001402d80b91fc63ea416c801a803b001400791171fb2034c0984017800a004c00b400780120004329801d2116001a00ec00900da0002003c005001e007400f80210c7604c4003401f800a003c00180350045007600e80210006003c002801f004746d40be40218006) (ReplayFast.packedGroup 0 0x3c00580010022004c0019357159d00060048005035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37732 : (runProg 6 (evenMask 217) (s37732,get4 s37732 0) p37732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h32 h39 h56 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u191 := (R (R u63 (R (R (R (R Z3235 u31 31) u47 47) u55 55) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s37732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R Z7483 u55 55) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4974,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1463 u124 124),Z5802,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6760 u55 55),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z161,Z4052,(R Z7696 u64 64),Z161⟩,⟨Z957,Z5117,Z957,Z957⟩,⟨Z1750,Z6178,Z1750,Z1750⟩,⟨(R Z2487 u80 80),Z6876,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z329 72),Z4235,Z7782,(R u72 Z329 72)⟩,⟨(R (R Z1121 u24 24) u150 150),Z5280,(R (R Z1121 u24 24) u150 150),(R (R Z1121 u24 24) u150 150)⟩,⟨Z1869,Z6365,Z1869,Z1869⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7184 u55 55),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z539,Z4602,Z539,Z539⟩,⟨Z1349,Z5501,Z1349,Z1349⟩,⟨Z2153,Z6576,Z2153,Z2153⟩,⟨(R u60 Z2959 60),(R (R Z7394 u55 55) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,(R Z7518 u55 55),(R u65 Z31 65)⟩,⟨Z722,Z5015,Z722,Z722⟩,⟨(R u93 Z1493 93),Z5998,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z6791 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4096 u106 106),Z7718,(R u72 Z185 72)⟩,⟨Z989,(R Z5158 u106 106),Z989,Z989⟩,⟨(R Z1814 u103 103),Z6224,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z6986,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z4296,(R Z7804 u55 55),Z406⟩,⟨(R (R (R (R Z1172 u24 24) u31 31) u55 55) u151 151),(R Z5345 u106 106),(R (R (R (R Z1172 u24 24) u31 31) u55 55) u151 151),(R (R (R (R Z1172 u24 24) u31 31) u55 55) u151 151)⟩,⟨Z1956,Z6412,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7247 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,Z4703,Z559,Z559⟩,⟨Z1374,Z5546,Z1374,Z1374⟩,⟨(R (R Z2211 u47 47) u171 171),(R Z6613 u55 55),(R (R Z2211 u47 47) u171 171),(R (R Z2211 u47 47) u171 171)⟩,⟨(R u60 Z3009 60),(R (R Z7422 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z7539,(R u65 Z64 65)⟩,⟨(R u32 Z783 32),Z5060,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u29 Z1509 29),Z6046,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z256,Z4134,Z7736,Z256⟩,⟨(R u88 Z1021 88),Z5202,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1831,Z6286,Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z7054,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,Z4431,Z7824,Z475⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R Z5397 u106 106),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨(R u39 Z1990 39),(R Z6448 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2778,(R Z7298 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z576,Z4923,Z576,Z576⟩,⟨Z1404,(R Z5610 u106 106),Z1404,Z1404⟩,⟨Z2236,Z6654,Z2236,Z2236⟩,⟨(R u60 Z3062 60),(R Z7450 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R (R Z7563 u55 55) u64 64),(R u1 Z101 1)⟩,⟨Z904,Z5090,Z904,Z904⟩,⟨(R (R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64) u160 160),Z6113,(R (R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64) u160 160)⟩,⟨(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z6852 u55 55),(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩⟩,⟨⟨(R u72 Z287 72),Z4172,Z7757,(R u72 Z287 72)⟩,⟨Z1042,Z5238,Z1042,Z1042⟩,⟨Z1853,(R Z6326 u80 80),Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z7093,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z507 u106 106),Z4555,(R Z7844 u55 55),(R Z507 u106 106)⟩,⟨Z1321,Z5444,Z1321,Z1321⟩,⟨(R u72 Z2069 72),Z6538,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64) u184 184),Z7345,(R (R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64) u184 184)⟩⟩,⟨⟨Z601,Z4947,Z601,Z601⟩,⟨(R u60 Z1422 60),Z5667,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2253,(R Z6692 u55 55),Z2253,Z2253⟩,⟨(R (R (R Z3182 u61 61) u64 64) u190 190),(R (R Z7467 u64 64) u80 80),(R (R (R Z3182 u61 61) u64 64) u190 190),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R (R Z7487 u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z682,Z4982,Z682,Z682⟩,⟨(R u29 Z1470 29),(R Z5845 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z6770,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z165,Z4062,Z7703,Z165⟩,⟨Z967,Z5122,Z967,Z967⟩,⟨Z1761,Z6194,Z1761,Z1761⟩,⟨(R u49 Z2497 49),(R (R Z6880 u55 55) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4248,Z7788,(R Z352 u103 103)⟩,⟨Z1131,(R Z5296 u106 106),Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z6370,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,(R Z7196 u80 80),Z2670,Z2670⟩⟩,⟨⟨Z544,(R Z4651 u106 106),Z544,Z544⟩,⟨Z1353,(R Z5514 u106 106),Z1353,Z1353⟩,⟨(R Z2158 u170 170),Z6584,(R Z2158 u170 170),(R Z2158 u170 170)⟩,⟨Z2979,(R Z7403 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z7523,(R u1 Z36 1)⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z5023,(R (R (R Z748 u31 31) u47 47) u143 143),(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨(R u93 Z1497 93),Z6008,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6798,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z4102,(R Z7722 u64 64),Z194⟩,⟨Z997,(R Z5172 u106 106),Z997,Z997⟩,⟨Z1819,(R Z6236 u80 80),Z1819,Z1819⟩,⟨(R u113 Z2519 113),Z7010,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4322,Z7810,(R u1 Z421 1)⟩,⟨(R u88 Z1178 88),Z5354,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1963,Z6420,Z1963,Z1963⟩,⟨(R u56 Z2736 56),(R Z7261 u55 55),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z563,Z4906,Z563,Z563⟩,⟨Z1388,Z5557,Z1388,Z1388⟩,⟨Z2219,(R Z6628 u64 64),Z2219,Z2219⟩,⟨Z3045,(R Z7437 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,Z7543,(R u65 Z68 65)⟩,⟨(R u32 Z796 32),(R Z5066 u106 106),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u93 Z1533 93),Z6070,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z6838 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z268 u8 8),Z4150,Z7741,(R Z268 u8 8)⟩,⟨Z1025,Z5212,Z1025,Z1025⟩,⟨Z1835,(R Z6294 u80 80),Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R Z7080 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z481,Z4447,(R Z7828 u55 55),Z481⟩,⟨(R u93 Z1281 93),Z5418,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R (R u39 Z2003 39) u47 47) u55 55) u167 167),Z6508,(R (R (R (R u39 Z2003 39) u47 47) u55 55) u167 167),(R (R (R (R u39 Z2003 39) u47 47) u55 55) u167 167)⟩,⟨(R Z2782 u120 120),(R (R Z7303 u55 55) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z580,Z4928,Z580,Z580⟩,⟨Z1408,(R Z5618 u106 106),Z1408,Z1408⟩,⟨Z2240,Z6664,Z2240,Z2240⟩,⟨(R u60 Z3072 60),(R Z7454 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R Z7587 u64 64),(R u65 Z115 65)⟩,⟨Z920,Z5096,Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z6858,Z2466,Z2466⟩⟩,⟨⟨Z291,Z4202,(R Z7762 u64 64),Z291⟩,⟨(R u93 Z1070 93),Z5245,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R (R Z6333 u55 55) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R Z7133 u55 55),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4566,(R Z7848 u64 64),(R Z511 u106 106)⟩,⟨(R Z1330 u154 154),Z5452,(R Z1330 u154 154),(R Z1330 u154 154)⟩,⟨(R u45 Z2084 45),Z6546,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z7358 u55 55),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z611,Z4956,Z611,Z611⟩,⟨(R u60 (R u32 Z1426 32) 60),(R Z5688 u106 106),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨Z2257,(R (R Z6700 u55 55) u64 64),Z2257,Z2257⟩,⟨Z3202,(R Z7471 u80 80),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7493,(R u65 Z23 65)⟩,⟨(R Z694 u142 142),Z4989,(R Z694 u142 142),(R Z694 u142 142)⟩,⟨(R u93 Z1485 93),Z5978,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R u45 Z2312 45) u47 47) u61 61) u173 173),(R Z6780 u80 80),(R (R (R (R u45 Z2312 45) u47 47) u61 61) u173 173),(R (R (R (R u45 Z2312 45) u47 47) u61 61) u173 173)⟩⟩,⟨⟨(R u72 Z174 72),Z4081,Z7710,(R u72 Z174 72)⟩,⟨Z972,(R Z5131 u106 106),Z972,Z972⟩,⟨(R u39 Z1770 39),Z6208,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2507 113),(R Z6938 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4275,(R (R Z7793 u55 55) u64 64),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 Z1135 88),Z5318,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1924,Z6382,Z1924,Z1924⟩,⟨(R Z2678 u124 124),Z7206,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z548,(R Z4666 u106 106),Z548,Z548⟩,⟨Z1357,Z5522,Z1357,Z1357⟩,⟨(R Z2162 u170 170),Z6596,(R Z2162 u170 170),(R Z2162 u170 170)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7409 u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,Z7529,(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R Z5037 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z6016 u55 55),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨Z2329,Z6807,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z4115,(R Z7728 u55 55),(R u65 Z221 65)⟩,⟨Z1004,Z5181,Z1004,Z1004⟩,⟨Z1823,Z6252,Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z7020,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4347,(R Z7816 u64 64),(R u65 Z441 65)⟩,⟨(R u88 Z1182 88),(R Z5375 u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1972,Z6428,Z1972,Z1972⟩,⟨(R u56 Z2748 56),(R Z7274 u55 55),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z567,Z4911,Z567,Z567⟩,⟨Z1392,Z5575,Z1392,Z1392⟩,⟨Z2224,Z6636,Z2224,Z2224⟩,⟨(R Z3049 u124 124),(R Z7442 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3632,(R Z7548 u55 55),Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z5075,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1552 u96 96),Z6082,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2365 109),Z6842,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u72 Z275 72),Z4156,Z7748,(R u72 Z275 72)⟩,⟨Z1029,Z5217,Z1029,Z1029⟩,⟨Z1845,(R Z6306 u80 80),Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z7085,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z486,Z4462,(R Z7832 u64 64),Z486⟩,⟨(R u93 Z1299 93),Z5426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6516,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2786 u120 120),Z7311,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z584,Z4935,Z584,Z584⟩,⟨Z1412,(R Z5633 u106 106),Z1412,Z1412⟩,⟨Z2244,(R Z6672 u64 64),Z2244,Z2244⟩,⟨(R (R (R u60 Z3078 60) u64 64) u188 188),(R Z7459 u80 80),(R (R (R u60 Z3078 60) u64 64) u188 188),(R (R (R u60 Z3078 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7618,(R u65 Z125 65)⟩,⟨Z927,Z5103,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2473,Z6864,Z2473,Z2473⟩⟩,⟨⟨Z300,Z4220,Z7769,Z300⟩,⟨(R u93 Z1083 93),Z5253,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,(R Z6341 u80 80),Z1861,Z1861⟩,⟨(R u113 Z2615 113),Z7158,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z525,Z4572,Z525,Z525⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z6556 u55 55),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z7372,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4961,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 (R u32 Z1432 32) 60),Z5756,(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨(R u60 Z2262 60),(R Z6710 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3208,(R (R Z7475 u55 55) u80 80),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,Z7513,(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4996,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6786 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u72 Z178 72),Z4087,(R Z7714 u55 55),(R u72 Z178 72)⟩,⟨Z984,(R Z5150 u106 106),Z984,Z984⟩,⟨Z1789,Z6216,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4280,(R Z7799 u55 55),(R u72 Z392 72)⟩,⟨Z1146,Z5335,Z1146,Z1146⟩,⟨Z1943,(R Z6400 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7242,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,Z4676,Z555,Z555⟩,⟨Z1362,Z5527,Z1362,Z1362⟩,⟨Z2198,Z6606,Z2198,Z2198⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7417 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3471,Z7534,(R u1 Z44 1)⟩,⟨Z776,Z5049,Z776,Z776⟩,⟨(R u29 Z1505 29),(R Z6028 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z6814 u55 55),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z233 65),Z4124,(R Z7732 u64 64),(R u65 Z233 65)⟩,⟨(R u88 Z1016 88),Z5196,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1827,Z6274,Z1827,Z1827⟩,⟨(R u49 Z2528 49),(R (R Z7033 u55 55) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,Z4362,Z7820,Z459⟩,⟨Z1200,(R Z5383 u106 106),Z1200,Z1200⟩,⟨Z1976,Z6440,Z1976,Z1976⟩,⟨Z2768,(R (R Z7289 u55 55) u64 64),Z2768,Z2768⟩⟩,⟨⟨Z571,Z4916,Z571,Z571⟩,⟨Z1396,Z5592,Z1396,Z1396⟩,⟨Z2231,Z6646,Z2231,Z2231⟩,⟨(R u60 Z3055 60),(R Z7446 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7555,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5082,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6092,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6848,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z282,Z4167,(R Z7753 u64 64),Z282⟩,⟨(R u88 Z1033 88),Z5230,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1849,(R Z6316 u80 80),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z7089,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z497,Z4495,(R (R Z7839 u55 55) u64 64),Z497⟩,⟨Z1310,(R Z5436 u106 106),Z1310,Z1310⟩,⟨Z2041,Z6528,Z2041,Z2041⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7316 u55 55),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z594,Z4940,Z594,Z594⟩,⟨(R u60 Z1417 60),Z5645,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z6681,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3158,(R Z7463 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7689,(R u65 Z129 65)⟩,⟨Z933,Z5109,Z933,Z933⟩,⟨Z1729,(R Z6156 u55 55),Z1729,Z1729⟩,⟨(R Z2483 u80 80),(R Z6870 u55 55),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u39 Z319 39),Z4230,Z7776,(R u39 Z319 39)⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨Z1865,(R (R Z6348 u64 64) u80 80),Z1865,Z1865⟩,⟨Z2628,(R Z7173 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z533,(R Z4595 u106 106),Z533,Z533⟩,⟨Z1345,Z5479,Z1345,Z1345⟩,⟨Z2145,(R Z6568 u64 64),Z2145,Z2145⟩,⟨Z2942,Z7383,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4969,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1447,Z5774,Z1447,Z1447⟩,⟨Z2277,Z6748,Z2277,Z2277⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7479 u55 55) u80 80),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R (R Z7484 u55 55) u80 80),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4977,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5809,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6764 u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R Z162 u8 8),Z4054,Z7697,(R Z162 u8 8)⟩,⟨Z959,Z5118,Z959,Z959⟩,⟨Z1751,Z6182,Z1751,Z1751⟩,⟨(R u49 Z2490 49),(R Z6877 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z331 72),Z4236,(R Z7783 u55 55),(R u72 Z331 72)⟩,⟨(R u88 Z1122 88),Z5283,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1870,Z6366,Z1870,Z1870⟩,⟨(R u56 Z2647 56),(R Z7191 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z541,Z4603,Z541,Z541⟩,⟨Z1350,Z5509,Z1350,Z1350⟩,⟨Z2154,Z6578,Z2154,Z2154⟩,⟨(R u60 Z2962 60),(R Z7398 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z7520,(R u65 Z32 65)⟩,⟨Z724,Z5016,Z724,Z724⟩,⟨(R u93 Z1494 93),Z6000,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z186 72),Z4098,(R Z7719 u55 55),(R u72 Z186 72)⟩,⟨Z991,Z5159,Z991,Z991⟩,⟨Z1815,(R Z6230 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2516 113),(R Z6988 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4306,Z7806,(R u1 Z408 1)⟩,⟨(R (R (R (R Z1173 u24 24) u31 31) u55 55) u151 151),Z5347,(R (R (R (R Z1173 u24 24) u31 31) u55 55) u151 151),(R (R (R (R Z1173 u24 24) u31 31) u55 55) u151 151)⟩,⟨Z1960,Z6414,Z1960,Z1960⟩,⟨(R u113 Z2726 113),(R Z7253 u55 55),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z560,Z4704,Z560,Z560⟩,⟨Z1380,(R Z5552 u106 106),Z1380,Z1380⟩,⟨(R (R Z2212 u47 47) u171 171),(R Z6616 u55 55),(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,⟨(R u63 Z3012 63),(R Z7434 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z7540,(R u65 Z65 65)⟩,⟨(R u32 Z787 32),Z5061,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R u29 Z1510 29),Z6060,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6834,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z264,Z4138,(R Z7737 u55 55),Z264⟩,⟨(R u88 Z1022 88),Z5203,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1832,Z6288,Z1832,Z1832⟩,⟨(R u113 Z2549 113),(R Z7068 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z478,Z4432,Z7825,Z478⟩,⟨Z1254,(R Z5398 u106 106),Z1254,Z1254⟩,⟨(R (R (R (R u39 Z1998 39) u47 47) u55 55) u167 167),Z6496,(R (R (R (R u39 Z1998 39) u47 47) u55 55) u167 167),(R (R (R (R u39 Z1998 39) u47 47) u55 55) u167 167)⟩,⟨Z2779,(R Z7299 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z577,Z4924,Z577,Z577⟩,⟨Z1405,Z5611,Z1405,Z1405⟩,⟨Z2237,Z6656,Z2237,Z2237⟩,⟨(R u60 Z3066 60),(R Z7451 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,Z7582,(R u1 Z102 1)⟩,⟨Z906,Z5092,Z906,Z906⟩,⟨(R (R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64) u160 160),Z6114,(R (R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64) u160 160)⟩,⟨(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z6855 u64 64),(R (R (R Z2458 u47 47) u64 64) u176 176),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩⟩,⟨⟨(R u72 Z288 72),Z4182,(R Z7758 u64 64),(R u72 Z288 72)⟩,⟨(R u29 Z1044 29),(R Z5240 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z6328 u80 80),Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R Z7103 u55 55),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4556,(R (R Z7845 u55 55) u64 64),(R Z508 u106 106)⟩,⟨Z1322,Z5445,Z1322,Z1322⟩,⟨(R u72 Z2071 72),Z6540,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64) u184 184),(R Z7349 u55 55),(R (R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64) u184 184)⟩⟩,⟨⟨Z605,Z4952,Z605,Z605⟩,⟨(R u60 Z1423 60),Z5670,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2254 60),(R Z6696 u55 55),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3195,(R Z7468 u80 80),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R Z7488 u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z686,(R Z4984 u106 106),Z686,Z686⟩,⟨(R u29 Z1477 29),Z5855,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6772,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z166 u8 8),Z4063,Z7705,(R Z166 u8 8)⟩,⟨Z968,Z5125,Z968,Z968⟩,⟨(R Z1762 u106 106),Z6198,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2498 49),Z6887,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4254,Z7789,(R u72 Z380 72)⟩,⟨(R u88 Z1132 88),Z5301,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1906 109),Z6372,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7198 u55 55) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z545,(R Z4652 u106 106),Z545,Z545⟩,⟨Z1354,Z5515,Z1354,Z1354⟩,⟨(R Z2159 u170 170),(R Z6586 u55 55),(R Z2159 u170 170),(R Z2159 u170 170)⟩,⟨Z2990,(R Z7405 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z7524,(R u1 Z37 1)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z5024,(R (R (R Z750 u31 31) u47 47) u143 143),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨(R u93 Z1498 93),Z6010,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6800,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4103,(R Z7723 u55 55),(R u1 Z195 1)⟩,⟨Z998,(R Z5173 u106 106),Z998,Z998⟩,⟨Z1820,Z6238,Z1820,Z1820⟩,⟨(R u113 Z2521 113),(R Z7012 u55 55),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z429 u137 137),Z4331,(R Z7811 u64 64),(R Z429 u137 137)⟩,⟨(R u88 Z1179 88),Z5357,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1967,Z6422,Z1967,Z1967⟩,⟨(R u56 Z2737 56),Z7266,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z564,Z4907,Z564,Z564⟩,⟨Z1389,(R Z5566 u106 106),Z1389,Z1389⟩,⟨Z2220,Z6630,Z2220,Z2220⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7438 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7544,(R u65 Z69 65)⟩,⟨(R Z799 u8 8),Z5067,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u93 Z1534 93),Z6072,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z6839,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z269 u8 8),Z4151,Z7742,(R Z269 u8 8)⟩,⟨(R u88 Z1026 88),Z5213,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1836,(R Z6298 u80 80),Z1836,Z1836⟩,⟨(R u113 Z2553 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z482,Z4448,(R (R Z7829 u55 55) u64 64),Z482⟩,⟨(R u93 Z1286 93),Z5419,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z6510,Z2030,Z2030⟩,⟨(R Z2783 u120 120),(R Z7304 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z581,(R Z4930 u106 106),Z581,Z581⟩,⟨Z1409,Z5619,Z1409,Z1409⟩,⟨Z2241,Z6666,Z2241,Z2241⟩,⟨(R (R (R u60 Z3073 60) u64 64) u188 188),(R Z7455 u80 80),(R (R (R u60 Z3073 60) u64 64) u188 188),(R (R (R u60 Z3073 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7593 u55 55),(R u65 Z116 65)⟩,⟨Z923,Z5097,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,(R Z6859 u55 55),Z2467,Z2467⟩⟩,⟨⟨Z292,Z4215,(R (R Z7765 u55 55) u64 64),Z292⟩,⟨(R u93 Z1076 93),Z5249,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R Z6334 u55 55) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z7148 u55 55),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z4567,(R (R Z7850 u55 55) u64 64),Z512⟩,⟨Z1335,Z5464,Z1335,Z1335⟩,⟨(R u45 Z2089 45),Z6548,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2916 u61 61) u185 185),Z7360,(R (R Z2916 u61 61) u185 185),(R (R Z2916 u61 61) u185 185)⟩⟩,⟨⟨(R Z612 u80 80),Z4957,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),Z5693,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z6704,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3205,(R Z7472 u80 80),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7494,(R u65 Z24 65)⟩,⟨(R Z695 u142 142),Z4992,(R Z695 u142 142),(R Z695 u142 142)⟩,⟨(R u93 Z1486 93),Z5980,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R Z6782 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z175,Z4083,(R Z7711 u64 64),Z175⟩,⟨Z979,Z5132,Z979,Z979⟩,⟨(R u39 Z1771 39),Z6210,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2508 113),(R Z6941 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4276,(R Z7796 u64 64),(R u72 Z386 72)⟩,⟨(R u88 Z1136 88),Z5322,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1936,(R Z6386 u55 55),Z1936,Z1936⟩,⟨(R (R Z2679 u120 120) u124 124),Z7207,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z550,(R Z4667 u106 106),Z550,Z550⟩,⟨Z1358,Z5523,Z1358,Z1358⟩,⟨Z2189,(R Z6598 u64 64),Z2189,Z2189⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7410 u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,Z7531,(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R Z5040 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z6020,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 Z2330 45),Z6809,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z4116,(R (R Z7729 u55 55) u64 64),(R u65 Z226 65)⟩,⟨Z1005,Z5185,Z1005,Z1005⟩,⟨Z1824,Z6260,Z1824,Z1824⟩,⟨(R u49 Z2525 49),(R Z7021 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R Z7817 u64 64),(R u65 Z446 65)⟩,⟨(R u88 Z1183 88),Z5376,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1973,Z6430,Z1973,Z1973⟩,⟨(R u56 Z2749 56),(R Z7279 u55 55),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z568,Z4912,Z568,Z568⟩,⟨Z1393,Z5579,Z1393,Z1393⟩,⟨Z2225,(R Z6637 u55 55),Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7443 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7549,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z5078,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z6084,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6843,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4162 u106 106),Z7749,(R u72 Z276 72)⟩,⟨Z1030,Z5220,Z1030,Z1030⟩,⟨Z1846,(R Z6310 u80 80),Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z7086,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z4464,Z7835,Z488⟩,⟨Z1304,Z5429,Z1304,Z1304⟩,⟨(R u39 Z2035 39),(R Z6518 u55 55),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7312,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z585,Z4937,Z585,Z585⟩,⟨Z1413,(R Z5636 u106 106),Z1413,Z1413⟩,⟨(R u60 Z2245 60),(R Z6674 u55 55),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7460 u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7622 u64 64),(R u65 Z126 65)⟩,⟨Z930,Z5105,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,(R Z6865 u55 55),Z2475,Z2475⟩⟩,⟨⟨Z314,(R Z4226 u106 106),Z7770,Z314⟩,⟨(R u93 Z1088 93),Z5268,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1862,(R Z6342 u80 80),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z7164,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z528,Z4583,Z528,Z528⟩,⟨Z1342,Z5471,Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6560,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R Z7373 u55 55),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4964,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1433 60),(R Z5768 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2264,(R Z6712 u64 64),Z2264,Z2264⟩,⟨Z3209,(R Z7476 u80 80),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,Z7514,(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4997,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z6787 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z180 72),Z4088,Z7715,(R u72 Z180 72)⟩,⟨Z985,Z5151,Z985,Z985⟩,⟨Z1800,(R Z6218 u55 55),Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6950,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4286 u106 106),Z7801,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1148,Z5340,Z1148,Z1148⟩,⟨(R Z1945 u166 166),Z6406,(R Z1945 u166 166),(R Z1945 u166 166)⟩,⟨(R u113 Z2713 113),(R Z7244 u55 55),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,Z4687,Z556,Z556⟩,⟨Z1368,Z5542,Z1368,Z1368⟩,⟨Z2199,Z6608,Z2199,Z2199⟩,⟨(R u60 Z3003 60),(R (R Z7419 u55 55) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3472,(R Z7535 u55 55),(R u1 Z45 1)⟩,⟨Z778,Z5057,Z778,Z778⟩,⟨(R u29 Z1506 29),Z6036,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R Z6817 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z239 65),Z4126,Z7733,(R u65 Z239 65)⟩,⟨Z1017,Z5198,Z1017,Z1017⟩,⟨Z1828,(R Z6278 u55 55),Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z7034,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z469,Z4403,Z7821,Z469⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5384,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u39 Z1978 39),Z6442,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2769,(R Z7291 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z572,Z4919,Z572,Z572⟩,⟨Z1400,Z5593,Z1400,Z1400⟩,⟨Z2232,Z6648,Z2232,Z2232⟩,⟨(R u60 Z3056 60),(R Z7447 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7556 u64 64),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5083,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1618 32),Z6094,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2435,Z6849,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z284 72),Z4168,Z7754,(R u72 Z284 72)⟩,⟨(R u88 Z1034 88),Z5233,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1850,(R Z6318 u80 80),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z7090,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z499,Z4496,Z7840,Z499⟩,⟨Z1311,Z5437,Z1311,Z1311⟩,⟨(R u56 Z2042 56),(R Z6532 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7323,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z595,Z4942,Z595,Z595⟩,⟨(R u32 Z1418 32),Z5663,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2249,Z6682,Z2249,Z2249⟩,⟨(R (R (R Z3179 u61 61) u64 64) u190 190),(R (R Z7464 u55 55) u80 80),(R (R (R Z3179 u61 61) u64 64) u190 190),(R (R (R Z3179 u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7691,(R u65 Z130 65)⟩,⟨Z934,Z5110,Z934,Z934⟩,⟨Z1734,(R Z6168 u64 64),Z1734,Z1734⟩,⟨(R Z2484 u80 80),Z6872,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u39 Z320 39),Z4231,Z7777,(R u39 Z320 39)⟩,⟨(R (R Z1116 u24 24) u150 150),Z5275,(R (R Z1116 u24 24) u150 150),(R (R Z1116 u24 24) u150 150)⟩,⟨Z1866,Z6350,Z1866,Z1866⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7177,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z534,(R Z4596 u106 106),Z534,Z534⟩,⟨Z1346,(R Z5488 u106 106),Z1346,Z1346⟩,⟨Z2150,Z6570,Z2150,Z2150⟩,⟨Z2946,(R Z7384 u55 55),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4970,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1453,Z5781,Z1453,Z1453⟩,⟨Z2286,(R Z6749 u80 80),Z2286,Z2286⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z7480 u80 80),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R (R (R Z7485 u55 55) u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4979,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5838 u106 106),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z6766,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z163 u8 8),Z4056,Z7699,(R Z163 u8 8)⟩,⟨Z960,(R Z5120 u106 106),Z960,Z960⟩,⟨(R Z1759 u106 106),Z6184,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2493 49),(R Z6878 u55 55),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4246,Z7785,(R u72 Z332 72)⟩,⟨(R u88 Z1124 88),(R Z5292 u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1871,Z6368,Z1871,Z1871⟩,⟨(R u60 Z2648 60),(R Z7194 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z542,Z4604,Z542,Z542⟩,⟨Z1351,Z5511,Z1351,Z1351⟩,⟨Z2156,Z6580,Z2156,Z2156⟩,⟨Z2965,(R Z7400 u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7521 u64 64),(R u65 Z34 65)⟩,⟨Z729,Z5019,Z729,Z729⟩,⟨(R u93 Z1495 93),Z6004,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z187,Z4099,Z7720,Z187⟩,⟨Z992,Z5160,Z992,Z992⟩,⟨(R Z1817 u103 103),(R Z6232 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z6990,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4308,(R Z7807 u64 64),(R u1 Z414 1)⟩,⟨(R u88 Z1175 88),Z5350,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1961,Z6416,Z1961,Z1961⟩,⟨Z2731,(R Z7256 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z561,Z4904,Z561,Z561⟩,⟨(R (R Z1382 u31 31) u155 155),Z5553,(R (R Z1382 u31 31) u155 155),(R (R Z1382 u31 31) u155 155)⟩,⟨(R (R Z2215 u47 47) u171 171),Z6620,(R (R Z2215 u47 47) u171 171),(R (R Z2215 u47 47) u171 171)⟩,⟨(R u63 Z3018 63),(R Z7435 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7541,(R u65 Z66 65)⟩,⟨(R u32 Z789 32),Z5063,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u93 Z1531 93),Z6062,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),(R Z6835 u55 55),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z265,Z4142,Z7738,Z265⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨Z1833,(R Z6290 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z7071 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z479,(R Z4442 u106 106),(R Z7826 u64 64),Z479⟩,⟨(R u29 Z1255 29),(R Z5401 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R (R u39 Z2001 39) u47 47) u55 55) u167 167),Z6500,(R (R (R (R u39 Z2001 39) u47 47) u55 55) u167 167),(R (R (R (R u39 Z2001 39) u47 47) u55 55) u167 167)⟩,⟨Z2780,(R Z7300 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z578,Z4925,Z578,Z578⟩,⟨Z1406,Z5612,Z1406,Z1406⟩,⟨Z2238,(R Z6658 u55 55),Z2238,Z2238⟩,⟨(R u60 Z3067 60),(R (R Z7452 u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7583,(R u1 Z103 1)⟩,⟨Z907,Z5093,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6118,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2459 u47 47) u64 64) u176 176),Z6856,(R (R (R Z2459 u47 47) u64 64) u176 176),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩⟩,⟨⟨(R u72 Z289 72),Z4184,Z7760,(R u72 Z289 72)⟩,⟨(R u29 Z1050 29),Z5241,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1855,(R Z6330 u80 80),Z1855,Z1855⟩,⟨(R u113 Z2603 113),Z7122,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4563 u106 106),Z7846,(R Z509 u106 106)⟩,⟨Z1323,(R Z5447 u106 106),Z1323,Z1323⟩,⟨(R u72 Z2074 72),Z6542,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64) u184 184),(R Z7352 u64 64),(R (R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64) u184 184)⟩⟩,⟨⟨Z606,Z4953,Z606,Z606⟩,⟨(R u32 Z1424 32),Z5675,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2255,(R (R Z6697 u55 55) u64 64),Z2255,Z2255⟩,⟨Z3197,(R Z7469 u80 80),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z7490,(R u65 Z21 65)⟩,⟨Z689,Z4985,Z689,Z689⟩,⟨(R (R (R (R u29 Z1483 29) u31 31) u61 61) u157 157),(R Z5970 u80 80),(R (R (R (R u29 Z1483 29) u31 31) u61 61) u157 157),(R (R (R (R u29 Z1483 29) u31 31) u61 61) u157 157)⟩,⟨(R u45 Z2301 45),(R Z6775 u55 55),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z167 u8 8),Z4070,Z7706,(R Z167 u8 8)⟩,⟨Z970,Z5128,Z970,Z970⟩,⟨(R Z1763 u106 106),Z6202,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2505 49),(R Z6913 u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4266,(R Z7790 u64 64),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1133 88),Z5305,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1917 109),Z6374,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7200 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z546,(R Z4655 u106 106),Z546,Z546⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨(R Z2160 u170 170),(R Z6588 u55 55),(R Z2160 u170 170),(R Z2160 u170 170)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7407 u55 55) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z7525,(R u1 Z38 1)⟩,⟨Z767,Z5027,Z767,Z767⟩,⟨(R u93 Z1499 93),Z6012,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z6802 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z4104,Z7725,(R u1 Z200 1)⟩,⟨Z999,(R Z5176 u106 106),Z999,Z999⟩,⟨Z1821,Z6242,Z1821,Z1821⟩,⟨Z2522,Z7014,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z434 65),Z4332,(R Z7813 u55 55),(R u65 Z434 65)⟩,⟨(R u88 Z1180 88),Z5358,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1969,Z6424,Z1969,Z1969⟩,⟨Z2743,Z7267,Z2743,Z2743⟩⟩,⟨⟨Z565,Z4908,Z565,Z565⟩,⟨Z1390,(R Z5567 u106 106),Z1390,Z1390⟩,⟨Z2222,Z6632,Z2222,Z2222⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7439 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z7545 u64 64),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5068,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z6078,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6840,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z270 u8 8),Z4152,(R Z7744 u55 55),(R Z270 u8 8)⟩,⟨(R u88 Z1027 88),(R Z5215 u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1837,(R Z6300 u80 80),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z7082,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z4451,Z7830,Z483⟩,⟨(R u93 Z1287 93),(R Z5424 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2031 39),Z6512,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2784 u120 120),(R Z7305 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z582,Z4931,Z582,Z582⟩,⟨Z1410,Z5620,Z1410,Z1410⟩,⟨Z2242,Z6668,Z2242,Z2242⟩,⟨(R (R (R u60 Z3075 60) u64 64) u188 188),(R (R Z7457 u55 55) u80 80),(R (R (R u60 Z3075 60) u64 64) u188 188),(R (R (R u60 Z3075 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7595,(R u65 Z117 65)⟩,⟨Z924,Z5100,Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6138,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2469,(R Z6862 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z293,Z4216,(R Z7767 u64 64),Z293⟩,⟨(R u93 Z1077 93),(R Z5251 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z6336 u55 55) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z7156,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z4568,(R (R Z7851 u55 55) u64 64),Z519⟩,⟨Z1336,(R Z5466 u106 106),Z1336,Z1336⟩,⟨(R u45 Z2090 45),Z6550,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2921 113),(R Z7366 u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4959 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1430 32),Z5700,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u60 Z2259 60),(R Z6706 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3206,(R (R Z7473 u64 64) u80 80),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,Z7495,(R u65 Z25 65)⟩,⟨(R Z696 u142 142),Z4993,(R Z696 u142 142),(R Z696 u142 142)⟩,⟨(R u93 Z1487 93),Z5986,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R Z6783 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z4084,Z7712,Z176⟩,⟨Z982,Z5133,Z982,Z982⟩,⟨(R u39 Z1772 39),Z6212,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2509 113),(R (R Z6942 u55 55) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4277,Z7797,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1137 88),Z5325,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1937,Z6394,Z1937,Z1937⟩,⟨(R (R Z2680 u120 120) u124 124),Z7209,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z551,(R Z4668 u106 106),Z551,Z551⟩,⟨Z1359,(R Z5525 u106 106),Z1359,Z1359⟩,⟨Z2191,(R Z6600 u64 64),Z2191,Z2191⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7412 u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7532,(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z5042,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z6024,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2331 45),Z6812,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z227 65),Z4122,Z7730,(R u65 Z227 65)⟩,⟨Z1009,Z5193,Z1009,Z1009⟩,⟨Z1825,Z6270,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z7025,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4351,Z7818,(R u65 Z447 65)⟩,⟨(R u88 Z1184 88),Z5377,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1974,Z6432,Z1974,Z1974⟩,⟨(R u56 Z2750 56),(R Z7282 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z569,(R Z4914 u106 106),Z569,Z569⟩,⟨Z1394,Z5588,Z1394,Z1394⟩,⟨Z2229,(R Z6640 u55 55),Z2229,Z2229⟩,⟨(R Z3051 u127 127),(R Z7444 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7550,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5079,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z6086 u55 55),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),(R Z6844 u55 55),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4163 u106 106),(R Z7750 u55 55),(R u72 Z277 72)⟩,⟨Z1031,Z5222,Z1031,Z1031⟩,⟨Z1847,(R Z6312 u80 80),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z7087,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z491,Z4492,(R Z7836 u64 64),Z491⟩,⟨Z1307,Z5433,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6520 u55 55),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7313,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z591 u140 140),Z4938,(R Z591 u140 140),(R Z591 u140 140)⟩,⟨(R u32 Z1414 32),Z5638,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2246,(R Z6676 u55 55),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7461 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,Z7625,(R u65 Z127 65)⟩,⟨Z931,Z5106,Z931,Z931⟩,⟨Z1712,Z6150,Z1712,Z1712⟩,⟨Z2478,(R Z6868 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u39 Z315 39),(R Z4227 u106 106),(R Z7772 u55 55),(R u39 Z315 39)⟩,⟨Z1091,(R Z5270 u106 106),Z1091,Z1091⟩,⟨Z1863,(R Z6344 u80 80),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z7165,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z530,Z4584,Z530,Z530⟩,⟨Z1343,(R Z5474 u106 106),Z1343,Z1343⟩,⟨(R Z2133 u106 106),Z6564,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2934 113),Z7377,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4966,Z618,Z618⟩,⟨Z1441,(R Z5769 u106 106),Z1441,Z1441⟩,⟨Z2273,(R Z6727 u55 55),Z2273,Z2273⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7477 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3373,Z7515,(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z5012,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z5994,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R Z6789 u55 55) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z182,(R Z4094 u106 106),Z7716,Z182⟩,⟨Z986,Z5152,Z986,Z986⟩,⟨(R Z1812 u103 103),(R Z6220 u55 55),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z6951,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4294,(R Z7802 u64 64),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1160,Z5342,Z1160,Z1160⟩,⟨(R Z1946 u166 166),Z6408,(R Z1946 u166 166),(R Z1946 u166 166)⟩,⟨(R u113 Z2714 113),Z7245,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨Z1369,(R Z5544 u106 106),Z1369,Z1369⟩,⟨Z2209,Z6610,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7420 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z7536,(R u65 Z62 65)⟩,⟨(R u32 Z780 32),Z5058,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u29 Z1507 29),(R Z6042 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6831,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z244,Z4130,Z7734,Z244⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨Z1829,(R Z6280 u55 55),Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z7039,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z471,Z4422,(R Z7822 u64 64),Z471⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5385,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u39 Z1981 39),Z6444,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2770,(R Z7292 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z573,Z4921,Z573,Z573⟩,⟨Z1401,Z5596,Z1401,Z1401⟩,⟨Z2233,(R Z6650 u64 64),Z2233,Z2233⟩,⟨(R u60 Z3060 60),(R Z7448 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,Z7559,(R u1 Z99 1)⟩,⟨Z883,Z5088,Z883,Z883⟩,⟨(R (R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64) u160 160),(R Z6100 u64 64),(R (R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64) u160 160)⟩,⟨Z2450,Z6850,Z2450,Z2450⟩⟩,⟨⟨(R u72 Z285 72),Z4170,(R Z7755 u55 55),(R u72 Z285 72)⟩,⟨Z1035,Z5235,Z1035,Z1035⟩,⟨Z1851,(R Z6320 u80 80),Z1851,Z1851⟩,⟨(R u49 Z2589 49),(R Z7091 u55 55),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z502,Z4506,(R Z7841 u64 64),Z502⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨(R u56 Z2044 56),Z6534,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7325,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z599,Z4943,Z599,Z599⟩,⟨(R u32 Z1419 32),(R Z5665 u106 106),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u60 Z2250 60),Z6684,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3180 u61 61) u64 64) u190 190),(R Z7465 u80 80),(R (R (R Z3180 u61 61) u64 64) u190 190),(R (R (R Z3180 u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨Z139,Z4050,(R Z7693 u55 55),Z139⟩,⟨Z936,Z5113,Z936,Z936⟩,⟨Z1735,Z6170,Z1735,Z1735⟩,⟨(R Z2485 u80 80),(R Z6873 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z321 u8 8),Z4232,(R Z7778 u55 55),(R Z321 u8 8)⟩,⟨(R (R Z1117 u24 24) u150 150),(R Z5278 u106 106),(R (R Z1117 u24 24) u150 150),(R (R Z1117 u24 24) u150 150)⟩,⟨Z1867,Z6358,Z1867,Z1867⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7181,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z536,Z4599,Z536,Z536⟩,⟨Z1347,(R Z5489 u106 106),Z1347,Z1347⟩,⟨Z2151,Z6572,Z2151,Z2151⟩,⟨(R u60 Z2947 60),(R Z7387 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4972 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5797 u106 106),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6753,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z7481 u80 80),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R Z7486 u80 80),(R u1 Z18 1)⟩,⟨Z671,Z4981,Z671,Z671⟩,⟨(R u29 Z1469 29),(R Z5841 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6768,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R Z164 u8 8),Z4058,(R Z7701 u55 55),(R Z164 u8 8)⟩,⟨Z962,Z5121,Z962,Z962⟩,⟨(R Z1760 u106 106),Z6192,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2494 49),(R Z6879 u55 55),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4247,(R Z7786 u64 64),(R u72 Z334 72)⟩,⟨(R u88 Z1125 88),(R Z5293 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6369,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2664,(R Z7195 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z543,Z4614,Z543,Z543⟩,⟨Z1352,Z5512,Z1352,Z1352⟩,⟨(R Z2157 u170 170),Z6582,(R Z2157 u170 170),(R Z2157 u170 170)⟩,⟨Z2971,(R Z7402 u80 80),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z7522,Z35⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R Z5022 u106 106),(R (R (R Z747 u31 31) u47 47) u143 143),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨(R u93 Z1496 93),Z6006,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6795,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z191,Z4100,Z7721,Z191⟩,⟨Z993,Z5163,Z993,Z993⟩,⟨Z1818,(R Z6234 u80 80),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z7000 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4318,Z7809,(R u1 Z415 1)⟩,⟨(R u88 Z1177 88),Z5353,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨Z2734,Z7259,Z2734,Z2734⟩⟩,⟨⟨Z562,Z4905,Z562,Z562⟩,⟨(R (R Z1383 u31 31) u155 155),Z5554,(R (R Z1383 u31 31) u155 155),(R (R Z1383 u31 31) u155 155)⟩,⟨Z2217,Z6624,Z2217,Z2217⟩,⟨Z3041,(R Z7436 u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R Z7542 u55 55),(R u65 Z67 65)⟩,⟨(R u32 Z793 32),Z5064,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u93 Z1532 93),Z6064,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),Z6837,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z267,Z4149,(R Z7740 u64 64),Z267⟩,⟨Z1024,Z5210,Z1024,Z1024⟩,⟨Z1834,(R Z6292 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R (R Z7078 u55 55) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z480,(R Z4444 u106 106),(R Z7827 u55 55),Z480⟩,⟨(R u29 Z1260 29),Z5410,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R (R (R u39 Z2002 39) u47 47) u55 55) u167 167),Z6504,(R (R (R (R u39 Z2002 39) u47 47) u55 55) u167 167),(R (R (R (R u39 Z2002 39) u47 47) u55 55) u167 167)⟩,⟨(R Z2781 u120 120),(R Z7301 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z579,Z4927,Z579,Z579⟩,⟨Z1407,Z5615,Z1407,Z1407⟩,⟨Z2239,(R Z6660 u55 55),Z2239,Z2239⟩,⟨(R u60 Z3068 60),(R Z7453 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7584 u55 55),(R u1 Z104 1)⟩,⟨Z908,(R Z5095 u106 106),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6130,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2460 u47 47) u64 64) u176 176),Z6857,(R (R (R Z2460 u47 47) u64 64) u176 176),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z290,Z4190,Z7761,Z290⟩,⟨(R u29 Z1051 29),Z5242,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,(R Z6332 u80 80),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z7124 u55 55),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4564 u106 106),(R Z7847 u64 64),(R Z510 u106 106)⟩,⟨Z1327,Z5449,Z1327,Z1327⟩,⟨(R (R Z2077 u103 103) u120 120),Z6544,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2893,Z7356,Z2893,Z2893⟩⟩,⟨⟨Z607,Z4954,Z607,Z607⟩,⟨(R u32 Z1425 32),Z5678,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u60 Z2256 60),(R (R Z6698 u55 55) u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3198,(R (R Z7470 u55 55) u80 80),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7492,(R u65 Z22 65)⟩,⟨(R Z692 u142 142),Z4986,(R Z692 u142 142),(R Z692 u142 142)⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R Z6779 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u72 Z172 72),Z4074,(R Z7708 u55 55),(R u72 Z172 72)⟩,⟨Z971,Z5129,Z971,Z971⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z6936 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4274,(R Z7792 u55 55),(R u72 Z383 72)⟩,⟨(R u88 Z1134 88),Z5317,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1920 u103 103),Z6378,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u120 120),(R (R Z7201 u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z547,(R Z4656 u106 106),Z547,Z547⟩,⟨Z1356,Z5519,Z1356,Z1356⟩,⟨(R Z2161 u170 170),Z6592,(R Z2161 u170 170),(R Z2161 u170 170)⟩,⟨(R Z2994 u124 124),(R Z7408 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R Z7527 u55 55),(R u1 Z39 1)⟩,⟨Z770,(R Z5036 u106 106),Z770,Z770⟩,⟨Z1500,(R Z6014 u55 55),Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R Z6805 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z206 1),Z4114,(R Z7726 u64 64),(R u1 Z206 1)⟩,⟨Z1003,Z5178,Z1003,Z1003⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u49 Z2523 49),(R Z7018 u55 55),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4334,(R (R Z7814 u55 55) u64 64),(R u65 Z440 65)⟩,⟨(R u88 Z1181 88),Z5373,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1971,Z6426,Z1971,Z1971⟩,⟨(R u56 Z2746 56),(R Z7268 u55 55),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z566,Z4909,Z566,Z566⟩,⟨Z1391,(R Z5570 u106 106),Z1391,Z1391⟩,⟨Z2223,Z6634,Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7440 u55 55) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7546,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5071,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z6080,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6841,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z273 u8 8),Z4154,(R Z7747 u64 64),(R Z273 u8 8)⟩,⟨(R u88 Z1028 88),Z5216,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1838,(R Z6305 u80 80),Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z7084,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z485,Z4452,(R Z7831 u64 64),Z485⟩,⟨(R u93 Z1292 93),Z5425,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2032 39),Z6514,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2785,Z7310,Z2785,Z2785⟩⟩,⟨⟨Z583,Z4932,Z583,Z583⟩,⟨Z1411,Z5623,Z1411,Z1411⟩,⟨Z2243,(R Z6670 u64 64),Z2243,Z2243⟩,⟨(R (R (R u60 Z3077 60) u64 64) u188 188),(R Z7458 u80 80),(R (R (R u60 Z3077 60) u64 64) u188 188),(R (R (R u60 Z3077 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7608 u55 55),(R u65 Z118 65)⟩,⟨Z926,Z5102,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6140,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2472,Z6863,Z2472,Z2472⟩⟩,⟨⟨Z298,Z4218,(R Z7768 u64 64),Z298⟩,⟨(R u93 Z1082 93),Z5252,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R Z6338 u80 80),Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R Z7157 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z522,Z4571,(R Z7852 u64 64),Z522⟩,⟨Z1337,Z5467,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z6552,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z7371,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z615,Z4960,Z615,Z615⟩,⟨(R u60 (R u32 Z1431 32) 60),Z5755,(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,⟨(R u60 Z2261 60),(R Z6708 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3207,(R Z7474 u80 80),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R Z7500 u64 64),(R u65 Z26 65)⟩,⟨Z714,(R Z4995 u106 106),Z714,Z714⟩,⟨(R u93 Z1488 93),Z5988,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z6784 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z177,Z4086,Z7713,Z177⟩,⟨Z983,Z5148,Z983,Z983⟩,⟨(R u39 Z1782 39),Z6214,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2510 113),(R Z6944 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4278,Z7798,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1140,Z5330,Z1140,Z1140⟩,⟨Z1940,(R Z6398 u64 64),Z1940,Z1940⟩,⟨Z2681,Z7241,Z2681,Z2681⟩⟩,⟨⟨Z554,Z4675,Z554,Z554⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨Z2197,Z6604,Z2197,Z2197⟩,⟨Z2999,(R Z7415 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3469,Z7533,(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z5045,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z6026 u64 64),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u45 Z2332 45),Z6813,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z232 65),Z4123,(R Z7731 u64 64),(R u65 Z232 65)⟩,⟨(R Z1013 u148 148),Z5195,(R Z1013 u148 148),(R Z1013 u148 148)⟩,⟨Z1826,Z6272,Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z7029,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z455,Z4352,(R Z7819 u55 55),Z455⟩,⟨Z1193,Z5380,Z1193,Z1193⟩,⟨Z1975,(R Z6436 u55 55),Z1975,Z1975⟩,⟨Z2754,Z7285,Z2754,Z2754⟩⟩,⟨⟨Z570,Z4915,Z570,Z570⟩,⟨Z1395,Z5589,Z1395,Z1395⟩,⟨Z2230,Z6644,Z2230,Z2230⟩,⟨(R u60 Z3054 60),(R Z7445 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R Z7553 u55 55),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5081 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z6088 u55 55),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R Z6847 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,(R Z4164 u106 106),Z7752,Z281⟩,⟨(R u88 Z1032 88),(R Z5228 u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1848,(R Z6314 u80 80),Z1848,Z1848⟩,⟨Z2575,Z7088,Z2575,Z2575⟩⟩,⟨⟨Z496,Z4494,(R Z7838 u55 55),Z496⟩,⟨Z1309,Z5434,Z1309,Z1309⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6524,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7314,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z593,Z4939,Z593,Z593⟩,⟨Z1416,Z5641,Z1416,Z1416⟩,⟨Z2247,Z6680,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7462 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R Z7629 u55 55) u64 64),(R u65 Z128 65)⟩,⟨Z932,(R Z5108 u106 106),Z932,Z932⟩,⟨Z1723,(R Z6154 u55 55),Z1723,Z1723⟩,⟨Z2482,Z6869,Z2482,Z2482⟩⟩,⟨⟨(R u39 Z316 39),(R Z4228 u106 106),(R Z7775 u64 64),(R u39 Z316 39)⟩,⟨Z1095,Z5271,Z1095,Z1095⟩,⟨Z1864,(R (R Z6346 u64 64) u80 80),Z1864,Z1864⟩,⟨Z2626,(R Z7168 u55 55),Z2626,Z2626⟩⟩,⟨⟨Z531,(R Z4593 u106 106),Z531,Z531⟩,⟨Z1344,Z5476,Z1344,Z1344⟩,⟨Z2138,(R Z6566 u64 64),Z2138,Z2138⟩,⟨(R u113 Z2939 113),(R Z7379 u55 55),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4967,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,(R Z5772 u106 106),Z1442,Z1442⟩,⟨Z2275,(R Z6744 u55 55),Z2275,Z2275⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R Z7478 u64 64) u80 80),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3375,Z7516,(R u65 Z30 65)⟩,⟨(R Z721 u80 80),(R Z5014 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),Z5996,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R Z6790 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4095 u106 106),(R Z7717 u64 64),(R u72 Z184 72)⟩,⟨Z988,Z5155,Z988,Z988⟩,⟨(R Z1813 u103 103),Z6222,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z6953,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4295,Z7803,(R (R u72 Z401 72) u80 80)⟩,⟨(R (R (R (R Z1170 u24 24) u31 31) u55 55) u151 151),Z5343,(R (R (R (R Z1170 u24 24) u31 31) u55 55) u151 151),(R (R (R (R Z1170 u24 24) u31 31) u55 55) u151 151)⟩,⟨Z1951,Z6410,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z7246,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z558,Z4702,Z558,Z558⟩,⟨Z1370,Z5545,Z1370,Z1370⟩,⟨(R (R Z2210 u47 47) u171 171),Z6612,(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7421 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z7537,(R u65 Z63 65)⟩,⟨Z781,Z5059,Z781,Z781⟩,⟨(R u29 Z1508 29),(R Z6044 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6832,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z247,Z4131,Z7735,Z247⟩,⟨(R u88 Z1020 88),(R Z5201 u106 106),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1830,Z6284,Z1830,Z1830⟩,⟨(R u49 Z2531 49),(R Z7049 u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z472,Z4430,(R Z7823 u55 55),Z472⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5388,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z1984 39),(R Z6446 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2777,(R Z7296 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z574,Z4922,Z574,Z574⟩,⟨Z1403,Z5608,Z1403,Z1403⟩,⟨Z2235,(R Z6652 u64 64),Z2235,Z2235⟩,⟨(R u60 Z3061 60),(R (R Z7449 u55 55) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R Z7562 u55 55),(R u1 Z100 1)⟩,⟨Z894,Z5089,Z894,Z894⟩,⟨(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z6102,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160)⟩,⟨Z2453,Z6851,Z2453,Z2453⟩⟩,⟨⟨(R u72 Z286 72),Z4171,Z7756,(R u72 Z286 72)⟩,⟨Z1039,Z5237,Z1039,Z1039⟩,⟨Z1852,(R Z6322 u80 80),Z1852,Z1852⟩,⟨(R u49 Z2590 49),Z7092,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z506,Z4507,(R Z7842 u64 64),Z506⟩,⟨Z1316,Z5441,Z1316,Z1316⟩,⟨Z2067,Z6536,Z2067,Z2067⟩,⟨(R u56 Z2852 56),(R Z7328 u55 55),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z600,Z4946,Z600,Z600⟩,⟨(R u60 (R u32 Z1420 32) 60),Z5666,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨(R u60 Z2252 60),(R Z6688 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3181 u61 61) u64 64) u190 190),(R Z7466 u80 80),(R (R (R Z3181 u61 61) u64 64) u190 190),(R (R (R Z3181 u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨Z141,Z4051,Z7695,Z141⟩,⟨Z941,Z5115,Z941,Z941⟩,⟨Z1736,(R Z6174 u80 80),Z1736,Z1736⟩,⟨(R Z2486 u80 80),Z6875,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u72 Z328 72),Z4234,(R Z7781 u64 64),(R u72 Z328 72)⟩,⟨(R (R Z1119 u24 24) u150 150),Z5279,(R (R Z1119 u24 24) u150 150),(R (R Z1119 u24 24) u150 150)⟩,⟨Z1868,Z6362,Z1868,Z1868⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7182,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z537,Z4600,Z537,Z537⟩,⟨Z1348,(R Z5492 u106 106),Z1348,Z1348⟩,⟨Z2152,Z6574,Z2152,Z2152⟩,⟨(R u60 Z2958 60),Z7390,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4973,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5800 u106 106),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R Z2290 u106 106),Z6757,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7482 u64 64) u80 80),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37732 ok37732)
