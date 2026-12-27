import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s26379 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 105562780467216) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125906229436549) (lf 139652204838996) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 90169080578056) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718443) (lf 127551939608624) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 7084324429206577840156) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1130511268139532302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1089988771796639890) (lf 127552744914956) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 135256306680024)) (node (node (lf 10035389073414974177288) (lf 105563719991326) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564861) (lf 16846323828) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 108861718052886) (lf 2056413) (lf 2056413)) (lf 3506479)) (node (node (lf 7895918115861830975622) (lf 116559910174766) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125907840344261) (lf 891820488761327684) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 129755660517446) (lf 7315693605) (lf 7315693605)) (lf 3211639))) (node (node (node (lf 10000343173) (lf 6420178589958019465240) (lf 10000343173) (lf 10000343173)) (node (lf 7046750245) (lf 1130504670667014152) (lf 7046750245) (lf 7046750245)) (node (lf 130306155323533) (lf 747672308155727880) (lf 130306155323533) (lf 130306155323533)) (node (lf 15973810384) (lf 891820486949388356) (lf 15973810384) (lf 15973810384))) (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189365777) (lf 1130494775867523092) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406036) (lf 9529851918) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678910)) (node (node (lf 12013707411) (lf 95669054717996) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 137999849750566) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1044953870872936470) (lf 14832803997) (lf 14832803997)) (lf 3342661)) (node (node (lf 119307280507029) (lf 7527172400960118521908) (lf 119307280507029) (lf 119307280507029)) (node (lf 117661167575174) (lf 1130531063107223622) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047274535) (lf 15972958318) (lf 7047274535) (lf 7047274535)) (lf 6641512492847125954576))) (node (node (node (lf 10134560903) (lf 7084360455804573614104) (lf 10134560903) (lf 10134560903)) (node (lf 7046897673) (lf 1130481581190922252) (lf 7046897673) (lf 7046897673)) (node (lf 12322920488879407054918) (lf 8560117987306438590472) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 139648446742556) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 137998776008726) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 972878684111699982) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 117108257235091) (lf 105564659515436) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592287) (lf 1130537658029604902) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 127554489745446) (lf 14967038111) (lf 14967038111)) (lf 3408215)) (node (node (lf 253979) (lf 139651399532616) (lf 253979) (lf 253979)) (node (lf 12101532526851584983048) (lf 138004280311912) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 828752499980042276) (lf 1908841) (lf 1908841)) (lf 6420178585559972954128))) (node (node (node (lf 84122371432583) (lf 112160387203096) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307651596) (lf 1062934733606715404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724066449) (lf 1044953869933412360) (lf 114912724066449) (lf 114912724066449)) (lf 16577880279)) (node (node (lf 711647915559436422) (lf 98966650126366) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1515577) (lf 13154607172) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 127553281785876) (lf 14564384921) (lf 14564384921)) (lf 3440925)) (node (node (lf 7822230220957885309074) (lf 7896017207143898185774) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11806492703664705568816) (lf 130852286480432) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 876645) (lf 114361557975096) (lf 876645) (lf 876645)) (lf 3342691)) (node (node (lf 10551960965571011592206) (lf 112163071557696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 119311039013001) (lf 972855593964519432) (lf 119311039013001) (lf 119311039013001)) (node (lf 59930162339885) (lf 1044926381605847078) (lf 59930162339885) (lf 59930162339885)) (lf 7379481334988652527632)))) (node (node (node (node (lf 1138823) (lf 9371846788543219826704) (lf 1138823) (lf 1138823)) (node (lf 125356406513796) (lf 698134917183275016) (lf 125356406513796) (lf 125356406513796)) (node (lf 59928551661581) (lf 107761266884616) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 9076680890955053170744) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957888523) (lf 95667980976156) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971431) (lf 1130517865209397262) (lf 131403384971431) (lf 131403384971431)) (node (lf 1531287650685304900) (lf 118756651433996) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 135255501242552)) (node (node (lf 79724190736521) (lf 112160789856286) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056381) (lf 747687708499165220) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 129752439291926) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 963857191810515078) (lf 139649654702126) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1026937276964864197) (lf 118760410406980) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241477) (lf 14497218640) (lf 15638241477) (lf 15638241477)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 94568200896536) (lf 11074117765) (lf 11074117765)) (node (lf 3825524745) (lf 1130512367248523272) (lf 3825524745) (lf 3825524745)) (node (lf 8707854109071898132676) (lf 747672313524437000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986896979) (lf 936856483223175236) (lf 7986896979) (lf 7986896979))) (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477613) (lf 1130512368053829652) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 127552879132686) (lf 1761367) (lf 1761367)) (lf 70927023611969)) (node (node (lf 7748434236364146507923) (lf 7822230229749414133804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 1130511269750145062) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 108862657576996) (lf 794719) (lf 794719)) (lf 3391821)) (node (node (lf 101715094446217) (lf 116560312827956) (lf 101715094446217) (lf 101715094446217)) (node (lf 1646665) (lf 1130537660177088582) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 7305658340891777351716) (lf 6912794663) (lf 6912794663)) (lf 7822104113566684741648))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 738675560435449868) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 972885280778911752) (lf 1712209) (lf 1712209)) (lf 134706483601589)) (node (node (lf 2080497675) (lf 7084324430306089467934) (lf 2080497675) (lf 2080497675)) (node (lf 103916265447589) (lf 138003206029334) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 936826796409225230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178765)) (node (node (lf 86321931657349) (lf 7822338316140471222316) (lf 86321931657349) (lf 86321931657349)) (node (lf 8523341855) (lf 101165472088112) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818512) (lf 12348489776) (lf 193520556818512) (lf 193520556818512)) (lf 3539291)) (node (node (lf 1269899) (lf 139651667968076) (lf 1269899) (lf 1269899)) (node (lf 110514274869385) (lf 1071984265065775208) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1108004266595762212) (lf 15638257865) (lf 15638257865)) (lf 7526983229984559317008))) (node (node (node (lf 110511187370117) (lf 6346391615862070296604) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 1098963530625744908) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 118756383653896) (lf 14027399313) (lf 14027399313)) (lf 140204310421719)) (node (node (lf 783713206178758790) (lf 98966650126366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543129) (lf 13959913552) (lf 4362543129) (lf 4362543129)) (node (lf 119311307448473) (lf 7231952420594004721684) (lf 119311307448473) (lf 119311307448473)) (lf 3359007)) (node (node (lf 1237015) (lf 117659421818926) (lf 1237015) (lf 1237015)) (node (lf 12953567420) (lf 10402922544) (lf 12953567420) (lf 12953567420)) (node (lf 1892581) (lf 135252279214136) (lf 1892581) (lf 1892581)) (lf 3178861)) (node (node (lf 122606218043535) (lf 9371909865326282195008) (lf 122606218043535) (lf 122606218043535)) (node (lf 7969930299079227113608) (lf 6051198663690790535176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726093) (lf 891820483057057840) (lf 15906726093) (lf 15906726093)) (lf 9371729694952907980816)))) (node (node (node (node (lf 1089541) (lf 9371900831738748370960) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 10402988040) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912724082885) (lf 127552476479496) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960233) (lf 8560226100085774745656) (lf 16040960233) (lf 16040960233))) (node (node (lf 42334217805837) (lf 7822203199355556839452) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 1130533258372415502) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 972885281047347212) (lf 119311307530389) (lf 119311307530389)) (lf 2056435)) (node (node (lf 79724123619464) (lf 9371909846634584522782) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056383) (lf 891802896575283236) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 10067378198) (lf 1728667) (lf 1728667)) (lf 3506497)) (node (node (lf 31337759301641) (lf 139650057355316) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026937276964839556) (lf 1130533261996294212) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676901) (lf 15571026024) (lf 15906676901) (lf 15906676901)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 9371720692151699734552) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 138003205914632) (lf 3288637449) (lf 3288637449)) (node (lf 8707854107422429315212) (lf 936823494652854280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 9076734941847163109446) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835717) (lf 9371810766343270563868) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 1044920335634071572) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 7305649321597894688782) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3219847)) (node (node (lf 29139004497941) (lf 105564659515436) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559213) (lf 1130517866820010022) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 129753378816036) (lf 6376054815) (lf 6376054815)) (lf 3457359)) (node (node (lf 828746454143238280) (lf 112163071557696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729796874311) (lf 1044949473161969744) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 747687706687225892) (lf 15638257831) (lf 15638257831)) (lf 6346382602065745772560))) (node (node (node (lf 13356032135) (lf 1245208) (lf 13356032135) (lf 13356032135)) (node (lf 1053937981860438154) (lf 828747552983023628) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6510223433) (lf 7674737322161552801800) (lf 6510223433) (lf 6510223433)) (lf 134705544077493)) (node (node (lf 87420906365067) (lf 94568603549726) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025301) (lf 1130534358420930582) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 7674521155976508391444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408145)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226783) (lf 138001997414448) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 1769520) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 1279055281468424204) (lf 1835104) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 119310502125705) (lf 76974940848136) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908937) (lf 828753594659766310) (lf 1908937) (lf 1908937)) (lf 6641602564839673528336))) (node (node (node (lf 900799099506311300) (lf 7084261378811794538524) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 10403037198) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 81373255860236) (lf 5839167571) (lf 5839167571)) (lf 16577896633)) (node (node (lf 44531361898509) (lf 112160789856286) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526425) (lf 1769595) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 9076680871163843870740) (lf 15101272217) (lf 15101272217)) (lf 3490079)) (node (node (lf 87421443301523) (lf 7527136368864564609070) (lf 87421443301523) (lf 87421443301523)) (node (lf 46734412161093) (lf 1130512370469748792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 14497120324) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 999903581552459918) (lf 112163608428616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262142083443753096) (lf 972858892499451912) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 936857579513495600) (lf 15906676909) (lf 15906676909)) (lf 98965710602256)))) (node (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (node (lf 126455515504774) (lf 1130494775062216712) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510062301381) (lf 738665108900970504) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857723298000) (lf 7674737355146901635140) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 112709673787531) (lf 7084360458003596869660) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 10403086356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 82472901722126) (lf 119311307415701) (lf 119311307415701)) (lf 115457138711704186634747998)) (node (node (lf 114358941237384) (lf 7527055302971760164908) (lf 114358941237384) (lf 114358941237384)) (node (lf 1400987) (lf 1062939682415673380) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 7674674279463350894614) (lf 15101305045) (lf 15101305045)) (lf 3195205)) (node (node (lf 1261038683667218440) (lf 7896071253637961613364) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 127008023060679) (lf 1130517868967493702) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 130857453863016) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539327))) (node (node (node (lf 1543626759) (lf 7527055291976643887128) (lf 1543626759) (lf 1543626759)) (node (lf 7046733833) (lf 1071941932593037320) (lf 7046733833) (lf 7046733833)) (node (lf 5436399631) (lf 7231952413996934955016) (lf 5436399631) (lf 5436399631)) (node (lf 64329148440629) (lf 118761215492176) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7527046280383705464964) (lf 7822338307344378200092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133052988022930) (lf 16845553686) (lf 133052988022930) (lf 133052988022930)) (node (lf 119311441748167) (lf 8560036925811680657422) (lf 119311441748167) (lf 119311441748167)) (lf 3350935)) (node (node (lf 46732801187861) (lf 139649520484396) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 1130531060959739942) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 101166210285606) (lf 15101321431) (lf 15101321431)) (lf 3391829)) (node (node (lf 972878684850667656) (lf 139650862661696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120437257) (lf 1130537660848177232) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1044925280483147812) (lf 16577781959) (lf 16577781959)) (lf 7084252365015470014480))) (node (node (node (lf 40133852274697) (lf 9371810764144247308312) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 936833944040112140) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388905489) (lf 891787501600555016) (lf 44535388905489) (lf 44535388905489)) (lf 69826975162455)) (node (node (lf 96217938927759) (lf 7084333437505344225310) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 1269808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 107762072190996) (lf 119311441764505) (lf 119311441764505)) (lf 3375385)) (node (node (lf 117110136348821) (lf 139649520484396) (lf 117110136348821) (lf 117110136348821)) (node (lf 70922862534705) (lf 16846094384) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709958095064) (lf 16509747248) (lf 123709958095064) (lf 123709958095064)) (lf 3539297)) (node (node (lf 990895282651873428) (lf 109964048269376) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 114912455598217) (lf 78074452492296) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 8560118003799113007142) (lf 16040943819) (lf 16040943819)) (lf 94567664025616))) (node (node (node (lf 1006739467) (lf 9371657643955939688476) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 137998239137806) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 9395634188) (lf 14295916691) (lf 14295916691)) (lf 16443580633)) (node (node (lf 26939175837705) (lf 7379562407478526738462) (lf 26939175837705) (lf 26939175837705)) (node (lf 499739) (lf 15838961772) (lf 499739) (lf 499739)) (node (lf 12765696389844098957338) (lf 90170020102166) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3391789)) (node (node (lf 118207768879239) (lf 7822320302841473335342) (lf 118207768879239) (lf 118207768879239)) (node (lf 11953940561512800755716) (lf 1130531062167699512) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315726437) (lf 13154385988) (lf 7315726437) (lf 7315726437)) (lf 3228021)) (node (node (lf 10773348927599370608644) (lf 116561923440716) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13758980235) (lf 7305586267904576503816) (lf 13758980235) (lf 13758980235)) (node (lf 8523735147) (lf 114357799878704) (lf 8523735147) (lf 8523735147)) (lf 1179664))))) (node (node (node (node (node (lf 1106053) (lf 9371810759746200797200) (lf 1106053) (lf 1106053)) (node (lf 98967590576260) (lf 139652339056726) (lf 98967590576260) (lf 98967590576260)) (node (lf 59928820162629) (lf 91268592222216) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 7305793459875714990136) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 7527046286976412385308) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 891797947900542990) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 129751768203276) (lf 1744981) (lf 1744981)) (lf 135256306679992)) (node (node (lf 10035389090457605750796) (lf 9371810767442782191646) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1548467) (lf 16846340214) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 114359276273686) (lf 1810587) (lf 1810587)) (lf 3522863)) (node (node (lf 963857191877664914) (lf 9371900848231422787630) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 125908377215173) (lf 1130512371275055172) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 130855172161606) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (node (lf 3825606695) (lf 882790748243132424) (lf 3825606695) (lf 3825606695)) (node (lf 130306960629957) (lf 7231871349203642138632) (lf 130306960629957) (lf 130306960629957)) (node (lf 15839592656) (lf 972891881875308612) (lf 15839592656) (lf 15839592656))) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477615) (lf 137998641790996) (lf 4362477615) (lf 4362477615)) (node (lf 9002984002601856041108) (lf 107761669537806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443547838)) (node (node (lf 14161191059) (lf 98967589650476) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 828753601303609382) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 91270471270436) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 101715094462601) (lf 7822320306140008218676) (lf 101715094462601) (lf 101715094462601)) (node (lf 126457260597382) (lf 1130533262130511942) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986864231) (lf 135256305746036) (lf 7986864231) (lf 7986864231)) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 7379508360984463310872) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 698139315498287116) (lf 3154485291) (lf 3154485291)) (node (lf 12322848423588385046542) (lf 828737106817253384) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1675403389523623988)) (node (node (lf 25840603766799) (lf 6420241643651337650206) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 891797948437413910) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 972885281181564942) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 99516339626131) (lf 9371810775139363586092) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523358271) (lf 1107976778201088038) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 130853024677926) (lf 17114587295) (lf 17114587295)) (lf 3424599)) (node (node (lf 1286299) (lf 116561923440716) (lf 1286299) (lf 1286299)) (node (lf 12101532530700077006856) (lf 138004548747372) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1621353597059760200) (lf 972886382169604132) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 116558433779736) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 1130533258238197772) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 1062968268442927112) (lf 15101206733) (lf 15101206733)) (lf 17114783975)) (node (node (lf 783705509597364358) (lf 7084360459103108497438) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362543157) (lf 16845930564) (lf 4362543157) (lf 4362543157)) (node (lf 15101272277) (lf 129752305074196) (lf 15101272277) (lf 15101272277)) (lf 3473693)) (node (node (lf 7822230218758660702340) (lf 98967723868206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11806492703664571351088) (lf 138004682096688) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 942181) (lf 14497022008) (lf 942181) (lf 942181)) (lf 3178857)) (node (node (lf 10551960982613777399830) (lf 9371864829330008408128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035209) (lf 8559928836122088685576) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 891813885987192880) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 7527055287578597376016)))) (node (node (node (node (lf 1204359) (lf 112159850332176) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 1130481580922486792) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12249124497688531386436) (lf 108860778528776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773485231) (lf 882806690624864312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 24740957921293) (lf 7084333436405832597532) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 138003205963790) (lf 131403384971407) (lf 131403384971407)) (node (lf 1531270608053633044) (lf 76974404272140) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 134155989614776)) (node (node (lf 114908697059469) (lf 9371864810638310735902) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564851) (lf 90170355744804) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 130851950936086) (lf 1826971) (lf 1826971)) (lf 3375425)) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (node (lf 954875284611965060) (lf 138003206406212) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241445) (lf 127557308317776) (lf 15638241445) (lf 15638241445)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 7084324427007554584600) (lf 13221601413) (lf 13221601413)) (node (lf 7046897703) (lf 936833943771676680) (lf 7046897703) (lf 7046897703)) (node (lf 8117504253868195217548) (lf 828737101985349640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 1044953873959944260) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552868493) (lf 7379562406379015110684) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 936833944576983060) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 130851414065166) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 1220629) (lf 7896017206044386557996) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 891803996086911014) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 114360215797796) (lf 8523620447) (lf 8523620447)) (lf 3457357)) (node (node (lf 119307280490633) (lf 117659824472116) (lf 119307280490633) (lf 119307280490633)) (node (lf 44535120453701) (lf 1130538759688732742) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 972868789983297572) (lf 16040927463) (lf 16040927463)) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 112160387203096) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 747682759690207244) (lf 11745452171) (lf 11745452171)) (node (lf 5436448841) (lf 8560172030501967134728) (lf 5436448841) (lf 5436448841)) (lf 16443547861)) (node (node (lf 3154239499) (lf 7379472335485979164702) (lf 3154239499) (lf 3154239499)) (node (lf 103916265447573) (lf 1044920335768289302) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1044953870336065550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 99516339658901) (lf 7896125292435443646508) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953575599) (lf 138001057775664) (lf 12953575599) (lf 12953575599)) (node (lf 193522637217886) (lf 13153894448) (lf 193522637217886) (lf 193522637217886)) (lf 3318163)) (node (node (lf 1286173) (lf 1736788) (lf 1286173) (lf 1286173)) (node (lf 119311039013063) (lf 1130534363923857512) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908965) (lf 118758262702116) (lf 1908965) (lf 1908965)) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 6420178592157042720796) (lf 110511187435657) (lf 110511187435657)) (node (lf 846771849111306380) (lf 698140415144149006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 1044909888931430408) (lf 15101206673) (lf 15101206673)) (lf 140204310323415)) (node (node (lf 1187857) (lf 9371756724247253647390) (lf 1187857) (lf 1187857)) (node (lf 106115288703129) (lf 16846028880) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 7305739396888977145876) (lf 14564368537) (lf 14564368537)) (lf 3408159)) (node (node (lf 17044108140563) (lf 1425454) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953567416) (lf 882806692436803640) (lf 12953567416) (lf 12953567416)) (node (lf 1925349) (lf 12349079608) (lf 1925349) (lf 1925349)) (lf 3244397)) (node (node (lf 855771350710796430) (lf 123158187999296) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560226109437932765320) (lf 666607514862911496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 936856480001851440) (lf 15906726061) (lf 15906726061)) (lf 98965710602256)))) (node (node (node (node (lf 872488965) (lf 123154966773776) (lf 872488965) (lf 872488965)) (node (lf 11678310534) (lf 16845438984) (lf 11678310534) (lf 11678310534)) (node (lf 114912724082829) (lf 130851011411976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960209) (lf 936849886153408568) (lf 16040960209) (lf 16040960209))) (node (node (lf 81000834017446539126980612) (lf 7895990175650529263644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 1071941932995690510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 972886380558991372) (lf 117112149942421) (lf 117112149942421)) (lf 2056427)) (node (node (lf 936828446616682632) (lf 139648580960286) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466539) (lf 1130512369127571492) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 972867689532129302) (lf 2056395) (lf 2056395)) (lf 3522881)) (node (node (lf 31337759285257) (lf 7379562419573154644020) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 1071964473856475204) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 15973679214) (lf 16443547845) (lf 16443547845)) (lf 3441023))) (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (node (lf 7046832165) (lf 1044920334828765192) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898083468) (lf 118756382998536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 936857582734803014) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552966797) (lf 7527172387765978988572) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130531059751780372) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 972867688995258382) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3293443)) (node (node (lf 46731190542357) (lf 116559775957036) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559197) (lf 118758397141030) (lf 12953559197) (lf 12953559197)) (node (lf 1040479) (lf 135250937036836) (lf 1040479) (lf 1040479)) (lf 3539279)) (node (node (lf 972861642219094152) (lf 116561118134336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535120453641) (lf 1130531063778312272) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 828752495148138532) (lf 16577847527) (lf 16577847527)) (lf 6420169578360718196752))) (node (node (node (lf 7305658333200028598407) (lf 139648178307096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 882790748511567884) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 972886380290555912) (lf 5436416017) (lf 5436416017)) (lf 1103514964915290292)) (node (node (lf 96216999387275) (lf 9371720695450234617886) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 11007123492) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 90169885884436) (lf 123709622509781) (lf 123709622509781)) (lf 3457297)) (node (node (lf 117110136316053) (lf 9371900847131911159852) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325167) (lf 114359611818032) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 15570108464) (lf 123709890961617) (lf 123709890961617)) (lf 3473761)) (node (node (lf 121508719730837) (lf 2080894) (lf 121508719730837) (lf 121508719730837)) (node (lf 128106595147913) (lf 6124949611188743929864) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 118758396264486) (lf 7449976939) (lf 7449976939)) (lf 7084324422609508073488))) (node (node (node (lf 900803497552822404) (lf 7526983236581629083676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 747682759824424974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470512451469814947858) (lf 82472767504396) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577798361)) (node (node (lf 26939175854089) (lf 116558836432926) (lf 26939175854089) (lf 26939175854089)) (node (lf 105565532881048) (lf 2056408) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564270233) (lf 7674737328758622568468) (lf 14564270233) (lf 14564270233)) (lf 3522847)) (node (node (lf 118207768879251) (lf 7896071250339426730030) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 936849887965347896) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 127556503011396) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 8191210140077751713934) (lf 9371864833728054919240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 630859) (lf 8559955857719852957704) (lf 630859) (lf 630859)) (node (lf 15906480301) (lf 118760543928368) (lf 15906480301) (lf 15906480301)) (lf 9371756716550672252944)))) (node (node (node (node (lf 4630618117) (lf 7084252369413516525592) (lf 4630618117) (lf 4630618117)) (node (lf 3288653861) (lf 85221278351368) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323589) (lf 7305649318299359805448) (lf 130306155323589) (lf 130306155323589)) (node (lf 15973843176) (lf 972886384317087812) (lf 15973843176) (lf 15973843176))) (node (node (lf 95118293049483) (lf 7379508363183486566428) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 16845537300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 972859992413749262) (lf 134704470204565) (lf 134704470204565)) (lf 115457138711704186634616894)) (node (node (lf 114358941221000) (lf 7822203208151649861676) (lf 114358941221000) (lf 114358941221000)) (node (lf 2056363) (lf 1071946881670430756) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 7674728322658879438870) (lf 15101305037) (lf 15101305037)) (lf 3227973)) (node (node (lf 1261038683667202056) (lf 8265006135112823734324) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 118210990497927) (lf 118760544624710) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 135255500439656) (lf 1892455) (lf 1892455)) (lf 5756068777307456864272))) (node (node (node (lf 4764917767) (lf 95667712540696) (lf 4764917767) (lf 4764917767)) (node (lf 3825606665) (lf 1130534357481406472) (lf 3825606665) (lf 3825606665)) (node (lf 7449747471) (lf 7305739390291907379208) (lf 7449747471) (lf 7449747471)) (node (lf 64328208916533) (lf 1108013066178445416) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7527046286980976582794) (lf 112160655638556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 738675561106538518) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 118756785651726) (lf 119311441748119) (lf 119311441748119)) (lf 3449251)) (node (node (lf 83418980840614172431630340) (lf 7527136367765052981292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864795044384964764) (lf 1071947981182058534) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114603743) (lf 108862791794726) (lf 17114603743) (lf 17114603743)) (lf 3473749)) (node (node (lf 972878684850651272) (lf 112163608428616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729259970569) (lf 1107999867945271376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1071946878650023972) (lf 16577781927) (lf 16577781927)) (lf 7822122127965194256400))) (node (node (node (lf 4899086345) (lf 7527172385566955733016) (lf 4899086345) (lf 4899086345)) (node (lf 59926672416781) (lf 118757658820620) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 8560226073697495678984) (lf 53331750395921) (lf 53331750395921)) (lf 1684415537856004198)) (node (node (lf 96217938911371) (lf 7379481342685233922078) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 2056240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 108861583835156) (lf 15101272279) (lf 15101272279)) (lf 3424537)) (node (node (lf 117110136283269) (lf 98967723868206) (lf 117110136283269) (lf 117110136283269)) (node (lf 11806208975238779568176) (lf 127553751547952) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095056) (lf 1048624) (lf 123709958095056) (lf 123709958095056)) (lf 3162467)) (node (node (lf 990895282651873420) (lf 9371846814931498893376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107668906181) (lf 6124958618387998687240) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 828753599491670054) (lf 16040943787) (lf 16040943787)) (lf 9371720687753653223440))) (node (node (node (lf 5033271307) (lf 6420241642551826022428) (lf 5033271307) (lf 5033271307)) (node (lf 61026184060967) (lf 828747553117241358) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 108861046964236) (lf 16309215443) (lf 16309215443)) (lf 16443580601)) (node (node (lf 44531361882121) (lf 7527136360068471586846) (lf 44531361882121) (lf 44531361882121)) (node (lf 1007677) (lf 16846258284) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 10066722838) (lf 1827037) (lf 1827037)) (lf 3457325)) (node (node (lf 118208171532435) (lf 109962840309806) (lf 118208171532435) (lf 118208171532435)) (node (lf 11953940565910847266820) (lf 1071957876786708536) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047258181) (lf 114362497499206) (lf 7047258181) (lf 7047258181)) (lf 3277173)) (node (node (lf 99517413499013) (lf 117661435084876) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246155) (lf 7674521149379438624776) (lf 15772246155) (lf 15772246155)) (node (lf 7449960495) (lf 127557845188656) (lf 7449960495) (lf 7449960495)) (lf 7379562399781945344016))))) (node (node (node (node (node (lf 1138821) (lf 7822320286348798918672) (lf 1138821) (lf 1138821)) (node (lf 125356406571173) (lf 85221278965768) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535388872717) (lf 9127198728) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7674728341350577111096) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 94568469331996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1130512367651176462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 9396289548) (lf 46734814781461) (lf 46734814781461)) (lf 135256306548920)) (node (node (lf 10035389090457605750792) (lf 7527172388865490616350) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1548459) (lf 1269888) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 14496743446) (lf 1827027) (lf 1827027)) (lf 3326257)) (node (node (lf 963853893275631750) (lf 117659421818926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 125908377247941) (lf 936856485035114564) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 135253218738246) (lf 15906709733) (lf 15906709733)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 86871619387416) (lf 13221568645) (lf 13221568645)) (node (lf 3288653833) (lf 1130511267736879112) (lf 3288653833) (lf 3288653833)) (node (lf 121509793800333) (lf 7305658325498614562824) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 8560226106682844512324) (lf 1990771) (lf 1990771))) (node (node (lf 112709673787525) (lf 112160655638556) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719377) (lf 1130511268542185492) (lf 3288719377) (lf 3288719377)) (node (lf 9003002017000365523092) (lf 114358739402766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555359906676926)) (node (node (lf 12013723795) (lf 7084360466799689891884) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 1130504672680280102) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 11006246948) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3293511)) (node (node (lf 119307280507017) (lf 7822338320538517733428) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035945575462789254) (lf 1071965573368102982) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927751) (lf 747687701318516772) (lf 7449927751) (lf 7449927751)) (lf 7084234350616960499728))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 11745468587) (lf 10403020812) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879407054862) (lf 7305793433487435923464) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443662549)) (node (node (lf 2080514063) (lf 6641602572536254922782) (lf 2080514063) (lf 2080514063)) (node (lf 101716973740197) (lf 936833944711200790) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 972886380693209102) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 117108525670547) (lf 7527172396562072010796) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243487) (lf 1130538757541249062) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 135251071254566) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 1302683) (lf 117661435084876) (lf 1302683) (lf 1302683)) (node (lf 114912455614661) (lf 138005085618292) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 8560181053094384680996) (lf 1908967) (lf 1908967)) (lf 7084261372214724771856))) (node (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 1071941932861472780) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432081) (lf 1071975467697684488) (lf 14027432081) (lf 14027432081)) (lf 17114783959)) (node (node (lf 783713206245908618) (lf 7527082316872943042590) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737953542169) (lf 13288824902) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493337) (lf 135249863294996) (lf 123709622493337) (lf 123709622493337)) (lf 3490077)) (node (node (lf 7822230220957683957892) (lf 105564793733166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115624304824) (lf 138005084799024) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 127555697705016) (lf 942183) (lf 942183)) (lf 3211625)) (node (node (lf 10551960982613777399822) (lf 116561118134336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668906121) (lf 639585922467348488) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639370194860736556) (lf 118759604289584) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 7822203192758487072784)))) (node (node (node (node (lf 1204363) (lf 9371864802941729341456) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1130484879457419272) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 114358336749576) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773452463) (lf 7674737348549831868472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42333143965709) (lf 7379481341585722294300) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 1044920335231418382) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287650685304852) (lf 7305739392490930634764) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1040507)) (node (node (lf 114908697059465) (lf 116558836432926) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564843) (lf 828752501791981604) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 134150485868566) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 13745439023113) (lf 112162266251316) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026932878649892996) (lf 1044942876092203076) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443613413) (lf 135253889826896) (lf 16443613413) (lf 16443613413)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 7527046284777389129752) (lf 11074183301) (lf 11074183301)) (node (lf 7046750217) (lf 1130517864806744072) (lf 7046750217) (lf 7046750217)) (node (lf 8707800064226900869260) (lf 882780298319101960) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 972891882009526342) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049477) (lf 7822284264148849655836) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605713) (lf 1130517865612050452) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426781003799) (lf 135249460641806) (lf 65426781003799) (lf 65426781003799)) (lf 3187075)) (node (node (lf 29139004465171) (lf 98967589650476) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 1130512369261789222) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 14496858148) (lf 6510338079) (lf 6510338079)) (lf 3359055)) (node (node (lf 119309428007061) (lf 139650057355316) (lf 119309428007061) (lf 119309428007061)) (node (lf 57729259987013) (lf 138001997889606) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 8560036937906308562980) (lf 16577798375) (lf 16577798375)) (lf 9371630615761105649680))) (node (node (node (lf 11208417415) (lf 116558433779736) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 1130494775330652172) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 9076680864566774104072) (lf 6510223437) (lf 6510223437)) (lf 16443547829)) (node (node (lf 2080497671) (lf 7527046288075924013086) (lf 2080497671) (lf 2080497671)) (node (lf 101716973625493) (lf 1130531059885998102) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 118756786307086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293453)) (node (node (lf 117108525703317) (lf 112161729380396) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953575583) (lf 138001863180336) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088922192) (lf 13288128560) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3375457)) (node (node (lf 10478020865789331144716) (lf 1753174) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128107132035271) (lf 1130537662458789992) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 8781695104366632828964) (lf 15638241481) (lf 15638241481)) (lf 9371657637358869921808))) (node (node (node (lf 684626317392527492) (lf 6641539521041959993372) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763674276) (lf 1130485979371716622) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1008921229187940496) (lf 78074720927756) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1144050111280365782)) (node (node (lf 9346855575561) (lf 105563719991326) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526453) (lf 1769499) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 7674674278363839266836) (lf 15101272265) (lf 15101272265)) (lf 3440927)) (node (node (lf 17044108140551) (lf 139649654702126) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953551032) (lf 1130511270958104632) (lf 12953551032) (lf 12953551032)) (node (lf 1990885) (lf 108864805060676) (lf 1990885) (lf 1990885)) (lf 3309933)) (node (node (lf 999886538786652302) (lf 139650862661696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262138234951729288) (lf 7305577260705321746440) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307900154029) (lf 118760409694256) (lf 130307900154029) (lf 130307900154029)) (lf 7084360451406527102992)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (node (lf 15436464295) (lf 738675560167014408) (lf 15436464295) (lf 15436464295)) (node (lf 130305886871749) (lf 135249057988616) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927441) (lf 1044953873154637880) (lf 16040927441) (lf 16040927441))) (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 1130534357884059662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237781) (lf 972891878117212172) (lf 121510599237781) (lf 121510599237781)) (lf 2089087)) (node (node (lf 936828446616682632) (lf 95669054717996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466523) (lf 118758262923300) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 118757322522646) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 1261021641035644936) (lf 7527136372163099492404) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5839069255) (lf 1130534361507938372) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 16510550134) (lf 16443547813) (lf 16443547813)) (lf 3473791))) (node (node (node (lf 1543577607) (lf 7084333434206809341976) (lf 1543577607) (lf 1543577607)) (node (lf 3825508361) (lf 1130531058946473992) (lf 3825508361) (lf 3825508361)) (node (lf 5436432455) (lf 1044909887320358920) (lf 5436432455) (lf 5436432455)) (node (lf 9224480056519836713138) (lf 1044953874094161990) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6346382602072256233604) (lf 7822320292945868685340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 1130534358286712852) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672278) (lf 747675606690611214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3318163)) (node (node (lf 46732801155093) (lf 117659287601196) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 138003206160422) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 11006902308) (lf 778271) (lf 778271)) (lf 3195219)) (node (node (lf 972878684850667668) (lf 117660629778496) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57729259986953) (lf 1071971070926241872) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 891802890870849572) (lf 16040911047) (lf 16040911047)) (lf 6641530507245635469328))) (node (node (node (lf 1122313) (lf 7822284261949826400280) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 891797947766325260) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 8560181037701221892104) (lf 6510223377) (lf 6510223377)) (lf 2023543)) (node (node (lf 87420906365063) (lf 6641611579735509680158) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 11141341222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 9932505108) (lf 119311441764553) (lf 119311441764553)) (lf 3522833)) (node (node (lf 99516339626117) (lf 117659287601196) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325151) (lf 138002668585008) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 15838576688) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490145)) (node (node (lf 846763051944411276) (lf 7527172407557188288576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119311039013061) (lf 972854494452875272) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 1044926379994775590) (lf 16040960235) (lf 16040960235)) (lf 7527046280379342618640))) (node (node (node (lf 900803498022609030) (lf 7895918118056491204636) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763625100) (lf 1130494775464869902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 90169349013516) (lf 14430150867) (lf 14430150867)) (lf 16577798329)) (node (node (lf 44531361898505) (lf 117658348077086) (lf 44531361898505) (lf 44531361898505)) (node (lf 516157) (lf 15570526312) (lf 516157) (lf 516157)) (node (lf 8265118743802991411352) (lf 8560181044298291658772) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3326245)) (node (node (lf 87421443301511) (lf 105564793733166) (lf 87421443301511) (lf 87421443301511)) (node (lf 46734412128261) (lf 1130517868027969592) (lf 46734412128261) (lf 46734412128261)) (node (lf 133056612319460) (lf 130855037943876) (lf 133056612319460) (lf 133056612319460)) (lf 3178869)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (node (lf 876619) (lf 82472499068936) (lf 876619) (lf 876619)) (node (lf 1067481769849749676) (lf 1044943972181000240) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 105562780467216)))) (node (node (node (node (lf 4630683653) (lf 7379400274593406222360) (lf 4630683653) (lf 4630683653)) (node (lf 3825524773) (lf 137997836484616) (lf 3825524773) (lf 3825524773)) (node (lf 114912724033677) (lf 972867688592605192) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723298000) (lf 8560181070686570725444) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 112710479093899) (lf 7527082315773431414812) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719405) (lf 738675560972320788) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 90169483231246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 115457138711704186097745982)) (node (node (lf 1543675923) (lf 7895990184446622285868) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 1107975678689460260) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 8560172038198548529174) (lf 15101304989) (lf 15101304989)) (lf 3260741)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (node (lf 127008023044231) (lf 138003206422598) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 15570305128) (lf 7449944167) (lf 7449944167)) (lf 5829855753602429288464))) (node (node (node (lf 4765048839) (lf 9371729699350954491928) (lf 4765048839) (lf 4765048839)) (node (lf 7046897713) (lf 1130537656016338952) (lf 7046897713) (lf 7046897713)) (node (lf 7449698319) (lf 7674674271766769500168) (lf 7449698319) (lf 7449698319)) (node (lf 1675403390463279188) (lf 130856380268654) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7527046286980775231620) (lf 116558702215196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 747682760361295894) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 1044913185855242254) (lf 122610110881991) (lf 122610110881991)) (lf 3482023)) (node (node (lf 86321931657363) (lf 7822284272944942678060) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564735) (lf 1130534359494672422) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 114360350015526) (lf 15101321375) (lf 15101321375)) (lf 3539285)) (node (node (lf 1269787) (lf 117661166649416) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 1130538760359821392) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 90168543805476) (lf 15503777959) (lf 15503777959)) (lf 85771570872336))) (node (node (node (lf 4899151881) (lf 7822320290746845429784) (lf 4899151881) (lf 4899151881)) (node (lf 59926403915789) (lf 1044920335097200652) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 9076734907762302648328) (lf 53331750363153) (lf 53331750363153)) (lf 1684411689229664342)) (node (node (lf 96217938911367) (lf 95668115193886) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 12349300792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 114359142055956) (lf 123709622509721) (lf 123709622509721)) (lf 3375389)) (node (node (lf 6641530511650192507012) (lf 7084360467899201519662) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11806492703664705601592) (lf 138004279394352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709958062288) (lf 107764488110136) (lf 123709958062288) (lf 123709958062288)) (lf 3195235)) (node (node (lf 8117414155484147122316) (lf 7822338327135587500096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119310502109321) (lf 639585917098639368) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 8560181054193896308774) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 6641602571436743295004) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 1130504671069667342) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 114358605185036) (lf 14430134419) (lf 14430134419)) (lf 16443449529)) (node (node (lf 44533509398541) (lf 7822284265248361283614) (lf 44533509398541) (lf 44533509398541)) (node (lf 1007679) (lf 15973179502) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 101165136543766) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 118208171532423) (lf 112161863598126) (lf 118208171532423) (lf 118208171532423)) (node (lf 11953940565911115702276) (lf 1130534360702631992) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852630117) (lf 14497136710) (lf 7852630117) (lf 7852630117)) (lf 3309941)) (node (node (lf 125906229502117) (lf 139651667968076) (lf 125906229502117) (lf 125906229502117)) (node (lf 128656552321162) (lf 972859992011096072) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449927727) (lf 135254426697776) (lf 7449927727) (lf 7449927727)) (lf 7527136352371890192400))))) (node (node (node (node (node (lf 1204357) (lf 109960827043856) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 108862054031430) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162573) (lf 101164197019656) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 8560172056890246201400) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 9371720694350722990108) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 936833944174329870) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 7305658327697637818380) (lf 64327135043605) (lf 64327135043605)) (lf 1108019664322756792)) (node (node (lf 10035389090457605734408) (lf 109961766567966) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1548443) (lf 2056320) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 127553416003606) (lf 1827019) (lf 1827019)) (lf 3391803)) (node (node (lf 963857191877664902) (lf 123156980039726) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 117111747289221) (lf 1130517868833275972) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 13288603718) (lf 16443580645) (lf 16443580645)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 9371657641756916432920) (lf 10000375941) (lf 10000375941)) (node (lf 7046832167) (lf 891797947497889800) (lf 7046832167) (lf 7046832167)) (node (lf 130305886822541) (lf 972868788104249352) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 9076734940747651481668) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622097) (lf 891797948303196180) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834291348) (lf 14496677902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9408965512754617893054)) (node (node (lf 14161207443) (lf 7527082324569524437036) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 882796796832153638) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 101166076067876) (lf 6510338135) (lf 6510338135)) (lf 3457353)) (node (node (lf 119309428007063) (lf 112162266251316) (lf 119309428007063) (lf 119309428007063)) (node (lf 126458200121478) (lf 1130534361642156102) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798663) (lf 6789149506826970382372) (lf 7986798663) (lf 7986798663)) (lf 7526956208386795044880))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 16845471756) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879407022094) (lf 7674728314962298044424) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16443662517)) (node (node (lf 3154255887) (lf 94568603549726) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 1130517865746268182) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 972891878251429902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217)) (node (node (lf 117110136283283) (lf 109962706092076) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 91269868027942) (lf 8523341871) (lf 8523341871)) (node (lf 1585337444088922192) (lf 11141120038) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3391835)) (node (node (lf 1269907) (lf 1671244) (lf 1269907) (lf 1269907)) (node (lf 128106595147973) (lf 1130533264412213352) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1044953871812460580) (lf 15638257865) (lf 15638257865)) (lf 7379409277394614468624))) (node (node (node (lf 110510650499205) (lf 139648178307096) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 1130534357749841932) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 1108004264716713992) (lf 15101206729) (lf 15101206729)) (lf 16577781975)) (node (node (lf 783713206245908614) (lf 7896017198347805163550) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825639449) (lf 16845946950) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 9933160468) (lf 14564368585) (lf 14564368585)) (lf 3522845)) (node (node (lf 7822230220957885309060) (lf 116559910174766) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115624304824) (lf 135250333057072) (lf 106115624304824) (lf 106115624304824)) (node (lf 1594336947366314084) (lf 130854232637496) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3309929)) (node (node (lf 105014031999119) (lf 117660629778496) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560262142083443769540) (lf 81372987424776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639370194458083372) (lf 1044936275599491120) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 95667175669776)))) (node (node (node (node (lf 80273610948740) (lf 116557896908816) (lf 80273610948740) (lf 80273610948740)) (node (lf 1324114368627269638) (lf 1130485978969063432) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12249124497688531386380) (lf 14496628744) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144045712696983726) (lf 8560181064089500958776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 42334217707533) (lf 7527055294175667142684) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458745999) (lf 1130531059349127182) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311307530437) (lf 828739305840508940) (lf 119311307530437) (lf 119311307530437)) (lf 2089211)) (node (node (lf 114908697043081) (lf 117658348077086) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564827) (lf 882795697320525860) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 135249997512726) (lf 2056403) (lf 2056403)) (lf 3440961)) (node (node (lf 31337759301653) (lf 1474612) (lf 31337759301653) (lf 31337759301653)) (node (lf 1026937276696404100) (lf 1130531062973005892) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676933) (lf 13959692368) (lf 15906676933) (lf 15906676933)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (node (lf 3825606693) (lf 118757658787848) (lf 3825606693) (lf 3825606693)) (node (lf 8707854109071898132620) (lf 891787497708060680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 8560226107782356140102) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477585) (lf 138003206012948) (lf 4362477585) (lf 4362477585)) (node (lf 65426780905495) (lf 9530507278) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 46731190509587) (lf 9371756731943835041836) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559221) (lf 936839992360697894) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 127554355527716) (lf 778327) (lf 778327)) (lf 3408207)) (node (node (lf 119309428007049) (lf 109964048269376) (lf 119309428007049) (lf 119309428007049)) (node (lf 40136939708425) (lf 138003206504528) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 8781397866791225835556) (lf 15638257863) (lf 15638257863)) (lf 5829873768000938803216))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (node (lf 15771984011) (lf 137998104920076) (lf 15771984011) (lf 15771984011)) (node (lf 5436448785) (lf 882780302345797640) (lf 5436448785) (lf 5436448785)) (lf 16443416757)) (node (node (lf 3154370575) (lf 7822194193255813709854) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 1071941933532561430) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 82473304375316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375377)) (node (node (lf 99516071190661) (lf 9371864818334892130348) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114341567) (lf 108862053597232) (lf 17114341567) (lf 17114341567)) (node (lf 193522637217872) (lf 13959299120) (lf 193522637217872) (lf 193522637217872)) (lf 3408225)) (node (node (lf 1279055281468424212) (lf 139652339056726) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 114912455614601) (lf 1130534364192292972) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 1044925282094219300) (lf 15638241481) (lf 15638241481)) (lf 6420241635954756255760))) (node (node (node (lf 7379382255801213173892) (lf 86871887822876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 9529679886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 972855594232954892) (lf 1728595) (lf 1728595)) (lf 16577896681)) (node (node (lf 26939175854093) (lf 109961766567966) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 1769627) (lf 12416622745) (lf 12416622745)) (node (lf 123709622395033) (lf 7305793440084505690132) (lf 123709622395033) (lf 123709622395033)) (lf 3473695)) (node (node (lf 47830836387863) (lf 7379562416274619760686) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 891813891691561016) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 114362363281476) (lf 1925351) (lf 1925351)) (lf 3342701)) (node (node (lf 999903581552459926) (lf 7822338331533634011208) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262142083443769480) (lf 7674512142180183867400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676941) (lf 1044942872669356080) (lf 15906676941) (lf 15906676941)) (lf 7822230214356251344912)))) (node (node (node (node (lf 4630585349) (lf 6641530511643681980440) (lf 4630585349) (lf 4630585349)) (node (lf 15436406918) (lf 747682759421771784) (lf 15436406918) (lf 15436406918)) (node (lf 112713566560397) (lf 9127854088) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709713) (lf 1044936277210497080) (lf 15906709713) (lf 15906709713))) (node (node (lf 95117487743115) (lf 98966515908636) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 1130538755930636302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 1044953870201847820) (lf 134704738771141) (lf 134704738771141)) (lf 70927023792239)) (node (node (lf 114358941237388) (lf 7084333445201925619756) (lf 114358941237388) (lf 114358941237388)) (node (lf 2056371) (lf 1044925283906158628) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 7305739397988488773654) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178821)) (node (node (lf 1261038683667218452) (lf 7822284277342989189172) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12027736550504451858438) (lf 936857584546742342) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15369543845) (lf 1769600) (lf 15369543845) (lf 15369543845)) (lf 3506559))) (node (node (node (lf 4764803079) (lf 7379481339386699038744) (lf 4764803079) (lf 4764803079)) (node (lf 7046897701) (lf 1130533257969762312) (lf 7046897701) (lf 7046897701)) (node (lf 7449747527) (lf 74775381016584) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 118760544403526) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 109961632350236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308920467) (lf 10403102742) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248573974) (lf 972868788506902542) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326211)) (node (node (lf 29139004465157) (lf 1409068) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685058205) (lf 1044926383417786406) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 11140464678) (lf 8523603999) (lf 8523603999)) (lf 3342675)) (node (node (lf 7969822186296669536392) (lf 1572928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729796874309) (lf 1130534362313244752) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 118758262046756) (lf 16040911015) (lf 16040911015)) (lf 85771570872336))) (node (node (node (lf 1677860873) (lf 105563317338136) (lf 1677860873) (lf 1677860873)) (node (lf 26941055082509) (lf 1130512367516958732) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 9076689871766028861448) (lf 53331750395977) (lf 53331750395977)) (lf 69826975260759)) (node (node (lf 96216999387271) (lf 95668115193886) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 16845684774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 101165002326036) (lf 14564384981) (lf 14564384981)) (lf 3277077)) (node (node (lf 117108525670533) (lf 9371909854331165917228) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 14496784432) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 15972810800) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3514795)) (node (node (lf 990878240020267148) (lf 7822320312737077985344) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035269) (lf 8559919828922833928200) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 91268055433254) (lf 15906726091) (lf 15906726091)) (lf 7822194185559232315408))) (node (node (node (lf 900803498022609028) (lf 86871887822876) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 85221681004558) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 91268860657676) (lf 16309199059) (lf 16309199059)) (lf 16577667257)) (node (node (lf 44533509398543) (lf 1294366) (lf 44533509398543) (lf 44533509398543)) (node (lf 499755) (lf 16846225512) (lf 499755) (lf 499755)) (node (lf 680011) (lf 8560226080294565445652) (lf 680011) (lf 680011)) (lf 3326247)) (node (node (lf 118208171548823) (lf 7527172397661583638574) (lf 118208171548823) (lf 118208171548823)) (node (lf 11953868503918762827780) (lf 138003206307896) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1876069) (lf 135253084520516) (lf 1876069) (lf 1876069)) (lf 3195253)) (node (node (lf 3557138469) (lf 139651399532616) (lf 3557138469) (lf 3557138469)) (node (lf 15772262603) (lf 7231799291609604079624) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 118761215098928) (lf 1957999) (lf 1957999)) (lf 109960827043856)))) (node (node (node (node (lf 9463472261) (lf 85772107743256) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 828747552714588168) (lf 2617548809) (lf 2617548809)) (node (lf 121510062301325) (lf 738665114269679624) (lf 121510062301325) (lf 121510062301325)) (node (lf 15973843152) (lf 9076689904751377694788) (lf 15973843152) (lf 15973843152))) (node (node (lf 112711552835723) (lf 98966515908636) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416622125) (lf 747682760227078164) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117540287063797563540) (lf 91268994875406) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1148555360443678942)) (node (node (lf 10134659219) (lf 8264925065921484406828) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150015983770) (lf 91269867372582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 8560226081394077073430) (lf 14832804045) (lf 14832804045)) (lf 3293509)) (node (node (lf 101715094462613) (lf 9371810779537410097204) (lf 101715094462613) (lf 101715094462613)) (node (lf 126458200129735) (lf 1044943975603830854) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274567) (lf 135255903092846) (lf 7047274567) (lf 7047274567)) (lf 6420151563962208682000))) (node (node (node (lf 9597689991) (lf 98966247473176) (lf 9597689991) (lf 9597689991)) (node (lf 7046832137) (lf 1130538755527983112) (lf 7046832137) (lf 7046832137)) (node (lf 7449665551) (lf 972878683709046792) (lf 7449665551) (lf 7449665551)) (lf 1675403390463148084)) (node (node (lf 7527046286980976582788) (lf 117658213859356) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 85222217875478) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 78073915899918) (lf 122610110881943) (lf 122610110881943)) (lf 3514795)) (node (node (lf 99516071190675) (lf 7896071249239915102252) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592303) (lf 1098969578946330662) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 14496874534) (lf 17114587351) (lf 17114587351)) (lf 3359063)) (node (node (lf 237595) (lf 1638472) (lf 237595) (lf 237595)) (node (lf 12101424440460528091144) (lf 127557845606504) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 8560118002699601379364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 6346391609265000529936))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90671650296583557193433100) (lf 1130531059214909452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432137) (lf 936823497874341896) (lf 14027432137) (lf 14027432137)) (lf 17114783987)) (node (node (lf 6420178585566483398790) (lf 9371729702649489375262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 16845832248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 14496727060) (lf 14564384969) (lf 14564384969)) (lf 3391773)) (node (node (lf 7822122132367603810436) (lf 7379508373079091216430) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11806492703664705601584) (lf 138004547862576) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123709823844560) (lf 108863999754296) (lf 123709823844560) (lf 123709823844560)) (lf 3309923)) (node (node (lf 1302559) (lf 7896125303430559924288) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 7674485120582419595272) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1044953871946678310) (lf 1941613) (lf 1941613)) (lf 7084333429808762830864))) (node (node (node (lf 13624254603) (lf 94568469331996) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 882790748645785614) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 14496661516) (lf 16309182611) (lf 16309182611)) (lf 15638143161)) (node (node (lf 44533509398537) (lf 7896071241543333707806) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558540946620442) (lf 16846274670) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 107762206408726) (lf 1810635) (lf 1810635)) (lf 3457327)) (node (node (lf 711652314142883974) (lf 9371864819434403758126) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 117111747322053) (lf 1107986673805738040) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 127556637229126) (lf 7315693637) (lf 7315693637)) (lf 3162487)) (node (node (lf 125905692565637) (lf 117661971955796) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8559964864919107715080) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 14496563248) (lf 8523735087) (lf 8523735087)) (lf 7822284257551779889168))))))
set_option maxRecDepth 524288 in
private def p26379 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2359c6b300011ade35b80009e87070c7a1455789a6155a776c6911dd93b1e29a8ec68797013c1e546e583861b92094c1c7025118d634886348d3f1a3c34f46a38d1e1a8a352c68f0d4907560e181d483af070c0eb41dd838607722eec6930bb907b60e281ec83e707140f941eb838a07aa7a9c5b91ea53dd60268f32817f1a3c05f4e8780a23a1a7b9c41d07193dc60b8800e84eb0344007426f84de0c1413a4f6f825606d27b6c045074d3dae0228f698b6a0e8a212c58f08493d9e0218f658b6e085a7b1c0431d2d1bde38486f68ecf13f4263471f8ece1c7a7b0c185001a038a758c53f1d613ad62958eb49ebf01b400280e29ebb16ec10a4f078a463c1a39cc78b0e713d6e738835a9eb301447444f5780960e9a7a4c1a91e913d5637b85670e121d82248c4910a2d3d4e02784c507493d4628f84a09e9f16bc7a6c045074519062c184870c813cf612d857f08123cf27a5c1ab1e9300840394f318b1212647984f47869e0da27a2c1ab004201ba253c5af07a60e8a251c4a309fa129a7a1c52103ad3d062868507098d109601584249e7f0b2c163831e9e7b174c2f14425884e0e3220bc425082e145a79dc65f0ae91d763c4875d0acd3ce631e86b58d6a1c7a3bfc7870efd3cde00b837a9e6b1b7c3754723849a0c7a38cc7230e313cc60178f309e6716c410b4f3187b60e3a797c3551e5b150c0f74f2b8932057a392c7250ecf1d9c2e144bf8a0e10a225dc4bf0976145a3b3c74b0ecd133e76b8762899b133428284ce9d33014474c4f2989b23c9e23a84ca892f164c24b8ede9e4b169c25783969e47069402080729e43007c0848ef89e3f1a8c3074f1d800e000c0bf4f1b8006060278cc04b07450b7e332818285b70b7c18182da8aaf146429c85569d0701447414f1782ee15042654f15829a14842504f13933a061e19183251259060e0c3800b03053c467888f131a5e08d46b24f13847209046934f119822301c11b8c009e1f00a41014f0d868214b475f4f0b85ce0b8c4234f0988ce13b42ae4f07801a02743ad46fb8ee61bea782c2430509082e2cb820a9e0701f405a41f1860e0c0429e81f09e03047c0c04eff823e058a77ec5690ad6183c30e4efb80fa038a77cc07d01713bde18f8ef58c620ae2737c1c51cde145a2afc30d06d115762af84fb0ab93bce2c983910a42126c1b14ef184da09d412380b683b7070c0ed4eef80fa02da776c4770c691dde3c487769dd701f40704ee9848e003a3bdc34b06c900f601e83968ee31dc43bd4ee78b6e15d2772c12709761202391c7890d891b0e39187870d853b8e005800d01c13b8612282909dbf0f7476ec025071d3b6e2ba86910c5e145a76cc32706b93b5e3c387229dab3b5476b8d41043634ba76bc233044e348a76acd251aa6088469b4ed3808201ba768c57b076e0de2767cecf01fa03bc6524ecf98da03dc63e4ecd823e057a765c3f3081902fe2a183550d4902ee05d8005017d3afe75f854a9d93147c1bf842a9d8f07041a280cf03c93b162e8845f0c453b0e1a7868f0cbe1a8a760c54d1d7f0d7c75ec7550eae1c420f7c1c503dd3aee347834f0d49059e25a86bb0dd905860b0800702cd0db6011836b8b2a0b3c104407786da0c041b5407580ee000c03a4eb9805e0e2a358c47d0016132c26485b907451abe00086b10d5d3ace0278eb29d6f1a3c32f86a30a0a18d275ac54d0d3a1e343a647858ea21b6e3c286da9d6713142dc83a69d630d4c3534eaf8b120e22756c51f085d3aae32786869d5300bc0b146a78d1e1a9a753c031001d3a962c7842307113a8e1e386f48efb091413546b58d6a1df2549ca951526145a750c59700620e32748c74b0e3d0f2e26183cb07411bd62d783a28d731ae437a408583920212379c5b50b7a0a4a360c6f30a9a1b043ac46e99d221ba274fc5f7052d3a7635e86ee9cbb1d342a647319cba1cc274dc68f043216dc2dd86a69d3316f41d14e978b76085a74ac11f02fd1b9628e86e49d270ce40ec472d8e5a3a463c7874c9d1f055c0a2800e82a305040a8800e9d1b091414b41d98a420762745c51f093d3a262de83a69d03070c7404e878b7a08623c1c33306d11c6e23a84a48d971c6c3c186ca9cff070c73f46d78f1e1cb209dc13b0e3a1dc436b476b8f061daa742c7890e313a0e2de82168e7f1e3c39f47438dbe1d3a35ec6bd0e611be63c586f88d771aec3a14e818a4639fe19981da9c93148c72446a18d1e1a8273ec1c50392038273dc2450525393e04385df1ced0bae1758e4e9cf302bc0ed4e77848a09c273ac03f00e200140704e738d7a1b4c0814e718e1a1b7e3c586de9cdf049c0f74e6d88e212d2735c0b103f609ca734c5b51ccf013c1d14e65864e22da731c245066a0c7a730c33702960d8a72fc0cf0f8d1d6e0ed81d7066e058a073c593071d0396072800901cd1c4e36087128e071b0438146ad8d5a1d6c2b34e5d8ee61e5237fc7730dfd1bf63c786fc9cb7047c0074e59838a07c272bc475094139563858e538f1e1ba2728c7970de31d5c378478d8f1e1e32727c32f06c9393619a826c9c970d7c3c6878f0e1539260e180b30dcb0ce40ed46bf8d7e1b92723c1bf0116074408186df0f161b42722c5290a9907660e1814d03b10d8e0e181d886c30d8c17a83609c8706fc19381ce9c830704296834103c538fe2ee83190a2d) (q (ReplayFast.packedGroup 6 0x42ae58b821b166d42a61198a5ca14f071c0e4800ea14b09645244e7d88d239f2851c16f03c142861678204a13f02440e8509d8c0e0e8a84dc5e90bde15d27f8c44d012207447f8840ea133163c2c6849ca12f1a4c2ec8516a12b1484041807d0a2e0c240ed509382f605f400750918a561a340df8706820f0aac02b8106a11f149c29589e8a11b15040bb81eca11715040bb81eea11338943a1854aa10f115429490859c4a420e3a1854ca103031422a907f83ca1ba42a746d58daa1d6283ec2ab00b6041a83dc0af03b941e60f28e2f8dd2152a712c32d01160742481c52b0a5a240a62dce2518b60ebc717507787560ee461d5075810e030408b45d78bae0ff2839c471091941c61a982998cca14fc351429585320c3414a4f43829a3d0a82fc33720bd41be2c98680a0db11c439a46a58c120d4c352506b8a3a3982834c5ff0509419e05481d6a0cb0d2c1494fd385e23f4a831c049042541861a485370d39417e0a581d4a0bb16441034703850a1c0c222505b86960baa317c62f09013a7e0608e9e8de31bc4142505985da0d9a82bc59104091bc637887009fe714647f950558dfa0a12829c0a91d01103e1f9840ea0a313c42ac504f8be241362f58574a0970d0c34d5049889a151a823c339014e075409e814900c23ba4814504587e61cd27b7c1691edd025e0518097001d410e283842ea08311ac08d503f87f210bc215903d8b1e0e3a81dc3f3081540e60a984a0a06f164c1c650358b6e0852819c60906a60a4c0248296a0631e3434e502f88f204a2816c21f1ba91cf6373873ca0570bc41b25029814e0754138826b0292409e2c88208a04b0cc47a3502386624002810c4750991407e05381d4a03b11ac2ae501b8a7213742ac501987e6111280bc2f100ed3fbe08b811b04d600fc7f750158be602ac1384e9d9d3a11127fbc3511fed404e2dc839ea01b14cc1f9900ca02317fc34e500f8262073a806c69d0e621112805c2dd062609b2804c53b1ff1401e0ac8362a00b0bb403b50038a72136c2ac500186960da27ffc47109613fce29c8ff29ffb0ca40488ffb827207327fcc4e31fe93fde06c87889feb14642ac4ff389a61562399c5b104291c0e38187329fe31cac3714fef804601ca7a6c5b91e993fb62ca82049fd70ff428b4fe9814e076a7f3c4a1093a00bc3c74fe5805a080a7f1c58b04093f8628e81da9fbf013c1d04fdd8da61bba3cec79f019e1e727edc58b1fb3008c1034ecb87a63b2a72dc0471cb5048609082b89faf012c7b4437b890e0dea7eac59707aa3dca3afc0490ebd3f4e19983649fa300a410344bd8b2e12f27dec02d1f793f3e2a08e589f9b000c1034fcb809a085a7e4c02d0b2a0b4c1044fc780560e2a7e2c59700620e422edc5db04a13f0e08f82cd02c512f6018838e897312f425c85169f83126475c4fbf8b120f5c7b94f77805e3dda7b9c02b1ee50f1e2c483c69f7b162c7ddc2cd04113a8e0288ea29f73013c37a43cd8b5e0f327dbc3f70bb90f361e68f18878f0f1c1c646c38d86017a7dac04300e53ece0d28ed287cb0f940118f229f6316541044dbb9b7601c27d7c4fb09953eb62b483a29f570cd473b4fa982e604a27d3c041034601ca7d2c0431e653e8e2c582069f43165c1044f9f861a09c27cdc597040d3e4e02081a300d9129e02284a69e03052c219c3370a460d8a216c42d09fe10ca6d9c5f30c39344e08f82751e011d7e146875e892b36cc6894491892a12427c3c57b1f2536b66d68c9c9d13152c383874e9b9b09342ba4dad9f0e36b26ddc4f300d9126e24d83909b5b34a46d680431d1136d61a683689b5b36b464e4daf8c9e12726d6cf871b591b2e2bf80790036096c04986cb06f136b66958dad1b5201146d74dad9b5a3e6c6958db5008a10ec6e683a7044e16d46dd4f9d844e371a7cdc3d31a5115e62bc87249f331b7c7214f97860a076a7cac5790b853e4e38f8e3e9f231d942e14f8f8b6a0e9a7c6c3551f17150c72c4daf88760e9c2da8dae9b9b10ec1d385b51b993e260a381289c7f006c71f4f87887234aa1bdc58306f53e164de816f11dd3e0e0128f818b120e326e4c33306c536fe1a681ea9b6712bc6e44da7856604a23b0c7611b7e369c1138db293df121c4f74f7f8a3e3df624f8f7b8a1a10aa6d6cdad19393de629e81ec9b5b3b446d68d2a9eef126c0734ed1808a0e82765c0450ead2c4e1fc808496232c4458985169b6b37146d482271b6939e62da83a49c8f095415e82fe9c7f1014768462b8d1618ac3444dad887234a23c7c58f07191e2e04a800e8f1314f472c47878a3a075a3b9c50509411d863b08db9044636b23b0c22b047a36923afc5b704311d6e2de83a48eaf16bc1d24755807e0e8a3a5c1c30eb51d261968e468e8f1a4c71f4745889a3b2a0e7c1bf039d07960e081e48e2b148c73c41d1837e07420e6c1bf0399078e0e081e283c307040f0469b8d1a1a6a34cc68d0d311a76346869c8dcf1c5437346d58e2a1b52384c7570ea91ade38486b68e0b1c2438246c78e121b1a359c74b0d651b363a586cc8e571dcc39547278ee61c9a369c7730da51c1e3c5870685ff1e2c17f47298f161ca239ac78f0e691aae3c486aa80031e1c00045678ec2159a39bc75f0acd13e63a484f88e6b1d1427c47078e8e13e2239c73708e51aae39a847285ff1c1c17f40018d56) (ReplayFast.packedGroup 6 0x1b163628b2a8d9742ac28a850b0a06144437a88cd0d8b086c58845e386ee178c56c401180222ba421c8a708bc7292c10d8a4880230c641bb801115b20c3c85882930c2242aa1bbc1c9038e004c00ac023001d004e18c830f039207143ea892706ee2e5c3628bb500260a4c074843f150d004e3ea83771456249c5cb801515b21b2c3668013006e071c0e48231047634ac5b98ea71f7a3dd474b8b8515562b145dd83af0bc51abe3578a54802b071c0e480151d4e1db21bbc377124e289c362843714711b1656c80110d9a1f54493861100251abe21b8a6486ef2b643ea86cd124e004c1bb82251e662caa1bbc7d515b21b34493801300223ccc21b84390c22145418c850b061e140c28881c9038a0a4c85c412f886e2e4a044c23b16dd004e28a81c70386140c0e481c514ba28cc5d88b9f00261b2c1d9803712521c6412b8b171d4e10ac1f58b8d11660224007802d156204bc362805f031606343b7412f9d0a1abc09783768e3329745198bb1173e1b2c49480370766004c28a81c70386140c0e48231162e3a9c21583eb171a22cc4a2800f005a07ec55889a1026204e402f871906ed24a60e381c9080a2e34753837c924f1b3457a85d10de924662c283150a2217542ba867b0cea18d2466cb2f164e2c24202825712891f5636681f915e91dbe78e8aca8edb004c00b8a528ed308c411d8b0c8e0b2e6c1d78b88802b00540098a48872f3b5c2548396812302443e746cd95b208fc50846cb81fe03e452c4397806e0e5a361c1c7038600b40af46b98baa3b9a312c2211615178e792818d0d8512160e381c509860602217c1fb04d5101e2c783d50587106c1c641bd837a2d3a158c69713e509de2b785f483f3185c00841bd96a610e453b401180222b62049c0fd080a1f52008caf900222bba03dc07901de024a008c307063209c4853801100f628440de802515c2140c28a802508620084011825b081209dc54e81f9155603f43ea8067128a086c1d58a9f154e16dc84e821883f31024281851508620f847b48945154e0eb40fc8ab084ef09dc1f08f69128a0ac457283ad15e909de15880250046008413b81c3110642ac3af82c3105a04c409989270c9e2522161c0651d9e1f52158c0250046008433c82778386220c1838503062a144416e84a5124e04e44a441bd94120094011802114c229241198a5d037a19e452d41bd9486292452983070a060c542888a6905ba1294161407b948a00448538307063209c403d8277056206f411f8a8d21620a341128b36837b08fc0de8b8d00620df61188b16837b03e41d781bc85630ac411f8b9e856303e428a85030b6a0e8c1d483c508620ac473e825b14fe102423487d4856303e40de8b1884ef01ec13b8407047e2ec213bc5150a0610bc07c825b00aa0c1c18c827102361f520fcc5030a2a10c413b894c80f701ec02a8a1704b6429c183831904e214540e385030a220724753802d0b1610c411d81f9214212941128b27153e2cfc2048487129109de30a90ac83f30894591407b80f600420dec4090d9501ee2d5821680230c1c18c82710a2a142c1878503062a14443a381f9052609dc118823f047606f40088b1b179201ec5bd41bd862a14445248a5d14a201ee2c585b11d2e178a008c5030a2a429c28585110e8e0c6418781f9052609dc118823f04760ac4218829700220c1c13880f9090a2bd403d8409215a0f345c0407b8b62096c3ea807b1d062e0203dc25b038a23340e18883037a15fc79e876d0ede1b34748870506fa0de403d83a90746281a242c485171a15fc79e8409075e16963b68e9106f112162d2825b0ba616c42428b0d16d6162c2bf8f3d0aea1da431286ac890b16c418a85111eea3a5c242858b0bc715d48508634890b142c1c9851109a22c3c55d8b1d081212bc4a542b1862a14440188b1705622c3213bc319061e07e414985030a1614542888747214e0c5435c827706de178c119822f1466287c158c5b10b123a5c2ba867b0c6909de35c8a0904b62814183831904e2429c18781f9052e2bf40088515037a070c28181c9038a10c4511857f1e7a10243b6876f110623343668e910e0a0df4070807b818209dc0758093056201ec1a083270a6a079437586df0e0e12140e746b98632429c18781f9052e2bf435c8067021a187437a8ae9086e2b9235cc1c9038a0c6418781f901c20a5a161c487058624a22f1c5e30062009450a45e39446008c58741f9a14a07e456945818a5a41e20fcc1f9214a285c1188233043216c451941f9948a140c28a90a7004a10c4183831904e2429457e8a61004a07e45878409123209ec85a8b0883f30094119821b03f210245c690b7164d07e610d85810042174c00881c31232220c2f182a50ede1f5435c8065216a07e44168131153d42e60748a92a14b429457e50b78b620862852c5030a2a07240e38ea70862429c0118307063209c48528a09044a292c10c85b1047e2972852c1c9038a096c8528409123242d407490b2a16b2464285830f043216ec35385ff129d42965118225164e08642d88b19847e2e32530cb19214a298258cc25704b62c62859d0b304fa09e459d50b38a2a142c281851114e609ec54950b18392071407450af86820d72856d0ad080e100c52950ad94b210245c24a17a15a086c1188a16a15b2c241128a14a15742ac11982271611))) (q (q (ReplayFast.packedGroup 6 0x296628f837f14b21272577c5cd0c451bc676383450de12ba629181dc95cb050c0074ae185262b3c14b4ad99b1634ac1108d3c95ab327c64e822119512b2e1b18acb03b52b3e02482169597009c05c4ac583b60d8c0138ef89587174430d4abf9d9e31e46a780f119412af62e88620957703ec63c4ab1856a0c7a525ca4b05b92aae0fe826e954f07bc72c804701c52a7e72a835a953b00ac1c84a938a860d542c281ef1cb219940238f60951b00340c24a8787e23db41f34a838086084a53fc37f085114d6062853503c929ee0fd826e94ef0b1418f4a738a860d543534a7182b20772535c0c7089e04123dac5210f6929a61248fb694a7139c5294a658e260d72530c53103c9297619c80b304e1182e3058fb694b709242ee494b866e252a52cc50d085129560a984a294a70dfc2514a5185d20d82525c31304e52926519861a948b0cdc1b14a43866a07f4122826c9473023c0834a338c06181c2ba4a2f8d96411a515c68d1d69289e0e19094944714a48404a1f865a3fc250dc0051e0d285e2938e6c881f11342074a158a62428a504c32b201d281e196909e8f3f14dc3cf437d808a0df2242c04f09090dee00e837a940b0ce47f4494b8a42401a01dc03b1e4925261a687888e2b070c38a4929866607621bbc59306ed249e0188f9a92330f7c7c1475b80a21d6a105c031041523361a6908a89cb14f42728558884b3a84212826a8f6b0d8c0ed807d1d1d1e860ab81dc8f3f0d2434d479b8a36118c2aa4769864a0ab41ad47058d5214ac2a546cb814e417a362c0a91e851b0e293854a8d6b182405f416782ce078a320c1e51fba0412312c33703b1178e298816f03c516162a183550d4513e61f984f88a2b193c81c45118a46076a285c08d03a1140e1a986090d41126e29a86a30d3e0cf42fb8e9d03c9108e3318f3a882b0d542a180bf0d46181479d43d3882a108c28b437d879e1db21bbc02f093508661ef8f4e842b010408f819d030907e60fc8215047e08b465a4215997a089465c41f997b62f741138be28127397c3f0408981121e8409987b4811304e409a879a802b106c750401195f2022400a8219012604bc008805101120054049812f0022086402481f9047e2a345cf843f08722f243098bb083f3022400a8219012604bc0088049169e29dc21f843916c2184c5a9409381262d6c11c8b0a812708fc1be4015802a2842044c611002a2844049808916c208ec5bd4089802a0ddc0978a11012600440fc80510112012421f8214811302245a7421594f608ec53b40938cea0ddc0978011002a28441e98b67047608945bf8b43012616c410a43d387a60c3c28585ab0d4e0ddc2c2812f0022000c1048015142216c40fc82cf1f7a16ac36185af0a06144433f85c9094240f436587050d2e27021e9c377025e00440018fa30b0a082418a85110a2a0b3c1e9421586320c3c0248297042914562c28377025e00440018209002a284418c830f062a14440fc8049042a0a5c2ea85750c8e18d20fcc51503f22c7a28ac22504522d221e9c635209904be014812e86ef00541bb8a1b142a00541178a1f0cfe28ba1bbc37716161da433f8b1486ef08d41188b490cfe2d5a161c02f058509a635a8640837b0674036412f8b2209a41034015825e2b54021801515b21b142f1412f802a2b741118ad8802b00540d78aee802b00540de803f008601140208abd157e29ac5618227025d06f600a81c7038a05fc55b412f9596024c21f8ace802b0054001801f0021005600a88cd214e05a42858511007e010c022812f012619d42688dad037a086c597851514e506f65a9851514ed04be8558b5b0c4a2c7a00ac8cd0b220db41048207059a09a40088043002a0ddc281851107be40f433f84a0802b09a4008803f008a0c3c18c804305220054166836d0386140c28884a5037a249c04989192166018c3d987e50f3e0f4c09749278022010c1bb41bd802200fc02281bc92330c641838fef00e92336466810f0022010c30b8376919b01d403683e107c6010c5998bbf044e2d5a3eac67f05b11dbe18c83070386072405b80bb005209b23b6c10f003e01c23aac4e707dd1c6616684a08d9b14dc0f246cb96d208945a346c396c2089459d46af9caa0d721e9c3d30a2b10ec21c8ba487a7145428585030a222a1c549843715050dde56c8af5044e2b52161c1c703863caa10cc219163e08fc59b4219844a08b45ad41f984762c8a049c5ab123100560088ad9148a03bc07c8a71007e2842009c58f004a0f6416140118026429c011801101262b62008caf503f200447b28014825f120c09986c31555024e1198ad2802b2ba400981c70392005456c8013002208641bb85150a061b2c2158319060e09ac853812f0b7a1b341e9809300ce0e8a097c5150a0610ac09743d3971a08cc587412f8d5e04bc202809300ce25141d583b7173d04be0978b8086ef1b141bb83d28d8b008c85343778d8a3a0c1bb46cda1522922362c3930d5e095c21b8b1a87a7296412b8d2a84330c6418780110b62004c10c829707a62ba4572843715f9178e569822f15b90f4e1e9875486ef145428585030a22295412b8b1080232b64008837700261b2c2f183a92156145428585030a221bd436246cb838e0724012800e8bc72b642f1831900220c1c1bb826b0026145428585030a2210ac85586cb07a6) (ReplayFast.packedGroup 6 0xa0a8a6c92720ae3c3c216514b89d605440dd476997361da28a4cf0f1fca07528a3c14d03b9451629081daa14f44dc18f40df81be429a77bc0811ded450e056814903a945061aa8299030944fe63c8c0501da32822edc0050bb544f6002800301c144ee8758f06a273008c03640df801a002c06f5137824a3bd288fc533018e447a7fdc32b1ff544d61098a83009a06c22c6c58d0ca544a6291814922512ba619c8ae8a26708b46eb47a18a420ce405687a0a263030c3204f278a823c9a897c00b02c544b60fb8d24a25700b41355129815e075a3a3d0970e8d448e3309122a24f198423d84c6a24b1984333904ea247199c84d4edb8b723b6a888c569222142ae12182a1215544861998db494bb17cc52e4f4587c23d1288fc5ff221d4476006800b01c54436332910c8c6718cc23e82b8a2371b74729910294cb0d0c532447f88fe18d288cc49f0942192c1c64cc9999237e40798c5e9703394c3c68b80a22f1b7c879511580060e42889c2e51b4a2822888c56b0c1d40ae1a6902aa21f0fcc2278444a21b135c793510b869a44261988368a20f05bc0cb4a15818a2852882c5af0ae942c615f8d48851742c4370408185160202881c3490a6943ee2c890faa20309b401490ff8b16082287ec6451dd943ee01182089657117c59550f9a196143476450f78b622b3a87ac64b0d1543ce1958139039d2e061a48b80a1e305c415c50ef8dbe073a7d0c0311f4143b601f80e2a1d7001c005806ca1d3192c2ba50df84e209b40148fb08c87141c72c44bb8976354231fc0f51809158e32185630c7d3ad686f8eb50171439e001815ea1cb3b3485650e385b200b416b50e1852e0a4c0248eeaa1bf002400180b88a6f14dc1a481e28d9b0d2436650dd870e056c74550d786a2435a86dc51f0862143425250d989e60fc286bcfb701ba01040f550d5a15a008c16a50d38a0a07ca614c22b18514346125809d1625433e2fb80c10529433636d86ec89ab135423a90cb86fe3a2a864c20105b5431e026829494cb299434e50c5866e29c40ac8fd0a15b0b54856820697c713cc5f147238d261c8a861c47509aa147c1bf849ca18342f4026829095631a4455850bf804e00a416d50bd852e3d9414850bb9822300c1108c00a1730d5459d45db8006038a040c0810bb542de7c5801f001202d25a4c523066e2d2285ac47d0a2d42ce192835ea1631b6c0cb4ae592960cdc0e185231e021c5450d8ae51489428e327852121453f468568fd105a942b616a859505b142ae1a380c70bfe14cc22783f30e05428e0ac90a2a1530b5c2c88b10968f00840af4261968e0982853c04702fd4296121825ea147135c72b50a1807e01b227bc54103e512d629786d70e7e111427b84b4a13f13cc2e8868aa0d30d1c0639068a13b0d3472c50958a3e10a235fc6bf0f2d375611b8dd486cf0d3c1b3502d8c0a1a8265cc60119713cae2878501093d36e67958c071a7208b46b24da59ce20d720b3c4710a62059a610cc211b7240b461a4c21984208b411c8da4a1030c9c83dc133039d41e601f80430521308660c8221184141361c88fc5005609aa74dc33503f63a6a823c54102fa07ca821c009042540e6283809b010940be23d86610c8e2c52808cc6b0466307a807cfcb159e07aa803c4e109993fc61d68c509fdf30a461b822718d53fa60f780471cb13f7619a8155015a07527dbc06d1f1600840ea4f9b8a0a07ba6abcd37194209fc6ab4f8b803e01b27c1cf71144208f451a4f71943a2d2c1208b5c9edb007c0374f61807e01b400280de9df700fc77d4f5f9e3a01040364f4f8902145a79dcf3b046a08a46914f3b980608746004f2b9e5608ac1148c109e5735041208c029e4b00fc7af4db19bb630a411a8db09e0f01040c24ecfa06a3d743504eb5800e06121b2c34d06c93ac614b8f6705213a7e02182169913322461980ed1975398e1a88e62948717c45214e9b815a09aa538c52114e139f600182129ce73d747438213009a133258fc54306aa2c7a736c2b3023e0b5272fc31305b9179e03a8c168bcb19543cf45618bce15842f24cbd85ee0d6a65cc5e91f6d32d649382da9953193c0a982da993b16cc3364be38ba20fba5eec5f304dd105605f860108292d6e0628b5a97b70c341394bc9864e142a5dfc5f70caa29ca5ddc53320212ed6015849e976300fc02381b294cb29943cc4ba59d0613325cfc179073613325cdc70b172f394c29a44218842186a5c9c3410a692e3627e850d08612e2627981b6970b1c341af4b81a0c23a7c3664b7f89f6410a5bdc69304920c7a5b9c33503fa193416b4b0d8ba22c325b7c1751ee12dae01f807095d302cc5744b69872a35ea5b3c35501823e2a5b0c64d05b52d6e73986ee96af05c48174b53868a07925a7c1c70566398a58dc0dd16352d260aa907a94c3030c1a28a60968f1bec3714b4383f63bba59fc62704d12cee72c807d154d2cde19a85f103fa09ca599c081154d2cbe0a18155001d2cae1bf842c964f39540f24b238a06198c3048353048a2b8258fce9b00923e2a543ce531d8d0e061c08a86963b0c4c18282d69637036c0074b19827e003a58bc1ef1cde061258ac2b50c6909a6134837a96230b5c16c802d040d2c3e15a86471d6d2c362798686961719947584b098566003a57ecd9d046e34d257cc64d0d052bd673182b50ae9)) (q (ReplayFast.packedGroup 6 0x28d2019c6930636144c348831d0a120c44280868f23f615ec1dd84c113d23b6c2ba859b0b6a1684019804b008a0e7414d8a0b143228fc51d827f12d225b410785f90cae3d522d0d1fb077613044f483a9076e16847d6ca190def089c50e45a193d20c6c28983170a1e008c8b882070b423c8c7a58129001e025c042810d16aa089c59845a196b2089c59a45679e9606bc16c44c1a3f60eec1d485950b2215a42bd8f191f5a00cc0288045143228c451b8a3d141616848fb8a3b0ba609fc2b384c1147d159e31385670dee083a8fec31b0a260c241be8073010a09c40078e15040547ee6fa8af6a20b0c6c28983170a1e04340878085001e45d40948f23178137d62c5910489831a4434785b9098127a634986911be925ce4f485ff12e53f0e0168fc2a3f30eb41bd4fd580620c6c1848fd4a3ef1a4c18d83110d1e16d47eb82910c1d3f567ea840704e14416349869122091306260866ca3eb12bc13d8968a3e7130c7ef51f18cce131a8f7d1ef07620edc5c151ef97320eb45c351ed973a0eb45c551eb9ee609c28f4c19d1dfd320634986910b2e15d263bc61518ee11ac2318c8098ef47a4235846301762f448f5846b08c602ec63c846b08c602ec1138c76a3d7119c2358463017631e48b7823318e945be021916ea3d311ac23180bb18f208fc231846b0c2a320605d8c80a3cf164c72b51e585da1dea8f1c33303a93dee28f8f7b0949348e85d8239045a348a8f0c133051641ea8efc46523bb17cc30f51db868214b476051d9818a11548b04f3d8a7a0d340f74db198d238dc1d98e38983f36c4114821d183d16a601f806e807b16a401e45a58812006c2d28f3c9a4f349c69c821f180d412e3cb904aa3af0ccc8a251d58a1a13fc24e45558a0a15528e9c51f0939439e00590e6a39f14648e751d18e8615227ffc3951ffd473e24e85050ab1395e28c84d31cad4736178909ea397282479a85e2a3930d4c35051c783ee34aa8dfc5af073d37be19581ce977737bc1dd83b51bd1286e0e18a1a96af0c9c8df436586660d920a0c14116ad182e126860a89cb0d1c5dd447f8a32139215bc2b708fd0c6618c80110bbe0c1c1385029867240a2689c0471a25471619b8b2f16120b728dcc327237146468c69190a06314ac818854aa3870d0c19f896ca3830cb40e851bf865a25021d2c4f309c20e92654c2ef195146f60048003017946ee5038930a37336940e84e15827e3852488c52b0a5a149c48851b7893242528d7c3410bc53b661a08ed8a27f030c5a94eed8012000c05a4df58b7a15d263ec52d0dba1b7c729874f03ca03dc2a64c6da27e31f45ec80f918d93226015838c98df32245f0d1af17c203e46374a9d884e2a7231fc63f1dda2f6407f8ca4849f093c2ee4def9bde0ebc6fa45878b0e37ec61982411bc9465632681fd0b3138ae7159194a36b14ac7605199864e3b028cacc4923323182613d19518c2089c61351b3809e07b261acc35185a0eb461751b18ad20e928d7c0ef01e62f528b3c32d039d1e5e8b38796a06340c43a651ad861639628d5c14b037546a675e836082bf048c0af4b43866a09b45a18270a34f13a41f751a589e60fba610cc2105922d7450e91a3845a2c827c1c34314553dc67c18f70a34342fc777519f86262b82159c0070566051c8564a71866e29c27c4c4791f11354e6028d53045a34da324c2b50c913e0e7c1823b047e2de28cecb2f06c5466e043915f864e0742715d15f1c560ebc71a5199875a314a8afc3b50776386a3dfd15f055e1efa8cbc4bd08593ea685f8ef89c2b11f47d44c3f9d420e2475c859305b5161e2c3823b047a31822c3cc3f047e385216bc5870b160b5a8cac225047e377a8c9c589071d45b672a90b2949700c452547d3a2da1f4a8c8cdb71ba6087c619518f866e2c2459782d8a31b4634613821b1839463611882251b55462e07d90aea31305a47175187981a362c11c8d2aa30b023443441e18a5a1b040f0518391f623245038870a30302940074f8985663e227d4c2b31f5109de2b48276a2ff0c4c18290d4a2fb249c252516b859a45aa776c63f01e603dc60647bf8f7e0aa48af46498c923bb2169c927093e0b4c24e517b88b6275258cc027163145e636f8a06a0170cd480551778b1e0e2254ec58f153945d60108b1900e545ce01082dc98fb03cc0778bd081f70c9c192888481db03ec8b98c7d01da30328b9c0f101ea2f428b8c04522df008c03851658dd2078a07dcca518da03ec5ec463f994218fc6a74e2f8a5a38bc0f14a7780462daa164c2c914ed371e6e39165044208e46135165983a08b46d54dc79b8e318410f8dde94970cd4015802f1495458e8b19164a2db45b463e80f9181945b607e80ff17a12aee189830505b91f4e6a78abb18091f3e3e787d2a2d73a8416784a2a2d32c2418f4d4384fa09e46a151678e1215328b2c8c911b20a843e247d38fa6245c15587de8f9f0abc3e747c18f820abc8b247c18f820a8c3e25165854a2362288c0a90a21458e8b188c3054e1efa8b1c29f055a1f028b0c52d068241fa8afc8c905561f128aec6af03c9456e1a28580a2b30cfc85988d0a2af117422d89768f9f0a8c15487cea2ab0c943ec51538a4e12c2546c00915191f4e152829d0fa54546005800302c943a632290e8a29f281c73890b285070a74141502784e200b481342838486) (ReplayFast.packedGroup 6 0x3f6c87f8439152a09c4402c03f004614040848eef1cc244e238ec2bb167d18f60d38b870c7a1c745c787d58b161dde34986910ee316ac2ba476380e21c7e0d783e68e3b069c5c3843708722e54540875f035918f621b8b948b4f19e45d742eb8d261a44175458388722902175c58b05d515de1678f2b0ca50e5e51b823f16bd09f613e8b25047a2c8213ec22b044e2d2a0d6cb29044e2d320d3c1a717322b7c11e8ada834f069c58186770faa0e4c5e0859f178206b45188b8b00661404287802306da12745e2827d155e3d2416681a9225d09f62bd871e835b2e2c5e0857b00661404287846907da0db424e8bc5035a1c7c55741ad80460b340d490eb02c5069e3ea839315e6069c0d68bc115920fb20d6c1a715e6169c3ea80330cfa0f841cb827d146a28f42bd85c30eca1d8c7428ed723f200ec5068a0f151606b47e184830c7909f657981a7072e169c3ea803304fa2a2c0d6857715ee1dc43b287631d0a3b5c79b803b09063f0c55c427d95e6069c1cb867d0faa00cc38e8bcd1566160c313827c8e3b19f42d3857b0ee21d947428033047e1c741bd8b648e3b08fc551439787c21f545c78a25047e2d320d3caf316ee2b8c33e87d51e72069c1cb84831f861c7458047718066170a38ec48715350e5e38e857b0faa3ce40d38acd0cfa169c01985010a1e18f454584a5072e28f4506871f8e3e0dea1cbcf37100a0e5c38b463d806615a47e5863d147a08b45a0463d8af6189c2e187650eee18f238ec7d51e72069c566867d179a28d42c186271eaa1c743b88fbb0c79201642e84f500ae11ac4024fbb8906121c7e18ab29eab160c019837b1e6e2acc2418fc29e732bdc01985a70af6170c3b18ed700762ae2392c72500752dde3ea8bc115e62b24518ca31047e2d62579cb7715e52e762d28a5e96ef2ddc5ccc7d515ed2dde5bb857b0b4e1f5401985c30ec63b5c01d8f71159a2ae25bbc7d5171e2db411e8b4c9593008c5c5857b0b4e00cc280850f06da12745e285c30eca1d8c7428ed723f200ec5578ac9059a47a25a2c10d14ed2b3601183e11e452a2e0168fba8fab17142c586f78d261a442ba456786360c2437b42eb8b9215d213ec37b090e3ce2019c2eb00663e841d484bd073a3cc4579403384fa00cc5738a13075e2b8a289c5130a0210ac0978428873b0c2428083170a1e193c3ea84a085d72bdc019827d15ce0ed4509427d80660ea418d830900460e7413e90ff04063e84104859105d62e848f791ed0ace01d437bc10f04e1159e0218b2d035e08ac5b842eb84fa3e8401190ff073a010c01983a905d61304087807515c60eb45ae8bc1035e1bda175d1ef0acd09f61ce803f00660bac349869104fa47bc5458b99150a2e842c58acd0ae92a2e01982eb04fa47bc34986910ace162c38cc5c50ae909f61d48309062e249c75084bd1eaa01d40a9827d16b206bc5a2427d873a010c175836f0752249c6408ea11eaa01d438c8a8b097a00fc0208b7704f92a2e59a81af173909f61d4807506220c6c1488a6d15120ec45458af7035e19cc26c85ab04f92dde38c83a905d6249c6408ea11eaa01d41b78439087e2edc2d58af704562dda38cc3a900660e74175892719023a847aa8075007e2e64542871917422b362d58acc9eab0c6c1849014959b10ec5d34a7d886e2a52175c03307520c6c18482eb00ea043c5738a7d075a2b8c493801304e12b067ea892694fb00cc1ce803f00860104573831106360a4434986910a12143c7aa8acd1582162c2ba85ad0b56134453e867f15913d5657386930d223d5459c8a750b1615d42d5843f16793d56573831106360a4434986910a12143c7aa8a8f14f2162c2ba85ad0b56134454b91f515293d5657386930d222bdc2c585750b5610fc57f42eb86220e7401f8509008207cc0218033063601841758a85165a0a445a882790fba3b6e06288d68e330e740198043165a08ac5b881af0e310bae1ce804305d60eb45bb82e104562e761848317166a2ca40d58b4496ef0c2418b8719035e06ac5b68b45892e0b6238cc0330752140428791ed16ee12f41b6871885d70e74188803f0a12010402180330636143c14882eb15ee16b42d584d105de29f45b1843f14f129f613e8ad1087e29b213ec27d14ea088c53e427d973a2d1459e84af04fa25a25cec43f04462df237bcb3904462de2175c31106360e7401f80430522018434986910aea162c0fe8b5d05d61f3a2b3cb8f07562eca1cec3a9004601c4039831b0a260c2418b839d1db61bdc5ce85671f411bde289831b0752008c038839d1db60034039803306120c5c37b8f4b035e3d5404b8fd104053d5601183a900e600cc289831b00e20e7476d86f7035e021406990631eaa2b8c1d58ae69eab2d545ba822316613b6e3b6810d01090e7601183a900e601c418d8311062e143c007839d173a1db408684c122ea04a40d190bd226a2d645bb822316692e761d4802300e600cc280850f0dee3e8428a84bc8def2e2c5ce83ab175d130618d8309040608242c88270873b3c8c7a58128806700cc57183a909820e748b8831b06121bda2b3c4970acd28fe8b88df506360c245c786f7924e405475044c1806637d42608b8f0caf37d42cb89e90b432ce41128b5c898300cc1d4823f045a130474c8b288983165c4f48b20873b00cc5128597041f27a450c8df50dee)))) (q (q (q (ReplayFast.packedGroup 6 0x165c349869116f2088c59c8ee7025d069e01d80171f42249c75084bd035a0c6c184820f02a6069a107c309062e193c16c41ad802e12f4750803b0b2e249c18d83090a1e0db45458f51035e069e80a807480bf005c1b783c9147d00ee00b803b00be069c32b801719022e842d88b51044a2cb20d3c05f00760e5c00b8fa100be165c4f485c104d1017e00b803b0b2e083c514403b88921a4c00b86910b2e00ec7738c810b62188201dc017190200ec1c980330892249c02f85ab178e17cc0d38ea080bf00cc00b8927086e2f3c5e585d10be63a8201dc5c1002e3e841348fac8067112400b8c810bbe00cc1ce805f007628a4019839d00be28d450e81ad0066017c00b85970d261a44773837c80bf0e7400b89270bbe0c6c18482711902144c13f85b700be2e845a882271659017e13f8017124e177c18d830904e2130464085b7073a10e402f427f802e249c2ef831b061209c413f84030983005c7d08031062e143c260427f802e249c2ef831b061209c4289827f174d144e00b8927079245c40558ea084ff177c00b892706360c24138801704fe0f247d08031062e143c21d8a85098300fc084807d1dd601b47538b6f074f2c64094427f802e249c75080ab22e209fa1cec017124e177c18d830904e200cc6408fa11bea16ac1d383df123212f4055807502a60e72201c43914f90e9e514837d886e28ea18eceab1f410bae35f84e485632a2c250426980aa0c6c18e83111ee208fc61041a78eaa3f12097c437179500ce2ef8449002e32040198df5007716d430e403380662bfc21b8ae68067005c64085b70b5600ca00bc03b0892005c02a82eb1bea04bc2de80511d320e9c26f83f0825f005c1758df5006713042d0401780761124289801706360c240d3858b1bea28a40118fdb21fe00cc1388777174e20141344033802e37d45c1858b0076112428980330d261a44347812f0c22295c5d38405175a15d42d685c705622eaa0d3c1a705d509a621d8a84834f09a41be81a7146e16444f48fac835b089c50c41a7834e2bec34986910b2227a42ba85b516c6089c59e41a7834e2e442c889e90359069e019859d007615ec2e187651d0a38fc02280230892144c0d3812f0b2227a436341a78612140453181a708762a421bec2690076112428980330d260c6c3488311178e2e3c51a812f0b22297c4f4857516ba101459c85b517960a4c13d897707a22f02134c26915ee2b8c741803b0806008c2ef84490a2600cc34986910c3a16d42ba859506fa2cd45a080450a02143c1e88f4b154212944f7437d808a089c1158b4b16b20f4414dc1af00e509a61348a34834f042403e8eef00da003c09e83628077005c0198aeb0076177c14d81a70ace2e845c78a350afe2b6c1be8b9d0ac9159e6fa8a2907c63f6c30a856704fe2e9a0d3c29b15d600ec00b80330d261a442bb8b83174215fc2c585791f7a069c5548ba906f61c5c2ba859b0b5616b45d38bab0ba6189c3564579802e2dc400b823b16a115de14d8df516ba08947418b38837b01040de4269943a3a0c1344565879e3dac57f44c1847e468a14dc4c115b5069e34885951f92069a13fc0230bee00cc18d8509062245bc5b58071165a2a1414d804104fe1f840f980c511b51306575803b0bbe0bac2608023008a0f3c8b8810d0ace47f48d8820689830bac11f82271d062862175c01715cd00ee00b803305d62e0c5d1859116a2185c5d084c11452008c10482bb047a2dc41b682cd175200ec55444c18c2e2e841cbc23f16a10bae6fa82eb178e16444f48b5d1672089451a8023008a0f3c8b8910504110bae17589e90b223a641e7839685d72b6c134c22715ad069e33e8576807715ec1bd82691d0a15947c84017834e18f400b803b17660bac5dc8579006604bc2c88b55047e08f41138a2d16ea2cc40118f63151613045de871d155915e60d3803b0c3a005c0d3863d00762ecc2bd859f00662d5411f8227145a2cc47b185b7177a3f2c3928ac685d72d5411f823d145a0db45ba403b802e069c2d381a7002e00ec3088bb7087e2a2487b8017034e2ee401d8611176e2d5431e803306360c44280850f16620a4c13d822316ea3ef455684a5090e0bac4bc403b834e1f5430f40178d261a4400b803b0b161dc201dc63d0af2100c202803b178e04bc52f403b802e18f42bc84050e4200ec09785828077005c31e8579080a00ea2bcc0170bea15e40978a5f08721c8452045798bea005c0d383930af22d7452f8439151e1d7c59c8225044628d45bc803f021244e438f8a768af3005c2fa803b8e4210e42cf80331522017c53c85b7047e282c7b18fcb152e29b42bc803a8e43069c1c9875f0d8e00a43b18b21047e08f450c872116491d8e01481a7072608b4113822b143a2d2c390c03f02121d8c89c46c7949e089c52645f58bea069c31145f58c7a10e400b80330b221b1c5ae85f5151e1d7c59c45f58c7a069c28985010a1e08941118a3516f20db45458bcd094a2acc24389f880bf2a3c53c822714e9005e31e81a70a2600cc3498437002e2f3c09785910bea299c02f8bcb0d8f167c7c3405f8d2200de2e2904e802f10dc31e80330afe100c5068a3b006e005c1bc87211d0a1b1c3b28a0f16c603fc11d822500be2df459e8fbd1eea2ad40c68ad0941f2f2c2cf8f94941b177c21b81a70a261874011831b0612) (ReplayFast.packedGroup 6 0x14fc34c86a295bf0d0456f4c75869e0a625accf2d16b23e32623cb3b1e8530d61228a5c945328a42a54a87950e1d32612c0ab17b930861198d3498070d4c18f4aad86722ab2557caaf1aae32ac13d8c9e979f086c1198de0964f1b7c3a78b2081e30c9c1a0852d149a0d7c0788b26979b0a840638748978f0d0c5e34bcb8656142a5e3c6a923692f162408fea9787123c7724bc18c260a525decc25044231525ddc6df0e9e1b0a33ec3951a5114ee16e867d05a9097629e81ee84b714ec352425984ba320c12d8c7504b231e25dcc29f06b52ede36690cf20c12ece296835d23721c2c38880871ca61c240f2854d0182112408a469d8a561a725d7c6770b092eb6388870916412eae296913e94ff117c53f4ba99f3a36aa5d3c4650235099e238826681c707bc1a880e2974735d46b6843f19452e8669190bb1a82087c6974b9d9afa36542578d04892b12546e14b998656444a5cac53f22192e461d184cc8ed30d043b4425d84b634c412b8d5484b7097412d8d248d4f18243534b8f971e2fec68c819319a12e3e5c78bef032233b25c7c18f031a30f235cc2970d720a425c5cb1b052d2e1e0048003016d1abe35781e2970b1d947508ca897070cfc14f914e96fb0d443c445a78b4e142a5bcc52f08a60e542234b77950e1b725adc53508aa2d6a5bac45d0a9d2d960b78e2e96c70d4406c81ea8c7b150c31e460d8cc618348e44b5f86a2167a395c3f3089e1b4c39586bd02021034221805506de0e4c1f64b5da2061ba459046d58daa04125acc0d11cb51ed672c8fe90f691a6633586690ae910d63468435086e1c1c3c8869884c3022c1308e2496531aa45614a2b85de06d2308c3270c220c7239ec5ff1455170e29f869e8b3f14f43c48e5b03dd099e09c873c82cf05bc0b3426584ca099c18f42bf857e2ca22bdc59f0af60eb42e1407d80fa009c72d4b559cb22d4618081da969b249c86d4b4b80960e825a0c68f06aa39ba59fc4710a4e12ca3b9cff909c61dca59ec52d22ca152259cc10b1df12cd629f86650d3d2cc60868b6a965b00941c545578042010408f81850aae058a594c18f107d2c960108041033a01ba590c4551c892c661a0832703a21b7c63e8b84949f0b9452744d388ea134c24e4b03813246023c5c0a10f152c0667e8c07031a335a57fc0071e352bee6a98afb182208946a04afb847e089c6014af385c60aa41b04aeb89ca39447634ae7855e0d8256fc2ad21652b5e22a8ec095a3153c566c74d0f1a1392564cf990e9d2b1e06c83511d192b0e19182e506b92b062ff9030957b15042434ab98a761a7a18ec32706392ad628085090ab52abe0608d431aad2ab6053826a954711a455e459d8a561672550c6d50a912a5e561846c950b0d242f147618ec22a14117823304363762542ca85043a375254ac5d10d111a865c08e5c8b4b0d3c350457f8afe1692548c3b1077a3112547c67f00ed2a2600a826a950b37441108de695031aa47c14a7d953e46ba53cc74f1c8916f62de8a0894eb1514236448781b2121a536c087022d299e043811494c70cfc1af4a5fa106281a52bc01506360c241364a5581b23e32527d1af1caa42ba526c32723b529068e890f2947f0d3c7e94a3d876a311a51dc2a7194128de22a80c50682236c0f24a35872a1102518c8db235d1c761a9871c945b0aa48594a299d7a0d72512d1790e9d2876234806b023128662a4874320f5283e27d84a4941b0d5414c4a0b842e0a524f7c8db1d8d27a6063910e92f315243a18a0891b71ba42a4480586663d1a3f0c34523951f5633a8622865f0cbc1a790588eef3b1c1f980cf089a3a723b8c34522611d9632784eb14a91d8e19f835a8e7b43cc39e848c8e4b0a7c390c2430de3033c378471f9e6a43ca38ec609052d1c5e2bc81848beb0cbc2fa46c78a4602a40ee46bf86aa422a356c52320cd1a4e6af8c07076a359232bc3af182118f61aa8aa68c2339c40e7437d8dbe0df22fac34d20b1174e2e886228b7b1d0c2a745a7a21e1b5c36e45a19e76349a2cec45b0a9916560628c988b1708cc10d8dde84fb09f46f945838a7213222bcc34d1f9d15de1a58ee08acf0d646a645659aba0d646a545138a7a14742ac450f86a2422a260c4fb06c50ac61588dec892f138478b448786a23962201c4371b3d0f261dd8ff0873b0cbc8f2439786a207ba1bec74f06d90dee197836886db14a42a5431d86860d72160c6e709f10ac61d78df284ff143484a427d9bfa12bc68a4269992a34ac12b8df6841f19d4633413b890e0dec160813a835b068c78341a798c230741198c32825f34b46a88231181d017e19990008077354460780f3194d00ce5dd8c34802f10e46564015807600cc5d78015002e3e8402f864f025d017e00b803b00be165c54585010a1e128425e812f88be3f1202fc017002a0f5c1ec8f70802b005c1848597124e0c6c00a91ea807700ec0198aea80772b0400b4033802e3e84493803106120c5c224803b0066017c1ee849709323a8416c81af00e601d401f80ab022d017e02f8017190204bc0d385bb04f9069e097803300be170418e8016825f00cc01d80170b2e1404287836d056100ce00b8fc50b2e00ec76f8033124e17cc5e1405f807600cc00b8597124e140428781a707be0f745e3805f06da2a2c25085f31f89017e01d8017034e0f7c5ae805f1742)) (q (ReplayFast.packedGroup 6 0x3a6c51982971716037406d8f4b169d2f7658d90d0816702cc5ee42f7854e0bdc2fb80be850b0cfc3a687590dfa1c4c65e82849e97140463e4f3b855a226a58cc6a90e791cc688f873109c903f622d854881e32c6407880ef01fa458279cc34b0c1247247a38305052740cc74b82929e6f0aac8964f33a2363892796c5f31d893cae22a864181860d1402b82a50c813c6e8318213009a36fa2f2c78d0bc93bc62ff844d2019009e19a85cb0c9a07f42f8826f201646543118027083a3bc2779d09b0c453b9e0678c989dc314ac74ec44d030b0fcc76380cf0bfe3a72092c1250309392e1a1832509ca0a7c7254185809a0612318c44d0bfe2a022ddc24506a618242818e7b21c218c42dd904f1ced3b5e0678cae9d6b0d0414f916d1d8d3aae5038a958e8641222d9ca950ba2188c31586210b66413a1eec2031fda0f72753c14521953a8e28f8b03070e3df25b0c47b0ae908061008b609d0b1d348244e7182d22e52699c593071132a62748d328ecb11442a4459789d60bbc3b28ca90c9e165c342909f08462e1430085ed124d39be33386610ae9377e1a685411bbe15e2731c46121f11da617287689cbb150484981f29cab174434491231d8902be1bf8d18813b0274057800e9ca30764180908a96b30d545ac4e3f80563bca6e0c1d91e860c0c18080a1012a37026d1c6ad0152148c894813d1b45385e0a58e1520be1e2c0bc8061036537f6228854c9bef0ce480f4df588ca04526efc07d03dd376615382f69bab05dc270814b1455369e23e817b0286369a6e8c6051669370e29484429b83050413a8b6f03d52d4613a8b509b5711342a44da383b60c0413a81eb16aa05d46d18b6e84eb035413a4bb1829a07648948bb0972f2e5c3a64b9b855a0d045cd90b297633d0c181809d02822dbc007830109d62ec40f54da586a22c6c0f54da38a0e268a6c2c0d51b091ed6199834d0f69367e354835c9b37090c3814d95a0c210ec3664d8d87ee15d26c2c0d11d1e1ab26bbc151001e0e1c24f4d69873e0e842b48003071935961c684d29ab30b847b745b98b723c625afc3390dca026c1b180ad16bd355e78b84c90cce3c626aac29f067e354e19382e51eb628226a2c51d06721b9403e83628807146c2014d438a7a14742ad4d418dbe420269ec06b036534ce03581b69a630fe40a84d2f8a824082693c05705ce066a17bc0c7067e11542948ec116420bdc82a874c975314a438887090a91162e2c58ba894e30a944ba48358e7a20d2131ca7102b20cdc862826305a931ae70b8c6b04523782691c743179529ae1528a6a839b36940e64d198ba2117c1f84d159aba35941d68d5e9a1f012c3ab49a38f163e5c042441b883645da39ec34708aa1cf245ac2a71d81226e1928bc690bb32ac7d3415d801e05740b1809b2289210e19c81da903b210c44d881d0272217244dc131026a22d2421c89b108604cc4d1410982123e2a132c265040d339653f850d219532b62ff8720983f119c2ae4c1588d60462598c323178d1de630b826c8ed7118408d45d5866e14422dbcc1f1bb6370410f8c428b2b14e426d879a898305bc2ca44379dca145a201c53d07c3118c2ad43dd924e00b425143db9ab6305c1128d4687af142c712894c874b27f428588c084331aa440a413ba06a3d7434f40518c421754311403983f62c22018c4a7181a353c0188051044a34f2018c4a7181a353c1128f331a79000608e80390001007626081ee802f005c6cd8d59047e089c60a8d45003a3d9c6cf80311b0a0f446ca4031803a10dc6c683e11b29007600b8d9b003a0f5c60a401d802e366c00e84031a65007600e8d450086005c6cd80231ab216dc6ca401d802e366c1138d58802f0f746a282191b2a19fc1ed8c151b2a0f9468783a519ca047400b8d77003a00c46b4818f027634521d2c3dd1a8a3ef46988d58806336541d483db182a00c469980230ed6361402285af074a01ca3b5c3db182a00c469980230752005c6bb83ab1b1a1854598876a87b70f741ed403187ba00c23b5cd2f19590f7668c8fa507ba3052201c2331ab10f766b4823b1ab10f5e11f8d588433348c69940319a46351200bcd591b2a086465683d7007e100c6998031002e366c1ee85b7847a349a1ebc3d71829100e00b82331b3508661eb8c150806010c7418219042d100e00b8d9b044e35121ebc017047e366a10ccd850b6e34ba00bcd59002e361410c8c151d46100a00bc3d7195a005c6a08d8c802f0f5c00b45618ac615843b587789a831854697c43f1b3d0f5e1eb803f009230541edcd45044a35621ebc3d71a6600c46ca83db1ab23ccc6a28223044a34ba698c2231ad134be60a8d27853635a2201c2251a890f5e6ac84031b1a0f5c1188c15004a2cc2201cd231a8a35641188c1504321d7c2018d849a47086c6ac4d198cfe365268ac6791b45123609c848c99af172c87a4cd188c615725a8c1ed03d613ec5a84419871a0e3c20c8411091e145a655c00700060612651c1c7012e0c6264fc6a910ad2eee5dd8a08992b3e842164c83864e3afa365c6cb20512f3622a8bcc94ff147c53f4265802a09925a0c5431681293e1918a4e94d3071473143c9876e0f220dec02103791a9e1a986a689a7146426945ed8bda29a258bcfe9162d32065468eb498fb0cdc8ce4c798616467a28ac4eb0a290b2600a82c88d33) (ReplayFast.packedGroup 6 0x12f42bf87bb87d2171430a8ae08aff058440e89f719c6335466c8c710afe2a023d4c54f0eb21c4c2708a0d20f60abc32bcbc716620c9c44f45cf897a09ba23ec0310cae11f43d480312116173a3d4ca0d13da0d447e7447d806211f432bc4e10ae511f601885cf211a143c3d1847d006205dc2ed81650a9e1d64389865716d606da3d2c9d7115643cc4c947a382ee15046ab47318ae215a433386538ca61a0207acdf9197e03d461b457382c2363c2b98ce68d4f116c360435d86ba1a9c3f687fb0f4a1ff43dc84570b791a9e8e187b70fd62e643d1435d86ba3fac349852b1142215c4bc899c8d2721644cf85bd11610d768e1835d0a561a4c22e854d0e9e1d6436f87130d4e2f241938bc7054e25f2353c81f1652227a349ce650d26116c8ab88b310b626841538d528d2714ac2a68bc70e9e0a9c36f8837111a28244af435da386419c4c8869306ba0c9c46046938e221c242a746699792242232bc2e115cd173e0b08cdf1b1215ce22e881c87d30fa42b983ad0cad15ce6bf83bb18150fa66b68d73076a30221e3c1c7216909ce6c88d7d076a303a044c693004a3452027c0890f761ea409887ee80630ce4398804f006214843d0814d03ba026c7dd8b9483ff1a3c1228c0282ff0ce40078f8702920772018c731009e15140bf83e9006105fe270866506722e7c2e8817f0d1205cc0cf857280631cc414c830d166a18046e8804f0d7e0ce433480e509c21994018853f03fe05fc0018e490716388a0ffc4e1067205e40b98f871ed23d048938085209e15d47dd81ff04e5024e17187ea809f1cc4027809282bb1134405409382ba00c4398853f067219943538a0d1ba22cd43008e49012613f423d883906c6413c2ba85cb0c9a465434084df1d71024e0728caf0a8a132c26f846d012611446c7415d80621cc40b48a0d05320cf472485451b2e38bc26f87c70f9211b422b8d8e80631cc419c80310a421e845ca804f029a3eec04d81dc809f2e5426b86650a7e11d4263804f0a42428c3d08339078e05140ae43c786720d8a1b5c52d20fd00c6398833900620f1c0bc836a8ae73e1c0ea43c78e621994018900702fe012c02283c70a8a18fc1f4ce4908d90f1e27087310cca0ce45cf817f06d705cc7c381d502e61afc19c81491f763ba47ce866901c905fe27086650a7e3ebc265847d220900c62a2911b223e39240188455221900c672487310cca14fc19c857306d605fc0ea8363015a13f4263804f1f0e00c471f83c70d0100c6332853f098e115401890eb07e105fe29f86650ae639240bf802f07223a542e7839b00820fba0bfc53f0cca15cc08f83e9009e05fa1f4c1bd07d10dae29f86650ae60ce42e885c30d461a043448f1d0c260c341b5826c8ae7132c4218838857315cc15c8f1ea23f283439845738ae215cc78f511b89be15147248455222711b46c7510f8bb2020c1fe510d88da3622711c80f1016201c1b884571c453af6171835c8e631cc43fc4c7d9d7a41223d3c44d0f4d210e2668faf073631f442151059f0e210a7d7c4fd1f5d43d62269160a1c317dc81850cf83fa2c7459b405380ea014a865c60f0c3543161a18b28a12f0fe47474e19a1fe3e841f64241848231aa62dc30d166d28f662d83c9147a386284ac343068e25924c8c99110a541ee8e188671586263a833c45d08b627ca82cc1ff04dd415632985c50d0140e623d84ca93230b944c842b985722dea814d0970bd9407e23a90e91cde40361c291d29fe30ba45734feb88ba45ea7eec4ff01093f5674c8fd71cf53f3e39e89749f97003423e8fea9f7705e47dd4f8781363e1a41cc33909fa11f44218363015a058a398c73123b227b439891d90e620d2472485351ca61d342ce89e08e631cc441c88f69f930d0c2958fb386463f0a41cc9d3136e0ce47d980ad1fba0754016898f1c920ce43be88389f6728ac39e896a90730c8c1a1852b1f6620e47e1c2e5145120e639e88389f670c8c1a1845b0b3a2f1c3ac82a70e262b0c41d406f80de3ecc01f81ec9edf0c347f48ee8945715041a88e5903de05ec58d47319c9228ac39889011212244c22d88e9068614ac19182af1d811cc67be8731055e356a335c4750a3e1452334c2450a7e0d4c30486a70cd219ac7b74fbb82e6003a7d6c3d909392036226880c94573f740a58e1520be026c007817909c228aa778c3471de13e7604d808509fe210a63ec09b18f9086610c88009f33012c00747318d7e27b472489e10e6225d2360c52d0d822eaa7cbc00b0006058a7cac4230c0a16923c2c7851a4d34c6519861e99cb1b4c51c4125824a0a42595c08f16b529fe5958a7f19ca3bb46984f91884647227c3c0ad001d169e063832b0b4d3a9e23c8ea69f07015c17381989efb0d4412283391ece00746d28b1b16de40e472c401d82e204f400e41d1865607427b8c02503753bae5c38eea881b0dc42064f6fa09e438473b4f6b867e25a27b3c33922850d9617883649ec70bc43bd46b38d661cda7aec60906a609148708faa9eb7140c30486630cbe426c30584231e6b172c30d4c299e6a3892120c2411851179e02c85e696bf14745af49579a1e188248ec91d09ca255a7aac67700ed2e2e1a881c50be60cd41228a431f562ac452b80b114662d3c5c54f4b9f8e3ae43c34e9b86fe139c68c4a5989ce296265ec24506720d440e28a431562))) (q (q (ReplayFast.packedGroup 6 0xc7c12383fc81e3295c30d860f057215ac18740df80620bc417683310a8a01d406f85cb0b8a19d42af836901e2039418690ff0ef218fa2afc331038a15041a6841707370e6c26540df85e201d4176833118ea18cc33387310d0211d406f846d0be6157c86f40df8cce18842da91f1099a150406f863e8c67257c23685f30c36183c2b5824904e209b405882088b674404138457b8bd644948748680844f364469f82271aa112766eb8e01044236f21e7c4fd09f647c21d4ce6f21d21a12120cc6b0482310c1168dda87373ee426340b383222f9a036cb871ed900f60189023006202cc79685d109be0ea480b9121066212a4072806d21460bb41bd88430b660c3419e904d1ce6112446c83cf007a23742968b970a9101b601880770062448407280b30ba2137c80b8c751ce60f6429087a100da133c1cd8e1911660f1602b90ba87371e84290847509be0e6c1cc83c5093a127c87481450c65133e2e887550732257a036c4750ba2137c7c9806d008a133489286711f5a188a1ecc4df1ce603942e883a909521cc446c895f08920f3c1ec896f007a260446e852d0f0a258a01ec2a51be637b46e98dfb007a133c2bd496f90760a940638cba92bf1884028860e91b322cc02b8c27186522ce0fc80c7107502ce01880770062405c8908c75204622cc2f98ae914ba02cc54582491f7a15a486548b381ca01d42a2846d0c7d223629688db175520de5eb822717a51eb622d845d137518ce124800f07f6179e0078f870109105e23d863316f615d2187ce6f1dea2dea078c0031e3a2e42018c5e7006222cc19a902f04322234347853f1ba2199414c88370f5a17cc724830b061a0c3c2e185cb03fa193457c8c5b01e2105a459c5e7006222cc10c853f0d4a374450688370b8639243f887e7101e1f2c3de88d596ee43ca459c5e70062223610c853f0d4a2834332880b02ba1f9c24d87ca909b0cac45745a78bfe169a3a2c52b12f1102e1f987451c9e102a2f3c5e7136d1e1609a87850a910d761a0835c8bcf00c435485e713a520262b582088bcf28342f34417a32a0b74177815f082d170e87485c28bcf23dc2968a3686bb0a9c1ae449b87e6033c24d435d953e2eaa01bc47509ae36ba018c35d205e00dc01885e710011eb66e888370ae9179e018884d1b2e138426f88090bce1eb242dc0cf06d52136506883581ca17b46574809906a21623d6c96f0e7a276a38cc9b313620dc44d745ed818a031c46c403180620d748178037948628cc01b81cd8be617b438c861a806f40bc5218a33039a29d401b41cd9ab6137c2e88d9d0c36449411986890d020b3c69a40378c4200dc30f40f1866a39aa018c03106ba03c40e68d9709be138426b884d00ea1eb4404805d182d2136382874f0f56203c6a087bc908719342e5868a839b28340e680e50f663b5c3d74837849232e2334c6512019170e26b86650d02174425c440f873247c2078c5c3106e103c1ae80f10be6210c7d540f181e22c843a786df0cd1210e0438b2722bd170e41b840f01e20c9c5d687c711b907368178327066a199414c85c31ba20c2c186833d0c0215d40fe864d166e2dcc16e808705c204ac0e64837881e2c843a786df22be021c41b824506ba0cd42178a2a906f103c59087590e260c9c50691c3055e0d7a349ce5f166d103e0188693081e0d740188b8b141a20da207c03123b221dc1ae902f00622c843a78729066a283441b824506a2290c519829714562d0c0fd85df0efa021c20788ba906f230439e889486bb0d743fc47fb8a520fcc2268442882743cc36f870d082515ce067916086bb0d7442187fb0ae620dc590874f0dbe2f2c6f7812b09aa26c2421c5730ff620dc590874f0dbe20e687989e4906f00c42b988ae8ff715cc4ce47c7854e298a2b9c45506ba00c44c785730d2603c4590874f0dbe2f2472190f3025623cc26a88f08d27476443b4573931e0d74018869316421d3c36f8bc91c8604ac2b984d5138d15ce590874f0dbe2824879874d0dae14a442685730cae1ea2349c031131e28344608657855e2cc22b9cf8d018205dc3328a73200e17dc1c9844688270b8c857435d8ff2104c1ae84b90ae6476447b45738f8e27b225cc4d708ea14fc3328b950b8639a4263441388aa00c41ae8d9709c2104c6c786930a9e1d3c36f84b91502195c2fb91d9054e151423685f310ee457c721808701f209bc2b98e77060239ec8b78c168ae72354098882089734764489441fa3b22092209c03109c205842a28b070a7e199414c8b050ae61a7c6738301061a11b43098615103a09b41388d9d097a104c20f8d7909721f261d68d868d271a4c3e3cb5d12011eee26584c702f23da21aec45506b911f626b87bb1e4d0d7623e84750a82071401884d706ba05dc3d18f171a5e199c7a683a30012000c3e4854508da02dc076435d88ea135c2a081c506ba0d4472c8fd5098e1f1c3e4c51f20521eea3e3c54522250d7601884d7141a11d42a081c5160e0d7428f90290a2e0fe45538301061a1eec7939093070e02c4895849e8f77135c333901e8f5326b450090f3118115fe295904a88fb11542a2847d08da17cc50685410062365c270857f13b227b43d4824506a228ac72c80b11faa01d413784bd0f751ea627085e7106915fe270854508da17cc50685410f5209141a88a2b1cb202c47ea807504de) (ReplayFast.packedGroup 6 0x30477845bf8892188a018c03112d5103e006895886331e0c18690050b4d0bb6199912111d64524141c29d225900c618c803118ea274a13dcaa30bee061213cc44d23a108ae2268978830b14b43bb40318062271a086c6dd21e500c60188319001a04343da852b04e616fc13c80e5030a137c2e88e7304f60bb465b8ccb0456330213dc33322922b5213cd0ab081d061641380e504e614ac2a2846d030a01d402e854917be1d4c672840e8063043418c9005066600c43c1830d0b4e452403b834d068e14ac34a827b089a16fc0c285490e9a1bf43a287a704f219dc33f80170d2e3b5410682828f4f0ccc8a48e7f04b2478c75282771f2e3d241d1811b0c2e0fa23a2c4d704f2475a0c2c185120d09e66c482790216329a2dfc18511a1169e19980a7155a409c8f144cf88b61e9a139c45b02b9043608687450a820c641a6910b06f607bc2bc807706d205a406082e10642113442883470a561524139874d110a1bf42ff829d1e0909ee23485be84e725e48f089a8821b1d14295831909ae043400684cf04f60bb4327868b0ba2113413944cf910a42ac3de427b8ff242ac2d3892c84e70c643a2810d09ae1514886410d89ae15041a686951fd207bc2bc821302f609d4139844d021909ce2348067099d04364df8d8904f604347b4861504e51d1618c8745104d257e43b88d1179a1f2a413c52b1d3a20923a2cee110ee11343a2900511d11cde1a38ac08d833a4439b4031806225f4360829d1ab51b06018897d063200c43608c7513f91b06360910b12991b0657589088063113401845bf8ba216fc13b895e80630c643608c7513120c64018800d0d821f9c41387b516ba23723dac333069a150484e87b50bb63be44cb48278a56248484288948d83267c018831918ea209c00689d522421b0448949d592b226ee5e688c0933f00c418c8c750e7a209a4cbc5f503de3bfc0ea482795a220522a7c54f0e9e1b7c50387bc8eab023c8c244cd8a522a52263c74d08831b5c07b41e38dae394c0e083f308820e4c26384cd08de05a439a82fd03c509e66a88e7304f234fa018c96b06321d54802854f0e9a1e3463a803122421ece2728912806331d456887b3069a15e46c78d9700ee00c4086867f15f51ece3d98826932717c4555499186e235c2328c65102b6432243dc889140e245213dcd511a7e09ec6c947b390f216f447545c78b8e1882048c091011a023c43d409181221eca4b7c5292091237e5b380f6897f063c56443fd88aa12fa06fc0df07f9179e77485e68aff1aa42bf48d98686367a42ec1a310b909962c8826481ef113407b45c39ba2170a459c51d20a10a6e2b78f9484c70c4c131404380860a6a426c323109914ce00689cc87c70f8c5a24109807e042221ac53308691abe1a086ae8aaf06742ab47738a321dca130c32d04c114c62988a30901b0cfc1a1834111bd202622889f086330c644e347fd88aa20322b9c3271451126e226845113a90c66226896b0ae60c6440486a909361ff4489449b8a7e23dc332849b138d216e1728323177120de2948548903b3b844f64809863224043fec52d13dd1d7650389428bc3168c346872903820fcc06485f90e0e18a432e83730f0240ec2f0875c8f9b0b941918a648f2f2bac4fe4375864e390c0c790ae86e70dd41b986b28ae725ac3e685730f2d1f3618c88dd0f2e0c644128e450f5b1d6438985d88f2f259418c85290a9a1d34729876e8ef321c450488e28edf3b1c4764755868a216a398c9e113da22bc4a0852b14bd0c664db8319141a1c0e35489d28c67090c14f8b670e050c663198a0d12fa14a42a6874d0f1a0c62319c9b7141a25ac31889d28bb30a8c52845d3867e0a7c859456b8ad627b22e4c133132d16fe23485d28b171aa450688668ad714ac2bd8974884b15046d384250142025413a909303d910962a08da70ad62d448498275084915ee3cb84e48ad70cdc0aa81d48abf0cfc4b544bf889a1ff2212ce59061a3f745aa4417854e0ab449043fba05e19342ba424f87f6093a18cc4e513f9073607d884d1e25004600881cd0631103e3f380cf0f950ff63f480cf0f99003600687f88063418c01840ef81de2bea09dc53f02750f6611c8dbc878f354469f8225181d00c6821803087330e642e486670b7d0c3e750842504d90ae611f82251bc1088611f82311b9d07e62ed8eee81ef14a480c40f5999203d407f80f717c907362ef876e81df44e476a40b189f612fa01ecdb91d0e0fba019c31302523ba2018ce7d1cb900360189023001a00c4547800d09be138426b803d006231d4198854500ee0bb431985710ad200cc81a8621039a11b2019c5690ae201d42a28851057211b40e685b5078a015c7d08209044200cc2ed80b101de07e215cc0750c42188c2da85f322ee1eb451e80570443058440e897b054a2faa077c0ef106d03c62c58db71ba608846fd400d8062003403b40df818a031c46f400d80620cc463a82ed05e239cc06f85d1057200341b4830d01e2199c1cc8681099a16fc86f8f5f0c26133a078c57b0c3609c4136860f00522022006c4750ba20cc463a81c50a820d34006840f0af603c2006c00d000e447472e42b981be00c479685d105e20bb4198803d18ea151439883d90a4a07142a0834d0572295c30d80f10c1e17641e342b98bd617c4892904f082e1a04348862d0a2e)) (q (ReplayFast.packedGroup 6 0x2614293854b0e9a394c8d788dc8f930ce405387c882d714a463e40279152009c3c080430062209c0b586c30e9e1b7c3ac87130bb21ad443d416b904e1b0c3a786df140e05ac468482792de1d3c36f8a071269009e01880430f022474293854b164624e441384150c9a17c42e59195149607f40138b592015209e41388a89273149c2a5874d1ca646bc3ac87130bb223723d6c7ad1eb92476591896f0eb21c4c2ec896891cf150c1aa8b331f19229e35a8a928b77015c53541ff8b7607fa17ac2f50a15224e2668a068f031e044db47a782de1f0a3c0c7a70f0226dc402804290b319dc6cb47818f0200c442c48758462372a42cc8590a4e171c2a5485992de214e3a288a68aef1d343a78e530dbe15da3e4cf2f1f1a32ac68981d48f5b1a3c1a98b4f048a0cd438e903301a6328c04b842f22d11e9e19780428f031e044db476f8ede25923c1c86f141223823c0d025008515de76385768e6325d425fc4bf12011aae2968a87209117e6067915a8b1724e42e9896c887f2bcc3ed40438086274a0b6c52702d90c7619a8245151229a20b6c7ad0a95010e02187310ff2010c2fc87050eb21c4c1a1831d0b1605b451687050e9a1cfc1a190310d5614ac34688c7129624cc2388631122a03645b1816907e62cfc744843f14dd05b638287590e2603ec0b6431d8b16010c01889cd0ff21aac18e863112d632f447b431d8e0a1d643898343206217dc35585d905d20c7444a8ac710ed1cc62ce86fd8eb21c4c7f8458b80861c143ac8713218a263a2a7d0991b99010e4db89d3008644842c5404380861bf4295854b0e9e153c22d87bd0dbe281c3ec454f80861bf42a788a90a56421449b454f8a9e1f6237ec3311b6a162a2fcc0311399162e018858b1399169e4b08979112515de43a8a0911cd03de06c90c116c5010e02180f700be26da261c6ab120103de021803101ee423c2a5874d0f1a17e44f640f780620ccc802878322420c3419e81830b4e34448a48d3501ee2d94463827783ee238207bd0050f060c342d3912112220cf403b89cf0a96365c818874f0cfe17dc3948d9d0c42186c55184490bbe09dc1cf8f850f9240ea021c031098603dc457803106961cc406c85771b7e400403b8a8d19560c1437e80bd0522365c234804302211cc645f8731118103de3d3908f01ee1e04361874f0dbe46ea3c0ceab127d03de07b80d906a207141228e8d13ce1b0c3a786df14121e044ce40f793ce03dc36147a786961e9c3dac0d916c6400418290c08f4f1e9c1ce874512dd1e9e1ce82450f4e209c36147a794061e9c487478194860cd43bbcab1146515de5b180d906a215dc746804d0c0e085a261c4c311511cc643b86ab86922d92261c03109861aac50186c30e9e1b7c4f685f522161dda355c03109861aac361874d0e9e1e3436f8a09140e17e42fa910b12451aae29580310986279c88590490e9a1d3c3c686df140e24722fcc4e512e9130e48884c3140625b425f89128987130c2c5c6c30e9a133e7298a8511ed130e4b48acd0a9512fe1a28b6486eb14a475f42738d5227f20b5c3270a5a0d042a58a29097e38ba07bc37511ed00c64e3803102d603dc2a0848704e5103e26284c30d0103de207803120e205ac07b84cf193e162c42c44cf81ee295c018816b2242003483888670a5628da07bc031081e41c407b8a570432003426387b5106d131e2fc895881ef295c0b58031098e03dc83891211182281c37186d31472205207bc4c714ae05ac295912101ee1aac3de40f78a8a281c36e86d70af2030450f80f70bbe17dc52e44c78062295c006907112b2295c0b58031224214ac0068885073a25e4496440f881e295c267816b141a295c20784c70e62214c79d87aa8e63295c006840f105d131e207885702d6103c52b800d105e44842948780881f103c018816b161617dc7c680c10a52131c824440f889a274c398840f1e76295c00689368e63103c52b800d22aa2054295854d0eb21c4c0b6440f889a295c0b5840f22421cc44f691210a56153440087b599ca1d4a398d121001a2502207ca57001a02ec398840f14f21b7c50387bd011e0aac645440f8062295c207839d001a14ac2a6874f0dbe1ed44424a5d952e187a52bc16b0a82121c0184a5180b6306251bc5490e9e1b7c4eac82f140e207a4cbc43f1b0d05ae0b588508f0315343a79179103d1aae5508a388cbb1d4c2a445f98d5225022f0c78d1ca614dc5db81691749171e3a288a882d700c4838816a8b4711a4205c6070b8d05ae0b5899713ad0dce108829482d705ac47b416d85d2236206bc0d301ae003a0b5c9d5132e00c44db852d209241c44e9874d1ca639040b5816d06821d643898ac30a5a07943a787290f1a0704254868d20c21e7c2d183f3089a03242fc87350c5219743c086ab131e17841b98337081624da4edc32512b127564ea899713b528c648086a91225276e018907113af1c0c4db49d5932e23dc296904906eb1d343a787591ca61b7c38989b71c820dd445448b1864a21a23aec75d1161265e018834b0f06265c43b899700620d2c1bd8c75122623a4295822a932f265c454499f889a2cf24cbc03106960dec2968dab104f1d3c36f8a09131d1ed65048a0712591d163a791790e891e9e296834b17023a123bbca09140e24ba3a2c74f0dbe282449146fd822e046400f80bc8d2b) (ReplayFast.packedGroup 6 0x2b43fc41038f321c4c22040ad820a040c05682850e0502b6082810305de02b4299825f050b150c17784150c9a42e486740ad8296417c52280ad013613ec5b781ed21da06c212fc2a70a4e0cfc39e8c831181040e3fc898f020a040c17782a7067e105405f8a0d0c9a17dc4e6909f1f1a030412f8947106e1cb45bc425f9e0a07d63808709106d040e08282ef054e0d5c58c89db050a131c12182f713fa116c04784b50296375419b89cd1cc2149c27d85490e9e1d4c37c86d304be040c0fa80c1235a0b5225ac3571376131a17bcf0113750a1658c89db054e0cfc14282f71baa27342938ebe85ef03ec3e3870d0dbe0e92142cf0101f62eb43e34105820a0a1435488a710cd0a163d5883b05ee1cf443341058ff2041414286a9114e2622142c6fd1641041641382a7106e1d343a986d312721c0c05f85850bee195422a80c7050a04140c884b492731aa44e68a0d13a520de22a8836904f05b4299836d0eb21c4c413493588ca02ac2f98c95184924761a08a7c810307143478355017e16147c680811e5d02f608c811108ca02f246fc4650152045a46bd09b085922e623490d8913b11a48d2487b8a3e35da3dac34d0f692176232914c840b081488890571fc6186a105cf0f041510b62168ead070a3632094c30302512156003800303110946128833b063d020604090a690a700bc1c6483f8a0e07ba34cc0a314f507ee18682490d3100ce137827103f60c341238b6f03de07ac28280d50ede00ca410d08d1c2a09d21d3cb6f09fa13ec0f781ed061603541d38274902f46f405e81511769082e105905708611e8e3d1908c8fbb0c4c15a86b88f8705440d946cb848a1b2a07bc24501ed179e053827516a205d42f341498292075a2f2c2451cee09ac87d81108bc317942f040f786a203da3c1c061001d1de603584f323551dbe09f814f001d1d5606380c510411d1628e90028a5f14bc836440d87e6112c20645b38b8a413c2d946d98b9628ca149c6090526140a349c52f07e6112c51a42c1837e3ff423882c08c670b8c40b45c785c620fa2dfc5cb0be2188a25bc39f169612da2ddc81b10aa04e442044b78b6a3a6414a44059c16323c2028e1288830a8c1af43838b9615d207ec0fd0a910d9e1738091812228221adc16f11e10cbe15691a8847b08f444e8135117108f60988133134907f6125800e8087271c013c043006207f4013823d089a02fc2fb86b5065e0d6c293887b0a910d6e4aa89851ed614a41f98632865f1f244e6896b0a4e15243a686d713d21fe211ec043006208f2176c325067e2ee2013c0270e06010a16fc2e906b507f6013804300621c0c11e89cd082a07f445485271b561d3c36f8a07126d07f62e585f10b7e22a4293854912f21d3c36f8e4322be04ac043898f0c9a07f419a8692847b08f44e6428b8a922894468423d889a14c447b40fd896a1d32048c1310515010e021809101fa00c405f85f71f1a03044f3852702d711040b540fd81fa229a115c33106cd03f689080310b0a02fc300854306aa1a3c2a28f8d1e5e01dc3af910f1956344c58b86710a4a108c33b867509460e0c42e8afa812300c411e8091139a149c2a2804301fa140c1fe86550a921d34729873f05be115c6828d03142e11b427387ff142a23f207ec0310b8e0246021823d01220ccc01889cd00be149c072822b05da060c3e180fd0a4e1d3436b832f11ad0bb611582ec865f27a406385f71936169433b836685db11342938549167a1d341a28e53142a1f72115c16f0a4e235c3e1844d154216ea048c32f204a02ec01889cd0456060c6828c7305da02443aa87c285db3d54281409181ca3b9c048422b8a4e05bc437822b11c108f60188043047a20144da84570a4e0bb430485030caa2a8c24d85490e9a1cfc25b85a7872a26ba176c80505d909e687485a6847b00c40218279065e060c4da84571a0a1b6428186770ce633ec67e823d1a0d1b660218279065e00c42e3c9b505db149c22685490e9a394c3b742798062010c13c82ec88af05bc47642ed93ce149c17686090a0619545518b230936171c2a442ed8a4e0bb213cc03104f2149c22b90250c12140c55186551b56171e3a687450e7e21bc0b784b7072a228a22bc44d08ad169e273868088af149c2a4874d1ca6115c29385490e9e1b7c3c144578a4e3b1c4ad8979111109e62948279204a18244298aa3137a115c2a44279889a09e22bbc44d13dd133e14e90a485db36ac3a6874f1ca61b7c3bc85e3068a222c504895c84f314a42d385770a91010e0218279224226da13cc031004e2474021827911be279a13cd0050062273413c81830666017c03b914905da05bc67d8d0519f219fc1198d0685db237417688d284f3273403b84cf05c21b6413c812b1b9214844c78135139509e688388f68087247401380310086171c84782788b8f00c42fa89cd0a4e11342e3854884f3131c4578279140d2476021910b136d237e51889ed02de0d244cf478188b61fe2021c031139a00c44888781122605bc22680428f03133c0b5c74d1b55010e59e834913a5009e01880430f02009c0b548278ba624da0b5c16b104e02fc2fb86b50bb21b0c43dc74d0dae237a413c9cd0d861d3472991af11ed17664aa85d31309009e01880430f02009c2ec86b5017e17dc3e4896b1bb21fe22ecc781008600c40b58b230bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x131623a90dc897f0d446d38b491636434472e44838ada15a433644338eaa1e72216c4550f5506568be82da82db14140ad83870949059e8028851020612a44b5803300860ffc0b381950906193c0b682530be623dc0b781831a1a1584684416d806625ac081816d02ce06544a586a9067e23dc2f18e530e1610b426382e905d910b6081896b067e178c37586df02de010c3278483095200cc0c188a91a0a3434721915f0ac614c409580870eea11247bd877f070a123c21685e90846005c58a86272136166c32d4195867e23dc2f186eb0dbe065445490811395065619f88f7008610cc09589cb0bc61bb436d86eb0e7213120b3c0431202059c0ca84be885b3ab41fb850d16fe193c211869f162a181421641958be60d140b78b3d0892193c52c8194897f010c4a583450bc61bac36f8941115e0cb40e7812b0c9e294c0cac3fb13b1059e4808345032a27942f186ed0db61bac39c8167115e195409984be832b24040ca8042898b059c32a84bf89521514883907305c218dc34186850ba213d20cac337068a178c37686bb0db61bac39c816f13ca11c40b38b3f0caa1a5440086c70256441c2459073032a0b841d786370d0617444ec416d82da12fa1fdc52d1d8e114446d420d8f9608344684103a00a040a1ccc61f0c420a062e2909a841b421c43b4103939a040c4b58033006213841fd82810e060a0410687df006213841fd8399067e1ecc262832708811316318887887331ba4006916322b21c4438487cb0b3a244a140c20d006213841fd8281103a28c2140c20d0d562402106c03109c20fec4f08273121200c427083fb0f2d054e177864f170a054c2e8806b08d232a458684c5234d040e08189cc83f71744279806b234a1a2475981b6820724e44b5895b136e07ec081820c83f7257419a8533202a02ac4c981fa841b1aa481783450a5a25742638243053e033c76387210dde394c2fb86ff0e9a0a041068549089211444fb85d10732426c30c495d966a17dc392893692b725ac2fc893882070cd40818532927300cc47b47b38e161e343d943fba05e19946e88b350c020fec2ba85cb0d0122c675f8c8311611f7e06790f48edf05e43b7476b80d61daa3ccc5d111391cb61548c828dd3138470b4695942a1496374883684c317b43ef42058e863892019c0330e5a17d44b141ad9e5e05c42a183551fd23e3434781c522423b0c1788ebb2296443c2928f4e80671a5410281ad006609843cc82498a86161403b84651d76181476186751de500ce01982611272081412481ac92732104013899482d711940b54695a02e1cb217bc69521190816130872d2216081403b892d1e360a7476a867f1aa105166c2814503d63c1c08941ad84c200cc0d6910b133904860e28f670672007485c8f6f03aa0c7c17b8120835b24e40d682610066405c3f64939835a09840198939035a0d943964939a02e24945e688988b53176c2d44717842a3bec6df4579872a38b20d6c03304c22674885803304c2267449c8f1b035a15e438b820317411c5e00380030bb61c5c6df45799fc619fc8c841ad9e4a43ac6df8579035924e6130803300ee2672455c67321fa13d2418c4df1ca9173658490ac870317341c0482d88be2bba413c451115510d621a84b08dab115406386d5106d1cb601989b683eb090c15081f520d11c0601886f98a4637246ef81da84c300cc2fa89b6815b0a841304033815a00cc4b1416b81521ab45ac8021023502b601980ad0e021be47c680c1067e0d5c0b58827017e17dc4d3889f0bce24b4294844d07e61cb2413cda3104105ae7c680c106ae072c05f85f7104214a40b5898c904324d43e3c33b01011ec67978f8d01a22dbc032817106aa150c7f48b03174d179e6fb8a051ece04f427f85e682830354068814102a23a8c13a470180661c043ccc9a7004e2112396c29f1b351c0637c824901591be6019810500661be44d6460f815617cc8cb8c24806700cc4b541279f12051c0938f50874f1aa44c44375853e3c12100ce4b110900ce05680330a860d54100824905bf010c42842019f1a3cbc7f480d10ede2dbc20a82ef0401092623284150b9617bc31140338e0600ca081c5f308ca40548ef862304921714307403385be02b41ba8033074e230419f82a30e5900ce01983a7020618c445d4103864e0cfc08184e4806702ac19a85f300651bf6021886686eb0dd44e94699848e2c4a1bac2df015a0dd4021863110c10dd619f80ab0be6119434c81170236035403985d121c236ca16fc0ad06ae0dd435484c713b60a7c16f86fd14061c0429389fd089a15243a786df140e0e9c460470188ca354427989f708a2353a37ec4e10e010b7e35480ad10ce010c16f85d511810b7e3548867053e0cfc37e8a0121021b7c38682de8dfb14a435488670086193c17482ed0e1a1c4436f87091c861524095845114a627da1bac0ad0dfa0dd41d3ce6120be028404a83a68e0320840a787008e5b14a46414701904205dc03281b28dfb02b41ba83370a22010c37e80431c96219a1bac0fb06e91bf6416863110610dd61ba89590df30cfc5604375853e0cfc1ba463d99063afc19287b0896b3cbc0b88f8d0d7e150c34781c50a462ec431e80830a2e120417bc56d082909861218260850b2484843889484bf23044ac8e25102902b64b580ad131d041635489ac815b) (q (ReplayFast.packedGroup 6 0x10c0bd852908ca252c0be80d90c9e0d44120812703fa0dcc09281f3039e06541cc41cf8c9e09045ab856d056a2c44103830505b63ac40958e9b039e1b7c3a7876503d3276435489f6832b193c64e909b05661a12092c125056e43020adc063014a0aec0b386b5073a0864263852908aa02d44a5817c816b08142a440a580c60aec0b3839d014a02d20a3c04301dd029615d8167014a03641a881471d6208fa0a3c5450baa119455e815b0d6a2d8c6558ecd028e2aea0adc64d0c8e28cc1cc40a580c60aec0b3815b0576059c05280dd15ca018c05280c102da229c07784c7043214a422a817d16ae1d2450c82ad13c905f646086a9115d05b615d839d02cd056e2fa80b482b31aa450040ef993e219a052c0630576059c1a8837b014a02d60218c9f0d6a1bf2052c0630576059c1a8837b0a8a02d40528337097e2d2486886b5098e086415580ef028e47141b990d7180a3494807821f1a6d051e7d182070b22120c416823a81df148c19b864d0c8e0b44143867b146610840ee40b58576059c1a88545014a0cdc25f86b5016a19b437484f50d0902d632686470b3628cc14b8dcd0b8a01d42b040a580c60aec0b3835106f63e340f58e59043215046558a8d016a2afc636845f1da5018e15d816700c602940ac85b50062071419a82450c9e0d4407780db01ba051c164826b02b61e848e2415b9dde056c655802b03de1414507414781ba036c0a387a1231d051e19a8245234210bc0a341598576059c5c580a4828f0cd41228351038a03bc06d80dd163645a47c480151cd9029605282de824f147c23c8147024e16dc25240a58576059c031851f0c9e0d440e2816d014a03640bd846505ae09fc05e8f8903e607f4282850906e605f425081590cd20b1c79f8dcd21fa19d43ea8621084e0a2408a8dad179e12720bec6770cfe188c324909a817b07141a8864f01b205ec16b846504fe252c8608a8d1576085405e41598a3e474c8ea8195085102960b680630a3e0aec0b3864f06a207140528159163642847c48479028e049c74d81e9094a19fc583838508320f4c31141598a3e0e1c0ad871b094a32ac7cd40a58576059c1a881eb0576059c031864f02da02941a88f9302b2049c0fe804d07b5056615d816700c6193c0b680a51f260d44860824b0626071433f822102b22aec132861b051205f2110c0b51ab6367427b8c20814b147c1c3815b0e3602920b6c2bb02ce018c28f864f06a205b406c826303e6141411082d3163a3ac41ec42218576059c2a2806302da03641a8864f0482098c7c481fd06e607cc232817b09ce0acc2f7905d21361f7458e88ab1d620882159c507016246dc65a42638576059c031816d06a2193c06c824102f64304182865b056607f4783804d1b71065623b909a82db147c327835102da05645a482630b9a0b6c8608927057105b628f864f06a213140ca8f8903de05b46d241958a3e0d446558a8d032a02d41898305163a42b485489271cb6190c21844c589ae131451545e3932e36822dbc92709320b6a2c3d0ef0e9d0b161bf846107cd09fe28f82c5059a0994493827f094913de16282cd04ca2d3216bc51f070e056c65582b9a1a6129215bc305056d090628f838702b619443038241094a11dc35c417b89ae13140bd42b796220b5c2418af8832b13dc58d8479028e0652120c38702b642fc86d423b89ea1a02077c24509ed018e03182de814b0d4465581ea80cf3d646dc406381de175423282bb02ce03645c583510482018c03382871d620c4c18282b91f4e2d8a033c06700e6439c8bf907880cf1194052811680c7090407784650576059c06c83510ba2019c031817b04760a1c0fe82b70b0e0a5430e8f5907ce109c08b45878576059c14382b71f1e10e215bc677056e166a11dc2bb02ce03bc12085d508ca03645c583510b0e08ec75845878c8e166a143c64d0c8e19ec519862084830aec0b380ef047f0364232811884770c4c1828b1d0bc642a449385b681eb11543fc40ef8576059c5c580ef00ea166c8178587050d03be2a28c17047e03bc2a0823a81df0aec0b380f506a239640f780ef1eea0f6a11fcd5b0ba208fc6ce423b89ea365a07ac2bb02ce2e2c11d83370dd201d42a2869f0576059c5c5823b066e1ba427a8b490b9a0d441208e830d8e03d46d887f68dd3166c7628647056a42a2363c54508be13d42b088430b8a185463c8ae11b9a191c588423b8d3e0aec0b38b8b1ad6356c11d8287182d1a7e41880751ad6356c11d8c168b3b319c5fe84af18a50fbe1f783f11d06249c8c845618a8a15822c3c33721ad158627a8586850f0d4403a90eb216e44ec22f81ef1b4a13ec283856081df03746ad8351038a36740778233050e0b2469a45318cf20b6a27bc351218207aa1ecc59d1bfd08861ec822120210f6670083d9186d0ae6011917282fb3fbc15c91331c0105ee06c835109ee05f40bd8e5d160614c2336c48316220c4c15a8c9d052d173619b80db01ba2cbc2e6465b86260c1416b460786260c1487142d785ae2c42059c18f0165178e87190e48b6f02c40f945b586a207141228a43066a1ddc563459d90ea31a22cdc45f0816426c4168d3083fb07f485e43738c0e0dca2b1c3131fa109061208fa30b6d049618981248873333471b84391c711586012842a887710ec21c8e3d0b6a38da298c24b1625) (ReplayFast.packedGroup 6 0x13ec283817502e21e2c4d18149001d006e13289510036099411b823b210e09941008237846e283411f80330646099400d89cd0a4e0a1c3eb891b067e0a9c56b4287850e421c4488bad0ba50a1e29387e5067e0a7c31e426584ca283411b4265846e2734361874f0dbe22a4879825f8d6a00ca120c029112d08fe35a8237847e23344548237050e097c132852b04810a1e00d8237101d08fe4548237047e421c4a84265a10e24f211fc23f046e006c11d423f939a149c4548237047e097c120c3430481097e8438952847f149c4548237003600a440887ef06860b8c2b94237803622a411f823721e61b7c3a786c3139a23345908800846f097c11b42638fda421c492425f80521fac29580292112248a11bc029046e1b7c3a7825f119a2c84401425f805208dc36f874f0d86273211fc8a9003608fc12f813905c6184212fc3430a56090401487d1068614ac396423f805208dc11f86df0e1a1d3c590843e848311541579198847f00a43f99087125d08de87987f31c4a24ba114c5290a96089e3ac871315e5006e114822700363e340688f2f16de019435f82370f620a1a11bca550f62259c4998b83138508a645e822780363e340688f2f16de019452a80330d7e151411390f30dbe1c343a786c30bb21ec44b78264844f006c35f88bf00361ec4131401b8036272a100d0171159006e00d8201202e00cc87986df0e9e1c344db87050b15080680b801b115e230410088948037037406c8529047e089c114801b04be08da113c23f16c605c40ba850f0a52036406e822704820adc15982b9152a43ca15cc0291d5624aa15bc9c505671b0c3a786df2336044211fcb6302e205d406c80dd044e08fa143c545035a2792132c1ad13bd098e2948f2f02d23e3406088bb049711341f985470e9a1b5c39f8445177e285a11bc029119a26aa00dc5290496098c1328287089a04e423881bf08a225f427287910f261b7c39c90910d763fec246848b07ea10d431c863b003608da143c68d027211c40df85470e9a1d3c39a86df0e723fec24584010af625f2132c24b0a5209943a7854704ff11344fe42658dbe27f47fe895884c7037406c825f8232044422480870a8e1d0c7fd424b88e214a4014803301ba036408c84490a8e1d3c125909107e62632125c0291359090612089b90a56097c014824b1362098c49f82f7122d098e84a852b037e3ff436e86e70f1a1a6c34e86550a561a344b984f908de125a12fc0290496143c4ef893f152a3ff2125c0330a1e2662120c9ed0052262c346852713620b04498423f8a520464088844908d2021c2a3874f0e52229420688a28477405c3ff423786f21964360423583ee133a114c0dd16c603640ba8171044f2c0c6fa42219b9a1772103c2ef0ef106c63a787590dbe1c4c2e9918280530aec014803303620814103810312d61b0c3ac87130ba62402103c1b1057600a401988d0840b405c06941b1805217e44b5419d985229820a5c7590e2628b204cc45d137d00a601488f701a602640a58337033a416c82f809501420bbc4db83410362018458490d4836346240d8419d83f6067449b41fb81a606ae80b89b6833b0c9478682ad0ff1026649b8029035621dc0d5819d0052034c3e5905b1202026448982a903f502661a986090a52152c3a786df140e026448441fb8a560d0c45841ab8356034c82d88af064a07ca0d5c32d035607ce1548f0c8357034c82d89b6834b11a40fd419d833a06941ce91d9128106960ce852d0a961d643898adf21120e7445041a196ba250a0cec02910ee421c01488d0829f421c450413f97261fe2092c4550f95022602390c68053034c01480dd05de2d8c0ba817106a2036404481bb029e07f2044c0d3005203741778b6306a203640d090c1060a022206ecb6302ea05c406c835100ca07f2044d0c10ac60442014c6b506a2034c0448f0120be052c73084fb1cb23be4790802905de3ea40dd86791e210226069820701ba02241a8908b05de08143268fd91ad634d411b821d1b3a3e946a340dd827e053c0ce8da48113081c06983512116049429484f3034a3b440f5854b01ba1d3c36f80d3035613cc1778dbb14ee0b6c0f9867915fa0222103c0d306a204941778529040e06ec0dc813f029e05d458d81fc840f13cc2a5874f0dbe07cc1038d6b182e08a411a85c50b96351c69a8fcd042d081e7888db9124e3a0c1f441f3900e11540f9420585b6008c1038fa309061a1a0f9c25f128e3cec4ec41cf8eba278a092d05b01a72144031c1250576059c0218063066a091480a4063824a010c031800d030605b403181250a66034c15d8167164617cc7628a3103d201d40b7805d17e9034e0218125066a0aec0b3824500c64054299800d0306034c0b78d10824b049416f419593aa212a05ec0bd1aa105660ac89e4824b049415d8167032a1c0c0e740b588ba02d20e7c39d136d06561a986090a062c3c331909b0c163cd47c8417b8ff20aac49b415b93a6049e83889cc824b034c09283410a5a152c3ac8713145a24da092c16d136d034e03188f681332c3c2328398810b092c06983f90132021205ecd3f044e0f1c10d8fdb1a59029614682891d620462031c2bb02ce018c052839d0d6a2e2c0a340a580c6029415d81670d6a056c1ce80ef0086049405e8b62824b018c05282bb02ce1ad40ad839d01de))) (q (q (ReplayFast.packedGroup 6 0x1c44384854a81f70b8c46c40dd88ca1824281865f0731019600d806501ba0ae407d81a110010ae63dc81a110e1037603280dd04d347643fc40dd81ba01940d8801b210e231a0d8c01b0f95037603280dd0f7a06860628cae81bb006c03287af005221b459087590e2603720a7c801210e068207dc8c9210e1f12032c14f00ca03ec0d881f393c21aac4ba40fb829e019407d81b1015f02bc0a0c975028227620d8c1b104d203ea0d8c2b900ca06c40e782d30036240c4a081f30a9a1d3c36f8a0713c107ce224824b09361b740f941cf839e13344f142d380ca22ba15cc1b10036019443882019192224c47d41b180ca03ec0d8894108ca006c481820104cb02bc22889d8840315343a786df04c906c60148065113203ec05788270401053e15b8065829e01940d882b905a61aac449892085a725f416981411d8e2514375806b08d21b7c533915e85a73ad44be42b9836201940a782b911063ad444741b180ca053c00d81b105a6006c17b8b83118d0bde44988c285a7053c00d88f0836321a4439886b036225ba15cc6ab11290ace7638d9512fd0a1e4bb8aeb13e5019607d806504d31c74126814b8c1213ac352850509f63e442e590990c35019650e8064825325bc4724065829e04a41348287029625344b7832700361d643898064829714b475589f10a5a052c6fe4287805224b42968029056509a60a7812905a622da094c01b00520a1c47488d10a5209a42a6874f0eb21c4c09441bf88a22412094c6df22be390c0df8a070252242a11fc8c5140e23920a7c0fb029e119405784eb0972333471c843908760e7a0a7c0fb057208fc057852d08ca053c36f874f0a9a1b74729878d08a236544e042d788a22da211fc0fb047e0ae2169c52d0052225c6fe87590e262bcc43f42c988a215e215cc465003614a4143814f0dbe1d3c2a680af04d31144477425589d2398a0a0c345019e11441b540fb81f6279407d814100520adc296854b0e9e1b7c12a88ae828303ec15b852d0a961d3c36f8029115e43cc49291c1010e00a4232885d01f6249415b852d0a961d3c36f8141022a09a403584510f490ade00d890084ab0adc15c40fb84aa08fc07d81cd12a20c9c20942c18d5625aa120c22712dd08fe442852d0a96089c120414b8682052a0f9c06b14ce47020bac01b03e5050600d802902ea08fc16081410a5a0af62a5874f0dbe0af20a0c8e302821b7c3a784e10d8623fa160c23f115d0af615b893d057343cc49242b7940e459c4ee8139132908fe0ba8255056e0d04296823e856f14b40148241039a0ace2a5874f0dbe281c4d34255803607cc12a8287803621da0f9c02911d105d601481f308ca14a42a5874f0dbe0a1c0ba88ae850f2264492826594da470211bcec712d507ce0f9852d08ca08dc45441f383e6006c43b82558452233c1be90f283e709542968465046e0954014887d01f703ec0f94255803600a443684650a5208da125ce530f1a365211fc32305c628a211bc54b0e9e1b7c0a742019102119442e91c682eb29b40e8414f94da457a0a0c87121e623f206ecaf310d1019657982e323162364469401b81ba006c03284eb05e2053a032c0dd06aa150c032801b0282311c03280dd00520cec0a08201223a05d42c242019f1a03720fecb8d1d1505d61aa868f038a3bdc05f414f99ae10520a0c6b501bb03740ba801b01ba27342a081771e5239440a081fd08aa19542bf814f126107f60fe806502ba07f400d80dd00ca27342a081771e52195426c847509920e4c0a0852b211a0304845850f067a1a6c3ca86bd088e17fc3fd87e282eb23344e6414180ca07f406e89cd00361ff472881750a520504443417581ba273400d8e5102ea421c46041fd803603744e68177038a147c23a854108fa17a41fb874681bb037449b41cd8052248a06ec0dd13a6073422a801b12523cec4db41cd80ca1fe20d6c4eb029a148478a849f0c9632220bac0651029050601487db129e24bc691854c81bb037422a901701ba05040148959125a195c4a0414181ba115406e8527210a22a206ec0dd00ca1f62094c3290d1a0d0c44d8e4711b1037680b802900ca20540e680dd00ca03d206ec8010a4e15343ac87130e9e1b7c3468343113623643db81bf22ce470412a82ff057a1fc2042c4e914fd01960428f2f1f1a03445b78065003603746e080290a8a04a40a04151867e08da0a0c1ad0f8d04a63d8808481bb423406a80d102a205dc26c8d3d0251021649b808513a606ac06e8e4b12d5037600d8351090e2d8c06c814901ba141427d817502e213ac0888817000a07f2057c4eb00d602ba042cda3003613ac0428201202e11940a089b7238608fc4e64141a11642341858140847f08fc7258936847f149c4608959046f0a7c641420189d602144b5412988ea1e8a042c48716c60214282817502e221ea00dc9cb02521afc4e68527003604a47978f8d040205a4060824b138d08066d1801d096904a64e98129040214ac11b896a8403274c100801b06a21fe411f8fd3136d08fe29580290686061c75f823b855a24da094c01b13a60804094823b06ca00747e7423b86ca2004094c01d0a5600a41a181870ff2105c75f401da25200740b88bdd16dd00761a88da503de04f400e85050251080600d85291b46080411bc9c7089a15ec4e9420192d605262438b6301b2) (ReplayFast.packedGroup 6 0x4584526854d0e9a1d3c72986df1c82457c721801900f201ec00086c880cf006c59182b308920c640d28115056500f600d803d057a006c01e824500ce033403581cd044e033403580a302220d0412682e10a5a054c2a681b585c611344d341538e9a1d3c72986df1c82390c0b4812b02a5033601e80670146033408ac44d10110336296811122c21534060874f0dbe457c0438117022214b42a687590e263b64170874f0dbe390c095915f010e1d347298e4102d24584060801b036a138425b80cd1f56184c2f140cd8a5a04442a6874f0dbe006c12281cb0bca1ea418080cc807b019c051801b007a0a1c22482c1015701ac05585f30ba21e6408a861d00963e3c254810312690b060518067007a0adc00d4287822214b400d854d0e9a1d3c3ac8e530dbe1c4c7208e431db205a409582e102a60ada01ec2b308920c64143806b09e600f2143c287056714b42a6827f8e9a394c11b415380d62e22033c01b00ce054c335893482a70acc03380a305ee112418c815300d6174417f879882a7054c17b84eb02220c9c1af82e3215e1c2c2f0827e8567019c254801b020624d40518067056613ac03582c108920c6401ec5d100790ace16084a902060444193835f05c642bc159870a80cf028c17b844900ce006c1a9c51f015617cc49a8ead0a1a1452033c0a305ee112418c835300d61744033879886a704445c2835305c60d7e226845113410d4e193852d03430684857431986820444193852d05c2457483a91b885ef13ac29681110a9a1d343a787591ca61b7c3898e411c86356476c428788a2113414342b39ca61e3422682b2858314b4088854d0e9a1d3c3ac8e530dbe1c4c7208e431db205a409582e119522e1417182c081ef1b0c48740a381ee028a113c3351486413207bc01b01ee23da0d2c1a5213d028e051801b012e23da0d2c06b039a0ddc0d240a38146006c15d822712d604444808327101a1ecc22040a3803624d418c890100360d7c03581cd09e61744234811b06a6028c17b435f893615aa18cc11123860d7c2948319065a05d42a6435f8222006c113832d06d90c664b5831911d50d4e08c811b01a203540518b6f0f850cb619387590e263af20dfc44d037d0c9686081b285830b044d343198c622392189c9cd119a23da066c52b0d41032621e80cd01921cd435b84ad0c5211ca088c01b115228bc05386cb0236044422480c106260c941b5834506322592194c66509c21eec59a43258626006c45485e706322402189c01b1152179c0538a2f0236112408880c122c223da17fce831b71025e20a8f8d1e5e035406885f102e22dbc04b905885ef0e4454e8efc85a73a0c57d42bd8be6309413280ab1f55054e33581528573179c3e4423f800608fa15bc4650c1d0a6e199870084cb24d442e426386661be212ac5690535094e129801a80c7062c03141678576059a081c2bb0205027e04f8698804f0ffc01340438316010a126c3271765092e26b83a88483071c7e5423f800e3a8a114c3d50831089e07b803281f7115407d4139865604e2106c1f7135104e609c82008037405c00d42018a5a161c2a541cf8a5e1d3200dc01b136d07362e888b8825301ac234812880cb085c5d0401b926e019400d8325089a0aa48ed401b80ca006c014824111d1053e295814e80cb01944e341b1867e23720bac44d1211044e03584690ba222747ab811280cb01944db40fb88be34aa032c0fb0052061c0ba8341125a01943858ebc80cb394c03280fb00362e4c468406581f601943ec40fb81f62e6c03287f882a30aa41a083252166476c125870a829f0d0c51440fb80ca06c422a8029003623a429482270a990196032894100ca00a442e80fb1339035e28883050d5a04f489480a901ae0542032c0650a220c14356813d225202a436285230036053c1a081510182035c1b584490ed6046c030903f01d10546589800f00c204420a7c01b11a2006c014885d11d203ee0fb8d34815f2c4c3c1811280cb019400d80fb02a202bc100814f03e6052e1a986090a06052c331824d15c1019600d80fb02a202bc10080650182073c1a48580829f02bc07d852902a200a415e40af8036019401480af01ca3b8c0e6814f06760d4c2818b051dea1c8c0a541cd815e019400d913d1e0603ec0a881cd1dc600a40b28c8519ce04e4106414f815e03ec0a8814f047d02be11f80fb045202bc06e806501f608fc11480c113da0d24132836a845308fc07d852902a20194060802904aa267411489e484ab03ec0a880650182095406e89ec84ab00a436686eb0dbe20e44ce423f81f60ada114d0f30dba25d47298b52841b1ffc045893c839b00a4131415181f622ba094c5d109e60fba07dc12911520544296806501820d040f28e530e163b648ec80fb00520b8c3e8412982a222a4296806501820d040f28e530e1604a20a8c01b041a03ee454806502a203ea094c3270251054629680c106820794729870b1db2054417181cc82a30d04193852d01820794729870b02530aa41af40fb915203ec00d88c7003604a4579870d0dbe281c4844129805208fc3a1812881f722a407d815102eb006c468415192d614a40a840fb9152037400d80290a5205d446280fb0e1a1c4436f87091c86457c879854d0256021c467845104aa232a07dc01b11a600a4462832701f505d611481748343)) (q (ReplayFast.packedGroup 6 0x61437588bb222e27e2051c0191399024603080350032279c59a86010b862404457897511aa2792030c03500320184054851106020a64065890f130a044c1fd89f480c3040c347806113f6243c4c2852d0aed0186270853f0cca374459a829901223ebc3008301200e132c502824103b63a1c23d91490f1615d403085cb1741024614c83010a7e05cc0bc878b03b6075427e819f034a0ca201ac019141a273200cc019202e05b400c9017006a24d416f40358032405c01a852701ae0514094801901461ed4048414b82de0d9a048c09105ce263a048c98f012205bc47b4145806a22a2094c019023b405c4284115912a0a7444240a38146006480b803510a223dc0b788a906ce263a051c019202e028c03b821305be099405e40d78892119402180d70a91033684d80cc81d33b1c41940bd817a19fc76a40d78e9e1b7c0ca40cd8c3e188c3008382815f16ec04085c880970e847ef804b03d5006600c89d6810304c409a88ac8033006401a808101a602bc1a0824d022a24d442891af1ca61c2c06691cb131d033644a889f10b62212057c0d3019a03744578857133a1f844ba408181ae006401a80af02ce01ac0748115126a0cec040882511ba3554468411580320b7a074c81f10ee208402140d7806a0064057816701ae24d419d88ed010324d404040d7803203360218856815f1ad406e80cc80d700cc4744067860a2b8200cc019006a019c035807b01ba04a42938341020a394c3a6854908a226fa035c0dd015d019e00c807b01ba019c06b85d100d613cc3cc8d191d0e249c5d040d781ba276404bc3fb12c901ee06e846506a601ea033c0350032037404b40198032140c3048aa30caa052c08a81988033035c00c811d00ce03a209ec527136215dc4b2411d81ae04a4074410583ca033c4b540fd910a07dc44f401981ae12a400c80e908d2174403584f30f322a8c1f885bf222a3e3a00cc0d70252077c2938115003103a6293811504fe152206bc0d70d6a18245918aa3037e00d429388770516242204bc0971201019e23485d1154616fc03340d7806a02be47b80978066025c15d87c6806b00d406b84a9015e059c07480a920a6148c232893501de131c07e8105030e0e9c172829f05da2474386870f14621ce436d81450a221ab40ac8301025611c4245819706de05a441f842a81fb02bc01a80e901ae414c0b3899d126a131c132828312e903a60218851015f00d438181aa806b00d40b580d7015e03a407e411790761c9441740fd806a035c0578465015204740b384a90a8a13d407e82c9137d03a609e84650152286c08b815301d104f62e8846501523a6c1bf84e71d920b1402290971efd0476288830306020c140658cb921d23adc46b40fd873e404c2b8856920a902be01a8465015212a489485110d5a0c04182813d015e032c0898f5705ae26fa065c663205900d606b80350196010c412883b10c20fec13d885e8197035c01a8167100a12a420a8f2f0572172c58f8cab05e6080c3b0403581ae00d4035820708d217440e691a51d0e3e845d0403581ae00d474981d909d605347a18625028e0c0404a80a11e1e141423c86a31d9e003c03081bb0cea2e8201ac11501fa035c29380198a921d343a787531ca61b5c39f87290e721c9c11b88dd121a2424483847106e210341f98693072a12cc258903b0912122c1df8019088617ec2fe811d006a15f431380cb0d6503f629384a9017e150c1aa8f2f0b0a3e342fb86051fd205a40b8865501821e2c089811501f9073e0fb867c8293149c2a48af1039d035e06b8149049b037416f414981ae182455180d70c121a9427d8507029214142818655022a051c0ccc5270a921d3439f89cb1ffe26fa0a4c0a908ca1b14894876b085640f430f4147835a3d0a06bc0d70292017c25480ef0d96093426384b703d20e541548d4c81af052402f80ef01ae017c254814901de09340f484b70d96051c51881c1033205640ec84eb029a3d0c1808305059202840878b39064906664f089ed08e20fcc293868d0e0e1cbc3a08198849b01ac2348be30b463d5c50e419988e21a4c1ca869722a505260a4819900be018c4ce41998292010c0a3805f146227b40b78a850dda1b6c1739107033204d402a805d13ca3a6c4ec414980c604140a3805f05ca0c8c03180431462247449a82a9098d051e02f814914aa03640a340d581aa089c031898e828b144418086ad01520512113c0d50156089c126880502d60374398852705ca0c8c527825311b9089e06a80ab049a414c12880d9044e02ac126825101b2414c06a84c301aa02ac126825101b230d415d8a4f11a2099413b82a91b790946055824d20a603542938511064209444f6898905ca094e19f8a2884a30934055905301aa094439b897484a302ac288832105ca053a126c0d5177622a2113c9ed149e244a0f9ca8d226e094206cc0d911bd072e03c885682a702a423288df007e046a0a0c0cf22b9044603c882481ab01e442840cd80862092055c07905bd028e06a8dbf0082046203cd017000300044db403d814601e400d803d08c201ea051c01b00f211941a94079800207cc051406780a218142118278807b028c0a08001803600f459182530222028c01e806707fe006c000844900f201ee05582b680f3028c1298111007a019c1ff801b000211241a940018a5a) (ReplayFast.packedGroup 6 0x21489082bb010a0ccc29181030122014c04c89cd202e02dc41780fb0a563cac46840fb91a614b479540b78122405c05b810d003207dc06fc057180203ec03a40b78122405c029801903ee041402b8c0100ea3d8426f80df196502660488099202e044c41780b711a1044e0fa8090821b02441508cad1049026680b810500a6026404841039e1e3f940ee4099816e244a042c8a9010a006404c89cd119a14cc0488103019a1b8436d80d71075041602988668207233406686e30df6040c09886e10db6349a081c32b105e022c11a40999152405c048809902063cb44bd845d00c220ea081d017012203a605680cc8133405c04880e91e5a214404c806081d3033437086db179a02d606b882e810b024400c8085016a14cc07488dd112a024402980cd0dba394c881898881d30aec074881f10ee03f429682a50c8211248a68d2481d3033436e86e11ca61b6c5d5882501af04c469340cd9c4a282441740b5816a237444a8053019a0d248e5883a819b052c41e40b5812202d440f8877016f05bc53090cd1f0502d647b87e110a1021604880530032021429980b711ba02d444a40b7816e22a2061ce2521e6254205bc8f701222eac37586df1c4a24da042c085112a030c05b80908187014c04288dd012202d64b68f33124102160488085016a21dc2928a60816b02dc29380c311a2243413380b50c6e473448340c3833a298438f8950810b22a40488085016f0cc488485f3061a09c404381d1015b1b7c3a78836810b024400c89370a4e067405685df010a02d4483409f88a2027a054c0190f55029606787e6813f006440340978a42451a035c45500c3149c4bc405380a6018400c9017114d019e136826f0b32091c015841d016d014e00c87f900c209541a780530c12019c7a3405380c231d44e6805300d6060c47b8061003240940728097098220ca04bc0c3193205bc40c819d105101ae03082f100d601841158c75139a014c04b891508aa031444482ab0e91025e1158937033a22a2035c05300c208ac46e801912bd014e0308333069e0954035852100a6140c30486a50ef6197c33a861b0a0a0a4c33b854e80a7018451f8c7500d614a44e6805305be25ac47b913f0dda1b6c04b816f1f05025e22a882905421dc402a805b1d362122029c01900c203940358c75069e28fc12a81831d9e0b7c04f8f2d15d23a3c1cf805280d701841998a3f04aa01ac28186090ef6197c33a861b21360b7a035c061147e01ac0308c75139a20dc3a68e5311ba1a54074406b80c214a451f8455111a23cc3c2882480c3018400c88a7136e0244030806b164623dc4288769126d01ae00c80e500d6025c006823b1941025e030806b139a060c64c8a3b107605bc46e406b818e3b6a030c01900c20034838866509c204ec04b82bb00d5025e59a86011ba214fc2e885cb16c20ca2035c6811fda3b52030c061014a01ac20a80970d6a02444b282a5135e016c36a40978ad2117c279838080d7273415d80971646140c30486a50c1a197c27d806a812f006407288f7012217b422a8ca5012e117c4d740a5814a1ad400c809112d603d41578ba9015101ae283909b041601ac2e5861908be404c00c80cd012224c42d389af018a07dc02d8cb11cea306a066c8f9039e2322052c0611eb6029447b406180c22734293884d003202f42a4874f0dbe22a4048850b138d02f622a815c814b006405287f881530c8c1718762814b0c8c4b582e306b9018603086b51646006447b817b012226dc1a089c7165624da051ce5311ee26dc00c813e80c300644e680610146029400c80a8814b0aec00c83fd036a0292054c78112f9029600c83fd064605741ae81748147149c05188dd0a9204f41a0874d1ca60412051c8f7111a024600c87f880c3070c34782bb082a150c2c2835503de15b42e588e7154e2cec7c6817121e200140418f430c5e0c7c28b833903a61f3c1018d2519aa0184858407b9e1e3f940eb406b8c1a08847c840619f262ebc6fd8c33047236da013c81f10be009c43140198032028c80b803101a6018449a892d0032028c80b803101a60994030807705c2414c44f884500d602448b3406b8146006480b803120a6034c132806100d624d403b80bd108a227c232812b0266083426b84d5047e3ed4097406b81a6211444f807b1a5a04cc26b89a880c3018400c901701a6028c018826520a601ac1738a090262024637086db01a602440b084d703360154097409199a63354118819a80f734b466984d702c101ae08e801880c3028c00c901700621194069826520a624d407e80771a4a34b405e81150cfe0d2c0528620806b033449a865f0b4a17dc4b4895504860a7437888f4804f1144520401993ae009c00c8126804f00d400c8103004e25ac03589ab00622cd449a85f7133a1c944964027806a006408180270062283459a89350bee26dc47b89370e4a25aa013c0350032040c432802713ce0b944c289fb126a2554176870b0e1a394c36f8ec71412243c0b588be806b0064081803512d601ac4d58345166a17dc4ce80cf1d8e061437789a70dfe01ec1ba892c806b018401a8091014614fc3328b350bee18042e180a900f623dc4b580d71d8e1bac36f90f30e4a254206bc725110902a627080d70a5a02a444a897d130211340f1810c81af24340ba8877019714a452040a99d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x3400c8029003a034c0008e49067e14cc2938c8310ed017e01e8019003a034c00087cb00a7006401e801d01a60004042400d92d6014419f8019007a00a400e80d3000214cc293800d00a60a9c02f85971212243407b8ebf08e21d3417d82f92089017e00c86a7138d014e4b58019003a00f406980010f961aac4054051803a006401e80d30002022a01ec98f0063006401e809105ca00c428188591ad500c601e8043031600c415d801d0d1e01440e28355017e283445385851e5e180449a81f280a302440188019007a014c561870d0e221b7c3848a0910ee14b402f403d807a00640288a0d114e089c4324051807a1ad40488031003a006400087f91152157c1968b20807b00f400c805100f202ac11380dd057624d404b4051803a014400c801b16460394657809d013f1f2c06388dc813b006400d8b23010b03946578061818a029201ec01d00320184042803d10ad021600e808500c3007400c8b2300c100c604e8019006202ac06e816b012200640298ac30e221c24294805e813b006401880ab057624d406e822702d601e40488097904a045c43285f7166900c604b803101220064051801b013e234441287cb055a010c1728361013a1c44483870916e9027e00c801b0a5a027c4178b9b0f55028e048832300323924591853300a6149c05187cb1212237422d88b481470064134409f86460b9452786af1ce22732018c2bb0032027c29f8665001a00c400d8523166a0a64180871506c63e5c77f81630246132c26884df1ed1027e4e680910032027c00d80a3003215146cb84f508be363c2168a4f0249028e00c801b05bd027e04889cd1c92149c5918323003202f4029854d1d821d34729813f0f960a9c46e4097914e0d542a182bb0d1e006400d8f7d0241024600e89b6811703946578261019e2402042c801003220d2035c0191c92006a030c01b10ad00c600c8031001a006a02fc0190a95014e1a081b080a3006442b841f0f5500d600c9053015500764028019006a007412480aa803b00d400e88a6806b31d412a80510032014c05580d508ca037401a4053803a31d40288019139a3ce40728183195e3444219816f11c22eec437405180324094014401d8032409400d4019803a00644eb401d80a2007447b40518122115429681df00321524051874c804f14945d54019840a00644c7401d84be00660298051004e056400e80ef0032086422a85290f0900760138053010a01440ac805f09e601ac0be801d00c228c200ec019043211541a8801d2116027c4e683f315da0522030c01900a60182035c5290032014c10c84551481017e042802700a601440ac81e900be00642a2806b14620d4400e908b009611b416b89cc80d70064029802700c3086441b874d1ca62e4c88189ec80bf0064029821908ba032c0be4027810a0d2c02882bb0032405c01381c30666024402f89cd0a6600c4291810300c2174426f845f0b36188434886610d0218b418f8289012d018615d83330206448404584550a521e1402b8455106e1d4c3a886d30db6349c09581dd010e040408380c5119d017e80b8027224202440358850804f405c0428051057600640488061139a14cc01880270ba2117c8a686210816017c04b40278576058400c8075004e03f4294881f00ae22f409a878517d211248a6402781861b8436d852901ae009a030c08506964424030409788aa2b6202fc28d1d3e085c77680ec80a3017c029809701de0144021809d03d2006410c8059010a30d42638521057601d40fb807b1801025e029805f00a2021400c84eb015200347be8339186a24445188097013e021c05680190432116c2e880c50e561972056c339012e026c3d08c35048a05342758521057606b4187847708f2128c2d9817f1f62437c0788211209d02a6029805f098e13ac00c821905760f7479b409f84e62782045c01900ea20bc42f81f70556294202fc08500be0142035c69511ed014604280530032022c1ab8323043205f4028853300d60064299835704321aa4275809f015a0e9204fc019001a0d5c10c85f31d8a07a425b8395055e37ca045c05300320144299808b043205f404f806b80d603ba04fc05300320864275809f13c202b45e5409f80a6006410c80850a6600342f98ec503d2115425b8395106e37cc3a787530dbe1c9c0e88def010e03e409583bf06de07f2045d02301090146029805102fa006410c84c7015a3892028c0850576006403089cd016e00c402887bd103e135c04f80fd07ba01d402b8c1c80a3021402880cd0dc61b8436986db016a0214018809f00a2022c22a810720fa217a04fc59b0c8a430a028c031015214a44bc8449013e102c2e88051218502de4548085139a02dc19580df01220f5c36e8e5322060c4a06fc15b010902de26c834b1ec60bc418280b70b961714125860315c102de34586890c56192c8918a4880c3405c45480e900321ef405480f500c1014602890e8813b174422f8e9b06fe139c75383e7008a0274764909721f1021604286a900a6274a042c085136d026680b883a810b0214021811c810b02dc04c8921010a148c19980910576006408181f701be098c6e483651d0220ec02b87171801037e05b809911ba0aec04283330a46040c048801903ee03ec06f883a81f7024415580851fa63a0419e808716b502de72480848133) (ReplayFast.packedGroup 6 0x51e1e189be828b0eec4df405b80b626fa0a0c459137d04fe22589be827b0ee44df413b876e26fa09cc3b5137d04de1d989be826b0ec44df4133875e26fa098c3ad137d04be1d589be825b0ef44df4127824e38d2024c1570091020604085ba812f3f1c04b406b8b1201aa04fc6f715e902762c48852813326fc04e8eaf01310186030809e80030aa415180008253198481c41279a4212bc71d40cf8a72033a02cc059137d049622989be824302ac7eb862081670aac157893a80e706cc059400b800e002c03940cd819a26fa08ec58f1dbd045e1ca89be81b70d4437980db096e3c64823408183160202066c0cd20ee30e41d98e0280bb01744df4115810a0e3a089c3e9137d04467fb801081570fac05589be821b38ac4df410786e226fa041c0831f3104161cd868881a732840698cfa82070bcc603408b8be6022a07ec5db16d503ee26d865281ef13f42aa40f5873e15c42b780b5874200240058bc4816702d44284091960202cc04840f18a0e1562029c2e905ce014a077c38d23ce0e2a074c4dd0365037e79780471f19037601e829081b71bcc1d140d99a02063466d40d786b6271206ac16109223fd2057c0d51ac90206057808111310356269802f1cad034e28e8d451595033e3b38558819b381470683af1879032e2e285cb0ded023e046808f110903260648ddd043e3712064c239045a36a2063c3d11da1030e2e38f0b108102fe1808bda815702ac51e83c91521021e2428086817b341c0c68ce080f33f1416e858f00f102de17489b0816b337c607818d1a0902b637a8fb90016000c0dc81b305de0592055ca3d01560ee41d58c548157312c1d98e1c815309d47bc40a38c9e395a04ec2b1186502666198df3076a37ea04bd1770b9d02465808bf50326333a045c4630c45021e54c8a11031a2ada042c5890b1e188a03cc02f072101ae1ef8edc80c709bc02fc4631d410006000891e80af00044c340538002266a028cb870ed9012629e8789144e167a021c2e90fe900f61808f9e807314745224035883a3f1a019d003002100c652d857480530044278801d116615742828463028e3d2c4df89cb1322271a013c9e113ca27641ca83711c3500762778c1e80373de40f78301158900660008812802300044e8400d93d6000600c8011000200a40698335048a01e40518527001a07141a88ab114862e2c5198e7b052e012406d801b00860074043915f017a420a00ec245066a0c7401c826a803707ec000400d91ee0004069801900f2004482d8269136d00064c780110032006c000801d0a5600342a5874f0dbe282400c80791046035455e884e801b000400d8027001a00443da886e80030004021852d0382006419581390402152c09b812d00621d32000c019003601e4006800100be0cac100813110cd00c63c68e530d1a1b3429b906101921e7a013c01d0a56006400d8079006200d42a5401d8032006c019801d0032009a00ec37d1411006e00c801b003a14ac021854b0e9e1b7c5048850803b006c02880328037004400c801b01460914361874d007a014c1a5801c80a7006405180430d8600f44db834306590146000801910ce205422a85bc808700344544035801a025c40d4033801a017a018c323001a00640a782e50c6500761988b81205623da006c03300c6263c00e80330022010c61a803101b2003486287110e120d0c295835700322c84048400d85ca0034294800100322564197854a806300d400e803300a214ac1a18030806b00cc00c852d003a0b9419181a0803b00744db912111ed007601a801d007900d64db80350ff100ce42880330022006400d8f7d11ed00ce035803300322d740e080a3003200045118455018a2c8417e81e10e9a014c1f989c880a71b5c29387350956370a019c0110ff2006403c803301560364412403380321fe403c80ab0066014c0088c3502a220ba029c0190ff200d40e5403380321fe4013c07900a5004600c80110066022c04c8057004e03ac0428bbb0a660a12013c0270132010c00880330576006404e8d5b04ca3c6c69a821b1a8d021605480578022009c04c8043003200d42918dc91cfe021438b80ad00ae305a056c027006a0272013c0270132022c008803300323f244ba40998116026441d80a38032006c03c85328133022c04c802700320354051809d002200cc22a86568153022c44a40a3811625d2013c08b004d027604587e6812f1d3c3ac86df0e26282486288ae812300647d98800811700f41a3801915810216466829a807b00044e94011807a237401e8019002201e40b388e90122022c042803d003221dc1758a088123004400c807902ce00f4474808b010a14ac01e80190022024401a8900812317fc3e6408b807a004400c8110810b014401ec96b00322bac01e8019002201e40b3800110ce26b45bb8a08807b0064575803d00bf0004460403d80322bac01e4031864600c201ec011006a0d14296801900f2059c00089ed10ce00f44d640538002219a01ec32305ca0502008c01111ba006401e873d002201460008912807b00443e5401d86920072013c0011311004600c801116ba009a018c0191f85009e00080271311007600c8a22802300343f3801915d5003640a80018062097c00c803d005200740698001066a00343d685f3002207fa006c05300a225ac02f82a7007a)) (q (ReplayFast.packedGroup 6 0x3de202fc51d06c6167c0f38c1480030444000400d8042017c053811100f60006000800c80f7029c78781112242147408482f302c5017e4289121003200fc081804985d2017a010c02100221b9428e803f00f6065c024819917a2300412b87d883332144784805c809300443728021003600fc60280490892350a024c7871fc20c0408f80491a96353c02d81331aa20f2c6a641978022008401f88512242004c602810f9e120162010c021002103461798d48804314f428e8fe10f0e2d5418080d10b3e008482041098212043c0f88f790aae0d8a085c10b1a85065628e83110612167c1b1401b8a3a14f400d418b9bc630ac09c8de680933aa42498048807f00fc02081bd1f161e1a01fc53d1ef207bc01f83011f6d0036890800c830b06146b74187830e37aa04bc0971c51022e0458df2830f30c40998df0830b30340998d7a82ff302409d8c1082fb2fcc09a8bec82f705f40bd813d027631020bece05187a0514708417b987204b47034173827a35ca0b4cd1f027a3472090c1071add041633f853081ff03fc0978137189d03fe62c813d1c4103e680486810ee6120c42940f7982e35e40998d8681e7304c6c181390266364c6cc8d7509c6464a046c08d181903166bc8d8f025e361a059cfc7165a046a04fc09f016635cc0978d7e816704ec09a8d6c815f13ec27e81048147384470281311c19027e6bd8d6f0262362a04bcc5f026638ca045cc33026637b2033cdfb1bda04c46f94031a09e00c2031c2af0556250202dc4670021004e0088f09002500de2768010802700dc0a08012806f016c15789e08027004c02b803710a20164606403780ae004c02d885100b2018c045809709c60bcc8b58037139a46340d38e831eea19d42ce403789c645ac327851901d6028c23a90a3006e02bc04e82cb1fce019c059861b011e31da04bc2af14e2004c02d885100b2015c04b89cd096e027c7508eaf22ee0e2c30d80031eca0f1204fc1170e32311204bc08b04b6004c031816905e6016c428805900ae136c8178c69013e290c04b8a3318a63a0c14a83cd184d027e02c80b3018a00d47508eaf22ee46445f0875f0c35025e04b8a43018a312451989e3026231946308697041d018e031801310a2016402b8c068117016c075846c80b7004402b84630c7e016c7eb859512ad016e075805701161f3c231863f00b6018c06e80570c7e15c4567801305e60ad4323809f0156249c15782ab078a20aa04fc67f0cea03dc31a408b80ae118c31f80630026027c17985950116343c06ecd5f1ac204dc603409f88c6477404585ab00ae18fc00985bf01ba01641578a7114220a3c04f40dd855e211a031c013055e211c02b801100c6004c06e84db139a016415780f30a7a060c22b8bf480b70e6436c805a81e7146c1f040dd80c6334400840638026015c031885100b2303a042c1071811018e009801109b6273403182e109c630fc4288059055e015c111871918463a0c2d38c4480c70abc02fcf0b1315016e0908621010a28ca02bc0eb002601d2013c0111e12004e013801301e600740758e75157d009e07987d30027009c00e80570022405c01480f3002603ac231805b0c2a185c02f806318de039487b8c4918c61024059803d1cf5018e5ea805f81f22f8464883cd00c5016e00980dd00be016a06ec01305a6016c624813118a503160838c4880c704cc649405f81f20514648405b992e03e46304027803a004480b802901ba0044075801d1cea056402b9017005203cc00980270c26185c02d806315061d8202dc61701d639d48b8916f178205cc07f402781d6007473a805704de45bc0628173194d004e00980eb08c6009c02d87be804f017c23180eb04de009c3c740638efa0c0474640138026018c06ec0eb0f7e118c02d40c59782091406e405b855602cc02d80c5110903ce014801d01d603cc775801108c6004402b855c81e70044014805701d603cc00f807119a22e1a07fccc3198a04c466540f381fe015c0798c0e82eb045c4e64173855e17b207fc0110052015c0758bd901fe331c2318b8702e6330c0a2813319961bd466241739f7e3dcc2b483a3199604e46624057a02e015a0a5cc4d025e315a07ece271c6204cc62e408d9b1605146b7405789e20abc0064027a27a31b200ec05709e205cc02b802701d602344a4801d01f90236157817302b2009c02b8a8301d614f40a589cd0f3600a4152888b12e202340ba846700a23b4408b8c8d0446321a0bac55d00ad052e02b8173004e03ac0a5908c82e7015c29e8029004e03ac278879b02e207e401d4171981e03e463f40838a3211d481080830a2d015e80b8057054e003202bc02700ad012e0a9802f1ee1009e80b801104b60d4484589cd09e23c24668804b08fe05c42e582af004d05c60a98389090641ba0b6cbf5095e302a013c389004d05ae08b8c5282d30abc4d9416780060e3a0b2cd6718260644685409f8c06027a0b1c5a10e663c420aec03d1d19056600881a3035e06a46688f0902b1056e7d7901a82a7054c6c8415982023b444e68b9d0ce219d43b981579b222cb40a940ef804a03ba0a9cd7d026235c2080d01b09fa3ebc7a68582818b0234062844f02021b3c3688e530dbe0bd429a41518a72132427e8558829f0a543e7414d804a0e2c28c911881e313fc078414b9e1203f20a4c3c1137d) (ReplayFast.packedGroup 6 0xac03b8037012a01fc04f81b507ca007c062810502020d640408cdb025e336200fc037003e3c8a01dc037005600fc06680770076049401b802b030900ee09e8359136d00d61ac8080805f02dc0a080428057063401b80cb012a01fc0158123005e00d405c8851165a024201ac0150142034c57f838f071615b42088436805f00ac069800d006e032c04a807f005e01ac8c9402f812a00dc015800d01a600bc0c6812300fe00d4080841b02ce12f403b80cb007601bc00280031956038a037c02b014200dc065809500fe0e3c073838b0d0610442418b411e5e037c8a0403b9cb2040c07f8143061602fc65590e50f9e01240c5402f804a01ba015c095019600ac060802f007601ae65581ed03de0d442ed403b80fe00dc0d0802a805f00ac01b807f02aa02ca015c167006e01fc25e8077012a00ac0358f31020a012406e402b807605a404a8167006e04540158025005e04d489e80ed0f55045601b807f022905a6065809515fe00dc03f919302d100ee01b807f007604520c6c03700fe12f40658095058607140c18307062a0b5455b8a9915a60afc56e4167819601fc01b8166830f032c01b91be82fb336466d813317cd02160cd8c1080b30164042413582fa04d45c7818d032604dc68b413582fa061c5c7818f17fe04d45fc417d82fa06cc67a813719ed06ce0be81b3025a33ca0b4c0cb02d201fc04a8cab030606860aa838a82d347cc04f4145834205a40a2812d1a3505ce046812d02e5070660881351815061e61e8c3b026a310209dc0c10151028e09d80a2827b003409e8186836b00346a78d4d025e352a0d5c045035504ee0da812f0276383a0dfcd5d025e357a0dec2d905b60cd47ed41b59c0e04d470141ab801a3b2c0d2ce790c4104f60d2812f027a30ba0d2cc2d026e37a2091c0150142034c7e0802f093210742088229035615b40d2812301a212020d8c0a101a6145c0d88bc30ada0e220bac0cb02e9069601781230e96057a0b3c3a1073e15a40b3417d82fa2fba0a5c1a5080d03f607e814b027a04dc70f41b3827204d45f741b18186034c24781aa835f3b940d541ad981e36440a28d7080d3045c03441ab8a2e029c00ac3090029069e68181a71a0106a608388f0834f04bc67f4087810e21420d2c0050bad06865fd8bf702762ffa0cfcaff00e5066e60781391af90496092813f101504667658d0f023101c67bb81ba80d33534694822f1abd012e2ba8a3304410106020804b0339010606880eb008201140cd84fd014d012e0ac80d11ac60564038802300963a0c25387608097008c694804b1f4a087469d404b82b201a4068804a80e3034403d805b00e10026002800900e1067606880b48073041c6b8401180720042079c0f300210086010801081d303a400840ef81de00420a8c1510021056e0ad80108337160c008414d829a0042041c083002103ee07d80108333165400840f181e20042067c0cf0021035606a8010832f09740084195916600420b1cab9002105866a1801082ab100c008414396fa0042098c5130021046e79e801082232524008410f88fe0042086c7890021042e7f9801082133fe400841039ef20042080c787002103fe0f8801081f33c2400840eb8a720042069c5510021034626e80108197136c00840c38a320042060c53d002102e62318010816b157400840a98ab60042053c559002102862a980108137147400840978a36004204ac4f10021023e2d78e991e320a5203fc4e3002101ee80e801080db004428485010ab2005603d807f012a005400884f109c6058426d803708c6032c2358b2d018e013c5598aa502622aa200ac011012a01fc03d84f109c6058401b8015063603ac231885100da09ac54d808f04790256008809509e200dc428805914250256008807f00f613c4271816108d6013c54d408f811e291a03fc01100f6005418b853b08d6004427884e321ce00447a284ed09b6118c0658fc1012901ee008850103b601ec4a584ed006a032c235807e812b0e84089407f802241ac03a8ae31426051457b407b8022138c00884ed002214041b180291f2e136c1d0850103b600d41888363001a00a47cb8f4506d2044c33f804900f501f655a801080f72dc4510813316d9012602480c280f30fb4086405f981e35f40998d708077009401d4053a2a20e8a01fc0ff012d00ee015811a80731374080402181f2473a00dcc070cfe303a00cc05d180230441198c04801b11ac00840018022100c0148011000200e40a181550042000401c8143066e3f844289121007e014c0068b5f1f0e026c00c8f790182418c00d8d49180a06440694019807e448403e804d0032006e00980431a7208946034019807e301400c805909da00ea006c0010072055419b8fe10a3a44840e1800d003602e46408adb00fe12ea029c0011a8600fc19b8fe100a6006c3a28c8080a700e416682c705a205540a1894b066e3f8429e809b1ede39340ca80790a3a070c78487450c2e17ac08980b50ae20e7a010c42504ea02a47838c14800321440008021021e03ac01f912100263012010d1210002004c02988508003008442891210002017c03d805380a6034202fc00110a244841798019a242010c6a4400d8f9e3be45be4001800200340cc801880030084053800100be042c0f8405f8042029c00680550142000404a805f0216))) (q (q (ReplayFast.packedGroup 6 0x16c0d8814b221e186a004c0bb0182071405380f109fa03540048171186500262d4814d01b6054a003c001001e001c004805b00261854047805e802700040d6401181d6000402d8615011e172c2e291270095003e001805b01723a840038851003202e402d80031d5e02747c0807f0216067a004c00d00c200340728001194d001e001800d00b601d2002c5711cce04a2001c0f9000200244e6800b002602e40078f81000a0034757810f0006038430b8ea11f7e09bc0038919013a00248df8011031206dc33a827c8023185400690170022282c3e7400fa02e354400a800b0026185430b800d005202e400d8051002e006c004800b001a00a405c8051002646fc30a86171016007473a800e803b002c05c800d1016006c0148051002a004c30a8617021e050c1a88fa507c639ec12c80390fad005e00e80631cea057200ac01b002a015c6a84015802e006c6a880150016004c30b800d0f9e09bc01e83e3021a1f040528ca68037002400991bf00bd005e004800b002646fc00680290172014402f401582b201da009c00900260054344868b202601c403c401580260024177801500f21d6c1d0839f000615a41048dc6802b004c004800b139a02e46b48015002e00841c540178d023a840018e97022e032400f40159ad23a8433885931a660e340878855024e125400a81390b390056093823918a5004e0ac800b01721a2c0098025206d004e0048ed102a500462d8814e801303ac084819901f200245968eaf1d420e2c1c480030ad20192004c01101f203440198009002a06e2004c0d10012004403c80f902f200b2008c00901a203e4020839302a500260ce801301f2034403d80eb0b8a172c30b8615202e006c2538159001203c400880cf224e3eec592866f009600c401187cf05b6005c6f2401b81d6065407c80d1003619d405680ce803703446b1819d202e185430b85cb0b8a004c068807b002e40bc2ba824f03721dbc0dd401781261fd2009c027006603ac0848013002e05e407c80d1003600ac016c3a31ea615c42b480af05de03ea015c01301d6034407c81090332026200dc0d101d604240ca819901f202b404c4013802e05dc075819901f2034403d804103462c941c98033016a03c403b80ef224e0f3c0098e750036172c30b804b00c232ea00dc39300cd005e07c801101a206e407c801585de03ac0ca80d1021205440ad80e90cce014a007c117174631ec2048d80801702d4000c0cb006e005c00580010cfe003c00a80450349003e000867f001e005e00580010cfe00dc03f80170036059c0e08137025a35fa00fcbbd1835006e0058037000219fc03f8017097a461a00bc11d0c450056046817302fd003e00f800b806e032c04a807f01a6028400a800b018e02e41d0800301ea07240e181c7010e439c007400b801a000433f8037012a002c01a81130586048a005c00d006e025403a800b000219dc00b867f006e032c04a89cd02da214406c81390179002e00680010cfe00dc065809500fe00d408980a101a632ac0c1838f071607142b68411035d000600080b90002002c0658037237e19cc33c8097005601dc04a80a90a0a02c41408b15009206fc6b0400b806e032c015800b01561d6c6dc400b805600dc06580c7013d00060158037019602544288001005e002c00d80a1005a031c0bd819102fe303200dc0010196031c00d80d3007600bc0058001012a214401b80cb00fe03d456e81911421006e09d801b005e002c01b80cb00020254428802b00fe1d6c06b803f035636e201fc9cd02de1e9c4868141024100ee00a807c805f00dc8f98000805b00dc06580010eae3b2c04a885100ee01fc04d80a121ce0464580802f171d002e065800b006e46fc000401b830e0002005c001005600dc065807f0016051406980a1002a2adc07a400b8002032c0634001806e006c000802b034e002c01d809510a200ac2b282e91c15002e065800b006e01fc4ff810713f5002e04a8851006e01fc0b7800b03522432005c02d006e01dc015809510a2006c339803b0016033401f80fd03220d64257813d005e3142005c02d012a010c3398679000201dc01b807f0016065c5a38017061612bc0de80491abd010e00d809510a200dc065807f02c227340b7890d035200b400d8161012a214406589cd02de2424015867301962734023812b02c201fc0b7890d08e2170401b848b0e761c9c0218055027e051a023c047095e380c0c78cee808f38240c78cf08087033407e8191095e052201dc077136d00b600d802b003f00dc04f401b805600dc00d803b0225006e006803700ee032c4e68001012a214401586730c2a058c03a816501ee005c34b81171abe159c4f64001805600dc065809500fe007c4e6803b0036047c0898615008606040008ecd005a01a2021c037022619cc0b1801701ee003404a885100fe000c0268047011203cc5578697130625fc02c87e88037006c04a80370056214400f803b02fa064c0ba8c0a803700dc015801f0076044c6ae8d5f0266006a01dc00d006b00dc04a8074803f025401b803b00ea00ec065821500760254428802b00ee00dc03f803501460f9400f81050202010c040823d1abe10142b2812f1ac1010e6768ce9025e33aa01ac03b0086353c0158077006e025403f809f19ba0f9400f80c5020a040401a40438076) (ReplayFast.packedGroup 3 0x132c0af80728023001c060805b1fae46cc7b4400f861201b2004c001000e030400480b900b6029c07880c31d5e003c00a80cf0b5a185c02d800d0c2a001c06085cb0022004a00ac00700b63ee41e681028027000c03a9127011600c43e7400f80b60004001800d139a46fc03a816a8013001c02d800d001200041a6836906120dec06081c50006029c07880c301aa013c03a8bf08013001c1a68369060a02e400681110236000c02d80090c2a3ee47ba90650b52176c7c0800100bd0026003834d06d20c24182837b0172003488581110236016c001800923e6003c03a8112801f001c1a683690612044408d81c50172)) (q (ReplayFast.packedGroup 2 0x16c05c8005139a002400080070182003406180a6801b055c0b540058012000400380c10172016c084800502ae0004004800500b60212002c007018204240198003001a016c74c80050022003c207861b1ea6163405782cf00ea2e82007c00f000e03040e2805b0006003408183970d6216e42d485db0106) (ReplayFast.packedGroup 1 0x2c02d800310a2017400280010262001a002c0010172016c0048005001a3b446b481ac801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26379 : (runProg 6 (evenMask 217) (s26379,get4 s26379 0) p26379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h44 h46 h62 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4505 u27 27) u62 62) u91 91) u126 126)
  have u81 := (R (R (R (R Z4506 u27 27) u62 62) u91 91) u126 126)
  have u33 := (R (R (R (R Z4507 u27 27) u62 62) u91 91) u126 126)
  have u97 := (R (R (R (R Z4508 u27 27) u62 62) u91 91) u126 126)
  have good : Claims4 f s26379 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4857 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z929,(R (R Z5852 u62 62) u126 126),Z929,Z929⟩,⟨Z1931,(R (R Z6779 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u120 Z2815 120),(R (R Z7677 u88 88) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z232 65),Z5091,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1169,Z6132,Z1169,Z1169⟩,⟨(R Z2133 u97 97),(R (R Z6940 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z375 u16 16),(R (R Z5266 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3542⟩,⟨⟨Z560,(R (R Z5570 u62 62) u126 126),Z560,Z560⟩,⟨Z1750,Z6534,Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4923,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z993 20),Z5988,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1966,(R Z6806 u88 88),Z1966,Z1966⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7740 u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z284,(R (R Z5127 u27 27) u91 91),Z284,Z284⟩,⟨Z1204,Z6184,Z1204,Z1204⟩,⟨Z2185,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2185,Z2185⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5429 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z6404 u88 88),Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R Z7377 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3641⟩,⟨⟨Z595,Z5608,Z595,Z595⟩,⟨(R (R Z1813 u97 97) u103 103),Z6580,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),Z6032,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u39 Z1998 39),Z6833,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2970 u60 60)⟩,⟨⟨Z300,(R (R Z5192 u62 62) u126 126),Z300,Z300⟩,⟨Z1323,(R Z6248 u88 88),Z1323,Z1323⟩,⟨Z2223,(R Z7121 u44 44),Z2223,Z2223⟩,Z3339⟩,⟨⟨Z489,(R (R Z5462 u62 62) u126 126),Z489,Z489⟩,⟨(R u29 Z1556 29),Z6440,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3718⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5671 u27 27) u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1842 u44 44),(R Z6632 u44 44),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2628,(R Z7521 u128 128),Z2628,Z2628⟩,Z4770⟩⟩,⟨⟨⟨Z172,(R (R Z5027 u62 62) u126 126),Z172,Z172⟩,⟨Z1119,Z6082,Z1119,Z1119⟩,⟨Z2069,(R Z6863 u44 44),Z2069,Z2069⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z5235 u27 27) u91 91),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1413,(R (R Z6310 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u124 Z2278 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3454⟩,⟨⟨Z508,Z5515,Z508,Z508⟩,⟨(R Z1631 u16 16),(R Z6478 u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2491 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3774⟩,⟨⟨(R Z746 u16 16),(R (R Z5723 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,(R Z6741 u44 44),Z1862,Z1862⟩,⟨Z2753,(R Z7622 u128 128),Z2753,Z2753⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4867,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5954,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1943,(R (R Z6783 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u120 Z2822 120),Z7695,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z255,(R (R Z5103 u27 27) u91 91),Z255,Z255⟩,⟨Z1187,Z6140,Z1187,Z1187⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6975 u44 44) u88 88),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z380,(R (R Z5283 u62 62) u126 126),Z380,Z380⟩,⟨(R u93 Z1488 93),Z6350,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3613⟩,⟨⟨(R Z564 u91 91),(R (R Z5586 u62 62) u126 126),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R Z1759 u97 97),(R Z6542 u44 44),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2551 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4954 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z997 20),Z5996,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1971,(R Z6817 u128 128),Z1971,Z1971⟩,⟨(R u49 Z2907 49),(R Z7747 u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z288,(R (R (R (R Z5136 u27 27) u62 62) u91 91) u126 126),Z288,Z288⟩,⟨(R u20 Z1212 20),Z6200,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2189,(R (R Z7076 u16 16) u80 80),Z2189,Z2189⟩,Z3274⟩,⟨⟨Z455,Z5436,Z455,Z455⟩,⟨(R u29 Z1505 29),Z6412,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7402 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3672⟩,⟨⟨Z605,(R (R Z5636 u62 62) u126 126),Z605,Z605⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z7492,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4744⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4992 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z6046,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,(R Z6841 u44 44),Z2030,Z2030⟩,Z2982⟩,⟨⟨(R u39 Z315 39),Z5211,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1344,(R Z6268 u44 44),Z1344,Z1344⟩,⟨Z2237,(R Z7151 u128 128),Z2237,Z2237⟩,Z3372⟩,⟨⟨Z496,Z5474,Z496,Z496⟩,⟨(R u29 Z1569 29),(R Z6450 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3741⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5679 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1848,Z6658,Z1848,Z1848⟩,⟨(R u124 Z2662 124),(R Z7550 u44 44),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4775⟩⟩,⟨⟨⟨Z182,Z5058,Z182,Z182⟩,⟨Z1140,Z6090,Z1140,Z1140⟩,⟨(R u120 Z2075 120),(R (R Z6868 u44 44) u128 128),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3037⟩,⟨⟨(R Z352 u103 103),(R (R Z5245 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1430 20),(R (R Z6318 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2283,Z7238,Z2283,Z2283⟩,Z3460⟩,⟨⟨Z512,(R (R Z5526 u27 27) u91 91),Z512,Z512⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6490 u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3810⟩,⟨⟨Z768,Z5742,Z768,Z768⟩,⟨Z1866,Z6750,Z1866,Z1866⟩,⟨(R u120 Z2763 120),(R Z7643 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4825⟩⟩⟩,⟨⟨⟨⟨Z35,Z4888,Z35,Z35⟩,⟨Z981,(R (R Z5970 u16 16) u80 80),Z981,Z981⟩,⟨Z1951,(R (R Z6787 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u120 Z2867 120),Z7706,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z267,Z5108,Z267,Z267⟩,⟨(R Z1195 u88 88),Z6152,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2166,(R Z6994 u44 44),Z2166,Z2166⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5302,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1492 93),Z6366,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3618⟩,⟨⟨Z573,(R (R Z5597 u27 27) u91 91),Z573,Z573⟩,⟨(R Z1763 u97 97),Z6552,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2555 113),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4965,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),(R Z6004 u44 44),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1975,(R Z6821 u88 88),Z1975,Z1975⟩,⟨(R u113 Z2934 113),Z7774,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z292,Z5147,Z292,Z292⟩,⟨(R Z1225 u56 56),Z6210,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2210 u44 44),Z7086,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3320⟩,⟨⟨Z471,(R (R Z5443 u27 27) u91 91),Z471,Z471⟩,⟨(R u93 Z1528 93),Z6420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3684⟩,⟨⟨(R Z612 u80 80),(R (R Z5654 u27 27) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1824,Z6606,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z7500 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4753⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5000 u27 27) u62 62) u91 91) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1091 u81 81),Z6058,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u39 Z2035 39),Z6848,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2992⟩,⟨⟨Z328,(R (R Z5220 u62 62) u126 126),Z328,Z328⟩,⟨Z1349,Z6280,Z1349,Z1349⟩,⟨Z2241,Z7180,Z2241,Z2241⟩,Z3393⟩,⟨⟨Z500,(R (R Z5492 u62 62) u126 126),Z500,Z500⟩,⟨(R u93 Z1593 93),(R Z6460 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z2466,Z2466⟩,Z3760⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R (R (R Z5700 u27 27) u62 62) u91 91) u126 126),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1853,(R (R Z6716 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7567 u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z4800⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5062,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1145 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3082 124)⟩,⟨⟨Z357,(R (R Z5249 u27 27) u91 91),Z357,Z357⟩,⟨(R u124 Z1458 124),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2287 124),Z7255,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3465⟩,⟨⟨Z539,Z5533,Z539,Z539⟩,⟨Z1723,Z6500,Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3823⟩,⟨⟨(R Z774 u80 80),(R (R Z5759 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1870,(R Z6757 u44 44),Z1870,Z1870⟩,⟨(R u120 Z2773 120),(R Z7652 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4836 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4909 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z988 u81 81) u91 91),Z5980,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1961,(R Z6794 u88 88),Z1961,Z1961⟩,⟨(R (R u120 Z2887 120) u128 128),Z7733,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z277,Z5116,Z277,Z277⟩,⟨(R Z1199 u88 88),(R (R Z6174 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,(R (R Z7053 u16 16) u80 80),Z2177,Z2177⟩,Z3232⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5422,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1496 93),Z6382,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z7345,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3633⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5602,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1799,Z6572,Z1799,Z1799⟩,⟨Z2574,(R (R Z7475 u16 16) u80 80),Z2574,Z2574⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4970,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1005 20),Z6014,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u39 Z1984 39),Z6829,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2956,(R (R Z7802 u44 44) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z296,Z5158,Z296,Z296⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z6236 u16 16) u80 80),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2217,Z7101,Z2217,Z2217⟩,Z3328⟩,⟨⟨Z478,(R (R Z5453 u27 27) u91 91),Z478,Z478⟩,⟨(R u93 Z1534 93),Z6428,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3708⟩,⟨⟨(R Z616 u80 80),(R (R Z5662 u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1831,Z6620,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z7506 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4757⟩⟩,⟨⟨⟨Z159,Z5011,Z159,Z159⟩,⟨Z1108,Z6070,Z1108,Z1108⟩,⟨Z2043,(R Z6855 u128 128),Z2043,Z2043⟩,Z3016⟩,⟨⟨Z334,Z5224,Z334,Z334⟩,⟨Z1356,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1356,Z1356⟩,⟨Z2272,(R (R Z7192 u16 16) u80 80),Z2272,Z2272⟩,Z3432⟩,⟨⟨Z504,(R (R Z5508 u62 62) u126 126),Z504,Z504⟩,⟨Z1624,(R (R Z6468 u44 44) u88 88),Z1624,Z1624⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3764⟩,⟨⟨(R Z720 u80 80),(R (R Z5715 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1857,(R (R Z6733 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z7582,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5072,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R Z6124 u88 88),Z1154,Z1154⟩,⟨(R u109 Z2116 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3092 124)⟩,⟨⟨Z365,Z5258,Z365,Z365⟩,⟨(R u29 Z1471 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7293 u16 16) u80 80),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3528⟩,⟨⟨Z547,Z5544,Z547,Z547⟩,⟨(R Z1735 u33 33),Z6512,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2523 49),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3845⟩,⟨⟨(R Z908 u17 17),(R (R Z5800 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u109 Z1906 109),Z6770,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2801 39),(R (R Z7666 u88 88) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩,(R (R (R (R Z4847 u27 27) u62 62) u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5862 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1936,(R (R Z6780 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u120 Z2817 120),Z7688,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z233 65),Z5093,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,Z6134,Z1170,Z1170⟩,⟨Z2136,(R (R Z6941 u16 16) u80 80),Z2136,Z2136⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R Z377 u16 16),Z5267,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3543⟩,⟨⟨(R Z561 u91 91),Z5571,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1752,Z6536,Z1752,Z1752⟩,⟨(R u49 Z2530 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4925 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),Z5990,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1967,Z6808,Z1967,Z1967⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7741 u44 44),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z285,(R (R Z5128 u27 27) u91 91),Z285,Z285⟩,⟨(R u20 Z1206 20),(R Z6188 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2186,(R (R Z7072 u16 16) u80 80),Z2186,Z2186⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z441 65),(R (R Z5431 u27 27) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),Z6406,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3642⟩,⟨⟨Z599,Z5610,Z599,Z599⟩,⟨(R (R Z1814 u97 97) u103 103),Z6584,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z4739 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4981,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z6034,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1999 39),(R Z6838 u128 128),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z308,Z5208,Z308,Z308⟩,⟨Z1327,Z6258,Z1327,Z1327⟩,⟨Z2224,(R Z7130 u44 44),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z491,Z5463,Z491,Z491⟩,⟨(R u29 Z1557 29),Z6442,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5673 u27 27) u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1844 u44 44),(R Z6636 u44 44),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7532 u44 44),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(R (R Z4772 u27 27) u91 91)⟩⟩,⟨⟨⟨Z174,(R (R Z5040 u62 62) u126 126),Z174,Z174⟩,⟨Z1127,Z6084,Z1127,Z1127⟩,⟨(R u120 Z2070 120),(R Z6864 u44 44),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z349 u103 103),Z5236,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1424 20),(R (R Z6312 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2280 124),(R (R Z7197 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3455⟩,⟨⟨Z509,(R (R Z5519 u62 62) u126 126),Z509,Z509⟩,⟨(R Z1632 u16 16),(R Z6480 u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2492 49),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3793⟩,⟨⟨(R Z747 u16 16),Z5724,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1863,Z6742,Z1863,Z1863⟩,⟨(R Z2757 u56 56),(R Z7634 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4874 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),Z5960,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1945 u46 46),(R (R Z6784 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2828,(R Z7696 u128 128),Z2828,Z2828⟩⟩,⟨⟨Z261,Z5104,Z261,Z261⟩,⟨Z1190,(R Z6144 u44 44),Z1190,Z1190⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6981 u88 88) u128 128),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z383,Z5284,Z383,Z383⟩,⟨(R u93 Z1489 93),(R Z6354 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3614⟩,⟨⟨Z565,(R (R Z5587 u27 27) u91 91),Z565,Z565⟩,⟨(R Z1760 u97 97),(R Z6544 u44 44),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2552 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),Z5998,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1972,(R Z6818 u88 88),Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R Z7748 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z289,Z5138,Z289,Z289⟩,⟨(R u20 Z1213 20),Z6202,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2204,(R (R Z7078 u16 16) u80 80),Z2204,Z2204⟩,Z3317⟩,⟨⟨Z459,Z5437,Z459,Z459⟩,⟨(R u29 Z1506 29),Z6414,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3675⟩,⟨⟨Z606,(R (R Z5641 u62 62) u126 126),Z606,Z606⟩,⟨Z1819,Z6596,Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z7494 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4993 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z6050,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2031 39),Z6842,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u39 Z316 39),Z5212,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1345,Z6270,Z1345,Z1345⟩,⟨Z2238,(R Z7152 u44 44),Z2238,Z2238⟩,Z3375⟩,⟨⟨Z497,Z5475,Z497,Z497⟩,⟨(R u93 Z1581 93),(R Z6452 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,Z3756⟩,⟨⟨Z671,(R (R (R (R Z5691 u27 27) u62 62) u91 91) u126 126),Z671,Z671⟩,⟨Z1849,Z6660,Z1849,Z1849⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7551 u44 44) u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨Z185,Z5059,Z185,Z185⟩,⟨(R Z1142 u88 88),Z6106,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2076 120),(R Z6873 u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3042⟩,⟨⟨Z353,Z5246,Z353,Z353⟩,⟨Z1451,(R (R Z6320 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u124 Z2284 124),Z7239,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3462⟩,⟨⟨Z513,(R (R (R (R Z5530 u27 27) u62 62) u91 91) u126 126),Z513,Z513⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6494,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2507 113),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3813⟩,⟨⟨(R Z771 u80 80),(R (R Z5745 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1867,(R Z6752 u88 88),Z1867,Z1867⟩,⟨(R u120 Z2764 120),(R Z7644 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4826 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4896 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),(R (R Z5972 u16 16) u80 80),(R (R (R Z983 u81 81) u84 84) u91 91),(R (R (R Z983 u81 81) u84 84) u91 91)⟩,⟨Z1954,(R (R Z6789 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u120 Z2869 120),(R Z7711 u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z270,Z5109,Z270,Z270⟩,⟨(R Z1196 u88 88),Z6154,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,(R Z7002 u44 44),Z2171,Z2171⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z401 u80 80),(R (R Z5312 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1493 93),Z6368,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z7313 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3619⟩,⟨⟨Z579,Z5598,Z579,Z579⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3883⟩⟩,⟨⟨⟨Z88,(R (R Z4967 u27 27) u91 91),Z88,Z88⟩,⟨(R u20 Z1002 20),Z6006,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1976,(R (R Z6822 u44 44) u88 88),Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R Z7775 u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z293,Z5148,Z293,Z293⟩,⟨(R u93 Z1286 93),Z6212,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2211 u44 44),(R Z7088 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3325⟩,⟨⟨Z472,(R (R Z5447 u27 27) u91 91),Z472,Z472⟩,⟨(R u93 Z1529 93),(R Z6422 u44 44),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7409 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3688⟩,⟨⟨(R Z613 u80 80),(R (R Z5656 u27 27) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1825,Z6608,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7501 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4754⟩⟩,⟨⟨⟨Z139,(R (R Z5001 u27 27) u91 91),Z139,Z139⟩,⟨Z1095,Z6062,Z1095,Z1095⟩,⟨(R u39 Z2037 39),(R Z6849 u44 44),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z329,Z5221,Z329,Z329⟩,⟨Z1353,(R (R Z6294 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2269,(R (R Z7188 u16 16) u80 80),Z2269,Z2269⟩,Z3395⟩,⟨⟨Z501,Z5493,Z501,Z501⟩,⟨(R u93 Z1594 93),(R Z6462 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2472,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2472,Z2472⟩,Z3761⟩,⟨⟨Z716,(R (R (R (R Z5707 u27 27) u62 62) u91 91) u126 126),Z716,Z716⟩,⟨Z1854,Z6718,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z7571 u44 44) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4802⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5064,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1146,Z6118,Z1146,Z1146⟩,⟨(R Z2107 u33 33),(R (R Z6917 u16 16) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u124 Z3086 124)⟩,⟨⟨Z359,(R (R Z5251 u27 27) u91 91),Z359,Z359⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R (R Z6324 u16 16) u44 44) u80 80),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u124 Z2288 124),Z7257,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3467⟩,⟨⟨Z542,Z5536,Z542,Z542⟩,⟨Z1729,Z6502,Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩,⟨⟨Z776,Z5760,Z776,Z776⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6758,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2776 120),(R (R Z7653 u44 44) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4910,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),(R Z5982 u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1962,Z6797,Z1962,Z1962⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7734 u44 44),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z281,Z5117,Z281,Z281⟩,⟨Z1200,(R (R Z6176 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2182,(R Z7061 u44 44),Z2182,Z2182⟩,Z3234⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5424,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1497 93),Z6386,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z7354,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3635⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5603,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1800,(R Z6574 u44 44),Z1800,Z1800⟩,⟨Z2575,(R (R Z7477 u16 16) u80 80),Z2575,Z2575⟩,Z4733⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4977 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1006 20),Z6016,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u39 Z1987 39),Z6830,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2966,(R Z7821 u44 44),Z2966,Z2966⟩⟩,⟨⟨Z297,(R (R Z5163 u62 62) u126 126),Z297,Z297⟩,⟨Z1307,Z6238,Z1307,Z1307⟩,⟨Z2219,(R (R Z7111 u44 44) u88 88),Z2219,Z2219⟩,Z3333⟩,⟨⟨Z483,Z5455,Z483,Z483⟩,⟨(R Z1552 u126 126),Z6434,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2411 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3712⟩,⟨⟨(R Z617 u80 80),(R (R Z5663 u27 27) u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1834,Z6622,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z7508 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4761⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5012,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1111,(R Z6074 u44 44),Z1111,Z1111⟩,⟨Z2045,Z6857,Z2045,Z2045⟩,(R (R Z3021 u27 27) u60 60)⟩,⟨⟨Z340,Z5225,Z340,Z340⟩,⟨Z1357,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1357,Z1357⟩,⟨(R u124 Z2274 124),(R (R Z7193 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3434⟩,⟨⟨Z505,(R (R Z5509 u27 27) u91 91),Z505,Z505⟩,⟨(R Z1627 u16 16),(R Z6470 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3765⟩,⟨⟨(R Z721 u80 80),Z5716,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1858,Z6735,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z7587 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4812⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5088,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1155,Z6126,Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z366,Z5259,Z366,Z366⟩,⟨(R u29 Z1472 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3531⟩,⟨⟨Z551,(R (R Z5549 u62 62) u126 126),Z551,Z551⟩,⟨(R Z1736 u33 33),Z6518,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2525 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3847⟩,⟨⟨Z926,(R (R Z5805 u62 62) u126 126),Z926,Z926⟩,⟨(R u109 Z1917 109),Z6771,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u39 Z2803 39),(R (R Z7667 u44 44) u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z4849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5875,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1937,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1937,Z1937⟩,⟨(R u120 Z2818 120),Z7689,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z244,(R (R Z5100 u62 62) u126 126),Z244,Z244⟩,⟨Z1172,Z6136,Z1172,Z1172⟩,⟨Z2145,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2145,Z2145⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R Z378 u16 16),Z5268,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3551⟩,⟨⟨(R Z562 u91 91),(R (R Z5575 u62 62) u126 126),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1755,Z6538,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4935 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),Z5992,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1968,Z6809,Z1968,Z1968⟩,⟨Z2893,Z7742,Z2893,Z2893⟩⟩,⟨⟨Z286,(R (R Z5129 u27 27) u91 91),Z286,Z286⟩,⟨(R u20 Z1207 20),Z6196,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2187,(R (R Z7074 u16 16) u80 80),Z2187,Z2187⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z446 65),Z5432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z6408,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2381 u126 126),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3649⟩,⟨⟨Z600,Z5618,Z600,Z600⟩,⟨(R Z1815 u97 97),Z6586,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2587 49),(R Z7489 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4740⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4989 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2001 39),Z6839,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u39 Z309 39),Z5209,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1335,Z6262,Z1335,Z1335⟩,⟨Z2235,(R Z7138 u44 44),Z2235,Z2235⟩,Z3352⟩,⟨⟨Z492,Z5464,Z492,Z492⟩,⟨(R u29 Z1567 29),Z6444,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R (R Z7421 u16 16) u80 80),Z2435,Z2435⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5674 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1845,(R Z6644 u44 44),Z1845,Z1845⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7533,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z4773⟩⟩,⟨⟨⟨Z178,(R (R Z5045 u62 62) u126 126),Z178,Z178⟩,⟨Z1128,Z6086,Z1128,Z1128⟩,⟨(R u120 Z2072 120),(R Z6865 u44 44),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z350 u103 103),Z5238,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1425,(R (R Z6314 u16 16) u80 80),Z1425,Z1425⟩,⟨Z2281,(R (R Z7200 u16 16) u80 80),Z2281,Z2281⟩,Z3456⟩,⟨⟨Z510,(R (R Z5521 u27 27) u91 91),Z510,Z510⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6484 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3794⟩,⟨⟨(R Z748 u16 16),(R (R Z5736 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1864,(R Z6747 u128 128),Z1864,Z1864⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7636 u44 44) u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z5964,Z936,Z936⟩,⟨(R Z1946 u46 46),(R (R Z6785 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2831,Z7697,Z2831,Z2831⟩⟩,⟨⟨Z262,Z5105,Z262,Z262⟩,⟨Z1193,Z6146,Z1193,Z1193⟩,⟨(R (R Z2159 u44 44) u46 46),Z6983,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z386,(R (R Z5296 u62 62) u126 126),Z386,Z386⟩,⟨(R u93 Z1490 93),Z6358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨Z567,(R (R Z5589 u27 27) u91 91),Z567,Z567⟩,⟨(R Z1761 u97 97),Z6546,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2553 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4957,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z999 20),Z6000,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1973,(R Z6819 u88 88),Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R Z7769 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z290,Z5141,Z290,Z290⟩,⟨Z1215,Z6204,Z1215,Z1215⟩,⟨Z2205,(R (R Z7080 u16 16) u80 80),Z2205,Z2205⟩,Z3318⟩,⟨⟨Z465,(R (R Z5441 u62 62) u126 126),Z465,Z465⟩,⟨(R u29 Z1508 29),Z6416,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3680⟩,⟨⟨Z607,(R (R Z5652 u62 62) u126 126),Z607,Z607⟩,⟨Z1821,(R Z6600 u128 128),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7495,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4750⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4995 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z6052,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2032 39),Z6846,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u39 Z318 39),Z5213,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1347,Z6272,Z1347,Z1347⟩,⟨Z2239,(R (R Z7157 u44 44) u128 128),Z2239,Z2239⟩,Z3378⟩,⟨⟨Z498,(R (R Z5479 u62 62) u126 126),Z498,Z498⟩,⟨(R u93 Z1582 93),(R Z6456 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3758⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z5696 u27 27) u62 62) u91 91) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1850,Z6664,Z1850,Z1850⟩,⟨(R u120 Z2666 120),Z7553,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4783⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5060,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1143 u88 88),Z6108,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2078 u103 103),(R (R Z6886 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R Z3051 u91 91)⟩,⟨⟨Z354,(R (R Z5247 u27 27) u91 91),Z354,Z354⟩,⟨(R u124 Z1452 124),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2285 124),Z7240,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3463⟩,⟨⟨Z517,(R (R Z5531 u27 27) u91 91),Z517,Z517⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6496,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3816⟩,⟨⟨(R Z772 u80 80),(R (R Z5752 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1868,Z6755,Z1868,Z1868⟩,⟨Z2770,(R (R Z7645 u44 44) u88 88),Z2770,Z2770⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4903 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z984 u81 81) u84 84) u91 91),Z5974,(R (R (R Z984 u81 81) u84 84) u91 91),(R (R (R Z984 u81 81) u84 84) u91 91)⟩,⟨Z1956,(R (R Z6791 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u120 Z2872 120),(R Z7712 u44 44),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z275,(R (R Z5113 u62 62) u126 126),Z275,Z275⟩,⟨(R Z1197 u88 88),Z6156,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,(R Z7009 u44 44),Z2175,Z2175⟩,Z3211⟩,⟨⟨(R Z402 u88 88),(R (R Z5419 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1494 93),(R Z6374 u44 44),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R (R Z7336 u44 44) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5599,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u39 Z1770 39),Z6556,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4968,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1003 20),Z6008,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u39 Z1978 39),(R Z6823 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2942,(R Z7776 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z294,Z5150,Z294,Z294⟩,⟨(R u93 Z1287 93),Z6220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u44 44),(R Z7095 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3326⟩,⟨⟨Z475,(R (R Z5448 u27 27) u91 91),Z475,Z475⟩,⟨(R u93 Z1531 93),(R Z6424 u44 44),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3699⟩,⟨⟨(R Z614 u80 80),(R (R Z5657 u27 27) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1828,Z6614,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z7503 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4755⟩⟩,⟨⟨⟨Z141,Z5005,Z141,Z141⟩,⟨Z1098,Z6066,Z1098,Z1098⟩,⟨(R u39 Z2039 39),Z6850,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2999⟩,⟨⟨Z331,Z5222,Z331,Z331⟩,⟨Z1354,(R (R Z6298 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2270,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2270,Z2270⟩,Z3399⟩,⟨⟨Z502,(R (R Z5497 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1595 93),(R Z6464 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2482 u128 128),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3762⟩,⟨⟨(R Z718 u80 80),Z5708,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1855,(R Z6724 u44 44),Z1855,Z1855⟩,⟨(R u113 Z2708 113),(R Z7572 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4804⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5067,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1147 u88 88),Z6120,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3087 124)⟩,⟨⟨Z360,(R (R Z5252 u27 27) u91 91),Z360,Z360⟩,⟨(R u29 Z1468 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2290,Z7259,Z2290,Z2290⟩,Z3496⟩,⟨⟨Z543,(R (R Z5540 u62 62) u126 126),Z543,Z543⟩,⟨Z1730,Z6504,Z1730,Z1730⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7449 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3842⟩,⟨⟨Z883,(R (R Z5777 u62 62) u126 126),Z883,Z883⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2785 u126 126),(R Z7654 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R (R Z4838 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4911,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z991 20),(R Z5984 u88 88),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1963,(R Z6799 u44 44),Z1963,Z1963⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7735,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z282,Z5118,Z282,Z282⟩,⟨(R u20 Z1202 20),Z6178,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2183,(R (R Z7068 u16 16) u80 80),Z2183,Z2183⟩,Z3235⟩,⟨⟨(R u1 Z408 1),Z5425,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),Z6394,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z7356,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3637⟩,⟨⟨Z593,(R (R Z5606 u62 62) u126 126),Z593,Z593⟩,⟨Z1811,(R Z6576 u44 44),Z1811,Z1811⟩,⟨(R u49 Z2576 49),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4978,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1007 20),Z6020,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u39 Z1993 39),Z6831,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7829 u44 44) u128 128),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z298,(R (R Z5176 u62 62) u126 126),Z298,Z298⟩,⟨Z1310,Z6242,Z1310,Z1310⟩,⟨Z2220,(R Z7112 u88 88),Z2220,Z2220⟩,Z3335⟩,⟨⟨Z486,Z5457,Z486,Z486⟩,⟨Z1553,Z6436,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3715⟩,⟨⟨Z618,(R (R Z5666 u27 27) u91 91),Z618,Z618⟩,⟨Z1837,Z6624,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7511 u88 88) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5014,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1114,Z6078,Z1114,Z1114⟩,⟨Z2048,Z6861,Z2048,Z2048⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z343,(R (R Z5233 u62 62) u126 126),Z343,Z343⟩,⟨Z1358,(R (R Z6306 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2275,(R (R Z7194 u16 16) u80 80),Z2275,Z2275⟩,Z3451⟩,⟨⟨Z506,Z5510,Z506,Z506⟩,⟨(R Z1629 u16 16),(R Z6472 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7434 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3767⟩,⟨⟨Z722,Z5718,Z722,Z722⟩,⟨Z1859,(R Z6736 u88 88),Z1859,Z1859⟩,⟨Z2731,Z7599,Z2731,Z2731⟩,(R (R Z4814 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5089,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z6128,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z369,Z5261,Z369,Z369⟩,⟨(R u29 Z1476 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨Z556,(R (R Z5557 u62 62) u126 126),Z556,Z556⟩,⟨(R Z1737 u33 33),Z6520,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2527 49),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3848⟩,⟨⟨Z927,(R (R Z5816 u62 62) u126 126),Z927,Z927⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6772 u44 44),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u39 Z2806 39),(R (R Z7671 u44 44) u88 88),(R u39 Z2806 39),(R u39 Z2806 39)⟩,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4866 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5919,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1940,(R (R Z6782 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u120 Z2820 120),Z7691,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z247,Z5101,Z247,Z247⟩,⟨Z1186,Z6138,Z1186,Z1186⟩,⟨Z2156,Z6962,Z2156,Z2156⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z379 u16 16),(R (R Z5275 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩,⟨⟨(R Z563 u91 91),(R (R Z5579 u62 62) u126 126),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1756,Z6540,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4936,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z996 20),Z5994,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1969,(R Z6811 u44 44),Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z7746,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z287,(R (R Z5132 u27 27) u91 91),Z287,Z287⟩,⟨Z1209,Z6198,Z1209,Z1209⟩,⟨Z2188,(R (R (R Z7075 u16 16) u44 44) u80 80),Z2188,Z2188⟩,Z3263⟩,⟨⟨(R u65 Z447 65),Z5434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1503 29),Z6410,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3656⟩,⟨⟨Z601,(R (R Z5623 u62 62) u126 126),Z601,Z601⟩,⟨(R (R Z1817 u97 97) u103 103),Z6588,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z7490,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4991 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2002 39),Z6840,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u39 Z310 39),(R (R Z5210 u27 27) u91 91),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1336,Z6264,Z1336,Z1336⟩,⟨Z2236,(R Z7145 u44 44),Z2236,Z2236⟩,Z3359⟩,⟨⟨Z495,(R (R Z5471 u62 62) u126 126),Z495,Z495⟩,⟨(R u29 Z1568 29),(R Z6446 u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R (R Z7422 u16 16) u80 80) u128 128),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5678 u27 27) u62 62) u91 91) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1847,Z6656,Z1847,Z1847⟩,⟨(R u120 Z2660 120),(R Z7546 u44 44),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4774⟩⟩,⟨⟨⟨Z180,(R (R Z5056 u62 62) u126 126),Z180,Z180⟩,⟨Z1139,Z6088,Z1139,Z1139⟩,⟨(R u120 Z2073 120),(R Z6867 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z351 u103 103),Z5241,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u20 Z1427 20),(R (R Z6316 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2282 124),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3458⟩,⟨⟨Z511,(R (R Z5525 u27 27) u91 91),Z511,Z511⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6486 u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7440 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3799⟩,⟨⟨Z767,(R (R Z5741 u62 62) u126 126),Z767,Z767⟩,⟨Z1865,(R (R Z6749 u16 16) u80 80),Z1865,Z1865⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7637 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,(R (R Z4824 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4887 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z962 u17 17) u27 27),Z5968,(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨(R Z1948 u46 46),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2839 u103 103),Z7699,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z263,Z5106,Z263,Z263⟩,⟨Z1194,Z6148,Z1194,Z1194⟩,⟨Z2164,(R Z6991 u128 128),Z2164,Z2164⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z392,(R (R Z5301 u62 62) u126 126),Z392,Z392⟩,⟨(R u93 Z1491 93),Z6362,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3616⟩,⟨⟨Z568,(R (R (R (R Z5596 u27 27) u62 62) u91 91) u126 126),Z568,Z568⟩,⟨(R Z1762 u97 97),Z6548,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2554 113),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4964 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),(R Z6002 u44 44),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1974,(R Z6820 u88 88),Z1974,Z1974⟩,⟨(R u113 Z2933 113),Z7770,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z291,(R (R Z5146 u62 62) u126 126),Z291,Z291⟩,⟨(R u20 Z1218 20),(R Z6208 u44 44),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2209,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2209,Z2209⟩,Z3319⟩,⟨⟨Z466,Z5442,Z466,Z466⟩,⟨(R u93 Z1527 93),Z6418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7405 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3682⟩,⟨⟨Z611,(R (R Z5653 u27 27) u91 91),Z611,Z611⟩,⟨Z1822,(R Z6604 u44 44),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7497,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4751⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4996 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),(R Z6056 u88 88),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z2034 39),(R Z6847 u128 128),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u39 Z320 39),Z5215,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1348,Z6278,Z1348,Z1348⟩,⟨Z2240,(R (R Z7173 u16 16) u80 80),Z2240,Z2240⟩,Z3392⟩,⟨⟨Z499,Z5480,Z499,Z499⟩,⟨(R u93 Z1583 93),(R Z6458 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,Z3759⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5697 u27 27) u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1851,Z6676,Z1851,Z1851⟩,⟨(R u124 Z2668 124),(R Z7556 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4799⟩⟩,⟨⟨⟨Z189,(R (R Z5061 u27 27) u91 91),Z189,Z189⟩,⟨(R Z1144 u88 88),(R (R Z6109 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,(R Z6894 u44 44),Z2083,Z2083⟩,(R u124 Z3080 124)⟩,⟨⟨Z356,(R (R Z5248 u27 27) u91 91),Z356,Z356⟩,⟨(R u124 Z1455 124),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2286,Z7248,Z2286,Z2286⟩,Z3464⟩,⟨⟨Z519,Z5532,Z519,Z519⟩,⟨Z1712,Z6498,Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3817⟩,⟨⟨(R Z773 u80 80),Z5754,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1869,Z6756,Z1869,Z1869⟩,⟨(R u120 Z2772 120),(R Z7646 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4908,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),Z5978,(R (R (R Z986 u81 81) u84 84) u91 91),(R (R (R Z986 u81 81) u84 84) u91 91)⟩,⟨Z1957,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1957,Z1957⟩,⟨(R u120 Z2878 120),(R Z7722 u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z276,(R (R Z5115 u27 27) u91 91),Z276,Z276⟩,⟨(R Z1198 u88 88),Z6164,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,(R Z7016 u44 44),Z2176,Z2176⟩,Z3216⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5420,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1495 93),Z6378,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z7344,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3632⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5601,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1789 u33 33),Z6570,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4969,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1004 20),Z6012,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u39 Z1983 39),(R (R Z6828 u88 88) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,(R (R Z7781 u44 44) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z295,(R (R Z5155 u62 62) u126 126),Z295,Z295⟩,⟨(R u93 Z1299 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2214 u44 44),(R Z7100 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3327⟩,⟨⟨Z476,(R (R (R (R Z5452 u27 27) u62 62) u91 91) u126 126),Z476,Z476⟩,⟨(R u93 Z1532 93),Z6426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3706⟩,⟨⟨Z615,(R (R (R (R Z5661 u27 27) u62 62) u91 91) u126 126),Z615,Z615⟩,⟨Z1830,Z6616,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z7505 u44 44) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4756 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5010 u62 62) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1107,Z6068,Z1107,Z1107⟩,⟨Z2041,Z6854,Z2041,Z2041⟩,Z3011⟩,⟨⟨Z332,(R (R Z5223 u27 27) u91 91),Z332,Z332⟩,⟨Z1355,(R (R Z6300 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u124 Z2271 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3417⟩,⟨⟨Z503,Z5498,Z503,Z503⟩,⟨Z1606,(R (R Z6466 u44 44) u88 88),Z1606,Z1606⟩,⟨(R Z2483 u80 80),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3763⟩,⟨⟨(R Z719 u80 80),Z5710,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1856,Z6725,Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R (R Z7577 u88 88) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4806⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5071 u62 62) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1148,(R Z6122 u88 88),Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3088 124)⟩,⟨⟨Z363,(R (R (R (R Z5256 u27 27) u62 62) u91 91) u126 126),Z363,Z363⟩,⟨(R u29 Z1470 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z7266,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3506⟩,⟨⟨Z545,Z5542,Z545,Z545⟩,⟨(R Z1734 u33 33),(R Z6508 u44 44),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2522,(R (R Z7451 u16 16) u80 80),Z2522,Z2522⟩,Z3843⟩,⟨⟨(R u20 Z894 20),(R (R Z5788 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u109 Z1905 109),Z6769,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R (R Z7660 u44 44) u88 88),Z2787,Z2787⟩,(R (R Z4839 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4919 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),Z5986,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1965,(R Z6805 u128 128),Z1965,Z1965⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7739,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z283,(R (R Z5125 u62 62) u126 126),Z283,Z283⟩,⟨Z1203,Z6182,Z1203,Z1203⟩,⟨Z2184,(R (R Z7069 u16 16) u80 80),Z2184,Z2184⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z434 65),Z5426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),(R Z6402 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z7371,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3639⟩,⟨⟨Z594,Z5607,Z594,Z594⟩,⟨(R (R Z1812 u97 97) u103 103),Z6578,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4979 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1008 20),Z6024,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u39 Z1996 39),(R Z6832 u44 44),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z299,(R (R Z5181 u62 62) u126 126),Z299,Z299⟩,⟨Z1321,(R Z6246 u88 88),Z1321,Z1321⟩,⟨Z2222,(R (R Z7117 u88 88) u128 128),Z2222,Z2222⟩,Z3337⟩,⟨⟨Z488,Z5458,Z488,Z488⟩,⟨(R u29 Z1555 29),Z6438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3716⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5670 u27 27) u62 62) u91 91) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1840 u44 44),(R Z6630 u44 44),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,Z7516,Z2626,Z2626⟩,Z4769⟩⟩,⟨⟨⟨Z163,(R (R Z5019 u62 62) u126 126),Z163,Z163⟩,⟨Z1116,Z6080,Z1116,Z1116⟩,⟨(R u120 Z2068 120),(R Z6862 u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z3026 124)⟩,⟨⟨Z347,Z5234,Z347,Z347⟩,⟨Z1359,(R (R Z6308 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u124 Z2276 124),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3452⟩,⟨⟨Z507,Z5511,Z507,Z507⟩,⟨(R Z1630 u16 16),(R Z6476 u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7435 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3773⟩,⟨⟨Z724,Z5719,Z724,Z724⟩,⟨Z1860,Z6740,Z1860,Z1860⟩,⟨Z2734,(R Z7612 u44 44),Z2734,Z2734⟩,Z4815⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5090 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z6130,Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3098 124)⟩,⟨⟨Z372,Z5262,Z372,Z372⟩,⟨(R u29 Z1483 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩,⟨⟨(R Z559 u91 91),Z5558,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1749,Z6526,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3850⟩,⟨⟨Z928,(R (R Z5841 u62 62) u126 126),Z928,Z928⟩,⟨Z1924,Z6773,Z1924,Z1924⟩,⟨(R u39 Z2807 39),(R (R (R Z7672 u44 44) u88 88) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26379 ok26379)
