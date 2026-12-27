import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 139650862661696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 9372062999808240975958) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211049) (lf 1044912086343876620) (lf 7584211049) (lf 7584211049))) (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (node (lf 136902151184567) (lf 9298077834343338311710) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 1130538755796418572) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 8707836070477622345764) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 900814494413422636) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 9372026945722454507560) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 127553751547942) (lf 7315693637) (lf 7315693637)) (node (lf 17114833121) (lf 8707908156658962727000) (lf 17114833121) (lf 17114833121))) (node (node (lf 88859811120682653817520134) (lf 138549069316126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 9150404814656219037748) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1071975468972752984) (lf 7449976939) (lf 7449976939)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3342711) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 136353804124246) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 137997836402696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 1044913185855504398) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828891447050372) (lf 17046986878) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 6715389554328785485864) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 1071941932995690510) (lf 17114603743) (lf 17114603743)) (node (lf 1693419988264583256) (lf 1044953867785797670) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253979) (lf 963865983540813870) (lf 253979) (lf 253979)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 129754721378412) (lf 7047274535) (lf 7047274535)) (lf 1144052860462170336)) (node (node (lf 128105521160329) (lf 98967589650476) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162573) (lf 7527172402059630149686) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 630578719991365640) (lf 68726792233005) (lf 68726792233005)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 134702322573461) (lf 6715371534432717832222) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564384969) (lf 1130534357481406472) (lf 14564384969) (lf 14564384969)) (node (lf 139104933028021) (lf 828752501456273430) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722761) (lf 918841536971112478) (lf 9597722761) (lf 9597722761)) (node (lf 2056363) (lf 7379508369780556333096) (lf 2056363) (lf 2056363)) (node (lf 15101305049) (lf 1062934734277804054) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238713) (lf 972886377069330500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1843393) (lf 1116998271643877440) (lf 1843393) (lf 1843393)) (node (lf 127008023060679) (lf 9150395804158429397038) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 130852286480452) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 3020201997) (lf 117659421818926) (lf 3020201997) (lf 3020201997)) (node (lf 122059348295822) (lf 8855337980866691924032) (lf 122059348295822) (lf 122059348295822)) (node (lf 130307497500845) (lf 101164197216264) (lf 130307497500845) (lf 130307497500845)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 11437512784544503578662) (lf 9150368773764572102686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810635) (lf 85221546950668) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 90165322498084) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3556941829) (lf 900827139132686376) (lf 3556941829) (lf 3556941829)) (node (lf 1135012671898681516) (lf 8265042157312772997160) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 1130531060825522212) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 1044943972181082182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905692598437) (lf 1117010363385823299) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 8265060175009817395246) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1130537660177088582) (lf 136905372803301) (lf 136905372803301)) (lf 3522841)) (node (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 9150548940839411433544) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 1107960283043332104) (lf 132507192058031) (lf 132507192058031)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362461225) (lf 131954818023496) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215151126) (lf 9372063014101892137072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194641) (lf 9076861010750892507148) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (node (lf 136901614280873) (lf 9150548917749667250206) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810637) (lf 137998239055886) (lf 1810637) (lf 1810637)) (node (lf 9372063017957968363734) (lf 118759604551718) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870386419851410) (lf 1080958479508570156) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 7527055302971760164908) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 130852286480422) (lf 6778560549) (lf 6778560549)) (node (lf 17114800321) (lf 9076897092324469669996) (lf 17114800321) (lf 17114800321))) (node (node (lf 22542605918217) (lf 98967321215016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 8265060178308352278580) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 1130533264412213352) (lf 16040943819) (lf 16040943819)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 136354475212896) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 137997836648456) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 8707836058382994440206) (lf 2007157) (lf 2007157))) (node (node (lf 1215997190170861574) (lf 774708756708950046) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1548467) (lf 7895981175048344272936) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 85222083575828) (lf 2089183) (lf 2089183)) (node (lf 136905775554793) (lf 12348686404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 1116988376039227438) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755778) (lf 8855355984270085161004) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986798663) (lf 138005085356148) (lf 7986798663) (lf 7986798663)) (lf 1144050660901912768)) (node (node (lf 1044936279962452104) (lf 112161729380396) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 129757137707210) (lf 8855355989767643299894) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057873069) (lf 8559928836122088685576) (lf 132507057873069) (lf 132507057873069)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 9371702681051725103134) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272265) (lf 1130538755527983112) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 1044917583901917206) (lf 16980549861) (lf 16980549861))) (node (node (lf 9530605704) (lf 1080971123556745246) (lf 9530605704) (lf 9530605704)) (node (lf 4362575925) (lf 8264961092519480180776) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 137999715450916) (lf 876645) (lf 876645)) (node (lf 16711884985) (lf 118753162035268) (lf 16711884985) (lf 16711884985))) (node (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 8264961095818015064110) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820872) (lf 135250333057092) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227913)) (node (node (lf 90673421238057828838834188) (lf 138550143057966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978770662473870) (lf 8855355995265201438784) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8855504637150434525356) (lf 74772159954952) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669463) (lf 7379517371482252951582) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 85221547048972) (lf 1827019) (lf 1827019)) (node (lf 113038991888536552793096246) (lf 90165322743844) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237015) (lf 1080956280485314600) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 9371846801737359360040) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130534359360454692) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 1107994367903793222) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 92369580261406) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 8265105211006091182126) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 138003205521488) (lf 128108474212521) (lf 128108474212521)) (lf 3490079)) (node (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 14564352149) (lf 9298276015816687157320) (lf 14564352149) (lf 14564352149)) (node (lf 17114718443) (lf 9076861008551869251592) (lf 17114718443) (lf 17114718443)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 7583670313) (lf 117661435084876) (lf 7583670313) (lf 7583670313)) (node (lf 122610110881991) (lf 1130480481410842632) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194349) (lf 1044913185855160334) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 16107044931) (lf 1155085) (lf 1155085)) (node (lf 1116998273120764072) (lf 9150666011339979096094) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510338135) (lf 891797947900542990) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957162926262) (lf 118753161936934) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1543675913) (lf 1144008874291871788) (lf 1543675913) (lf 1543675913)) (node (lf 12953575609) (lf 8855256905078282829868) (lf 12953575609) (lf 12953575609)) (node (lf 16443613413) (lf 135250333057062) (lf 16443613413) (lf 16443613413)) (lf 16980582641)) (node (node (lf 57727112241161) (lf 112161460944936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679563) (lf 8855446060660679245876) (lf 1679563) (lf 1679563)) (node (lf 68727060930667) (lf 1130537662458789992) (lf 68727060930667) (lf 68727060930667)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412501) (lf 138554572243056) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882121) (lf 137997836746760) (lf 66526426882121) (lf 66526426882121)) (node (lf 13724936103172250566708) (lf 101165002522644) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222791) (lf 819744752982736926) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 7084333443002902364200) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 137998642053140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16712130745) (lf 972886383511928902) (lf 16712130745) (lf 16712130745))) (node (node (lf 10551960982613777399822) (lf 864791194952532022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940561512599404548) (lf 8855401020266358947884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 10402529348) (lf 16577798375) (lf 16577798375)) (lf 3195139)) (node (node (lf 3154485291) (lf 136350985551916) (lf 3154485291) (lf 3154485291)) (node (lf 129757137707148) (lf 9371909859828724056118) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091621) (lf 828752500516749320) (lf 139104396091621) (lf 139104396091621)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 9150359766565317345310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 1130484879725854732) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 1044917583902015510) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570224147) (lf 1144003926154002462) (lf 5570224147) (lf 5570224147)) (node (lf 8389107765) (lf 7527136365566029725736) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 137999715696676) (lf 942183) (lf 942183)) (node (lf 1040507) (lf 134148203872324) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 963882483530252364) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 7527136368864564609070) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487591464) (lf 972886381565771846) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195149)) (node (node (lf 130303739076749) (lf 109963242962996) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 9150548936441364922432) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 891787498379329544) (lf 1957999) (lf 1957999)) (lf 3244369))) (node (node (node (lf 4899020805) (lf 12885450816) (lf 4899020805) (lf 4899020805)) (node (lf 9076653869361651925142) (lf 7896071241543333707806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 8707755005684329529380) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5838921751) (lf 1135014319756378152) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 9298077839840896450600) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 10402431014) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902398014) (lf 1044953867785797712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 100066161770526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 8855446057362144362542) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835670185) (lf 138004547862608) (lf 136904835670185) (lf 136904835670185)) (lf 3227941)) (node (node (lf 61026049810471) (lf 139650191573046) (lf 61026049810471) (lf 61026049810471)) (node (lf 134155184308434) (lf 9298167931624653324364) (lf 134155184308434) (lf 134155184308434)) (node (lf 140203773452463) (lf 738667310071709708) (lf 140203773452463) (lf 140203773452463)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 1369155863667130408) (lf 138552156323916) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 118211661586583) (lf 1130485978969063432) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 972855590743736334) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 16644595832) (lf 11610988677) (lf 11610988677)) (node (lf 1007677) (lf 9372062969021915398174) (lf 1007677) (lf 1007677)) (node (lf 6376054815) (lf 972862741193359374) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393817) (lf 118753162035238) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1261056275651919880) (lf 900815593925050414) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581241) (lf 7379562415175108132908) (lf 1581241) (lf 1581241)) (node (lf 1892455) (lf 138001998348358) (lf 1892455) (lf 1892455)) (lf 16980517057)) (node (node (lf 7046766601) (lf 136350717116456) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 9150666023434607001652) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 1099008061853302892) (lf 68727060930605) (lf 68727060930605)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 11363716799950764785684) (lf 139654889193596) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288969) (lf 1130531058946473992) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 972858889278717972) (lf 16980549875) (lf 16980549875))) (node (node (lf 1433743) (lf 900809546275553310) (lf 1433743) (lf 1433743)) (node (lf 1466539) (lf 8264925063722461151272) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 138001058545686) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16712114409) (lf 134152767570000) (lf 16712114409) (lf 16712114409))) (node (node (lf 14966579351) (lf 1116992774085738550) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504384708614) (lf 9150666019036560490540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 127553751547972) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 16040845511) (lf 9372026953419035902006) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091565) (lf 74772159709192) (lf 139104396091565) (lf 139104396091565)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 11543273516) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 7379481342685233922078) (lf 1499191) (lf 1499191)) (node (lf 778267) (lf 85221546704908) (lf 778267) (lf 778267)) (node (lf 69827109511255) (lf 8781623039076013375510) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12013723795) (lf 878297596123529256) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 9298023796645367906344) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 137999715794980) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 1071984262045827140) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414891845003001860) (lf 1135019269370642508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 9371810776238875213870) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 1062958374113345606) (lf 132506789404841) (lf 132506789404841)) (lf 3244303)) (node (node (lf 1062944631225090188) (lf 131953475846196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512451469747699730) (lf 9372026958916594040896) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13503521126143666995246) (lf 972852292208951304) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3424599))) (node (node (node (lf 11342520453) (lf 13423370312) (lf 11342520453) (lf 11342520453)) (node (lf 106115288719541) (lf 9371846796239801221150) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 1071941932861472780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775308983) (lf 1071946878650286116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171532435) (lf 878297596391964716) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 9371909852132142661672) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 10402529318) (lf 7852597349) (lf 7852597349)) (node (lf 17114783935) (lf 1108013059601662032) (lf 17114783935) (lf 17114783935))) (node (node (lf 30239321546759) (lf 117658348077086) (lf 30239321546759) (lf 30239321546759)) (node (lf 99135754527527676485877768) (lf 9372062977818008420398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150634525732254580904) (lf 138005219033168) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162407)) (node (node (lf 130854635823274) (lf 123158187999296) (lf 130854635823274) (lf 130854635823274)) (node (lf 134155184259220) (lf 9298276018015710412876) (lf 134155184259220) (lf 134155184259220)) (node (lf 1974385) (lf 1044912086343778316) (lf 1974385) (lf 1974385)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 3154485289) (lf 112163608428616) (lf 3154485289) (lf 3154485289)) (node (lf 65426780905495) (lf 9150666047623862812768) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211025) (lf 1062926485121794060) (lf 7584211025) (lf 7584211025))) (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (node (lf 136901614297257) (lf 9371864810638310735902) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843421) (lf 698140415144149006) (lf 1843421) (lf 1843421)) (node (lf 140204310323383) (lf 9076861023945032040484) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 918828892922937388) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 9372062974519473537064) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 138004279394342) (lf 7315693605) (lf 7315693605)) (node (lf 17114833089) (lf 9076861052532334362712) (lf 17114833089) (lf 17114833089))) (node (node (lf 88859811120685952352403462) (lf 139648580960286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845983430) (lf 8855301945472603127860) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040960235) (lf 1130534362850115672) (lf 16040960235) (lf 16040960235)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 101165472743432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 1062927584633421838) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 17046683715) (lf 1171471) (lf 1171471)) (node (lf 417819) (lf 7084324435803647606824) (lf 417819) (lf 417819)) (node (lf 1827031) (lf 1130534357884059662) (lf 1827031) (lf 1827031)) (node (lf 1693419988264484952) (lf 1071975465952673830) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 8855337969871575646252) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 138004548485228) (lf 7986864231) (lf 7986864231)) (lf 1144052860462170304)) (node (node (lf 101166412497032) (lf 100067101294636) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 9150485880549023481910) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 639585916427550728) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447589) (lf 8264898036627138740254) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885015) (lf 1098963530357309448) (lf 16711885015) (lf 16711885015)) (node (lf 16712114405) (lf 738672807629848598) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171597) (lf 963857187447529502) (lf 1171597) (lf 1171597)) (node (lf 2056347) (lf 7084369471799921393704) (lf 2056347) (lf 2056347)) (node (lf 1843421) (lf 1071941933532561430) (lf 1843421) (lf 1843421)) (node (lf 136905641107641) (lf 1044943972181000260) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15033958558) (lf 1144019869408149568) (lf 15033958558) (lf 15033958558)) (node (lf 118210990497927) (lf 7084369475098456277038) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 138004682096708) (lf 66528037642281) (lf 66528037642281)) (lf 3383707)) (node (node (lf 7315234853) (lf 123156980039726) (lf 7315234853) (lf 7315234853)) (node (lf 130855441318030) (lf 9150485886046581620800) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127393965) (lf 972878683709308936) (lf 139104127393965) (lf 139104127393965)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (node (lf 11437512784544503578646) (lf 9371729702649489375262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056413) (lf 137998105083916) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 972867685371396132) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12147925139) (lf 918826688060915747) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 1062958370958999622) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517145063557) (lf 1117010368419266646) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852101) (lf 8855355985369596788782) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388489) (lf 1107994370387132486) (lf 132506789388489) (lf 132506789388489)) (lf 3359007)) (node (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 9150593976835685220424) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 8560262102494514708488) (lf 17114734831) (lf 17114734831)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 7583686697) (lf 136352864600136) (lf 7583686697) (lf 7583686697)) (node (lf 103367511405016791359471638) (lf 9372081028500401651824) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584161873) (lf 738668409583337486) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (node (lf 1116998273120780468) (lf 9298122870339612098590) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2072797) (lf 138001058480142) (lf 2072797) (lf 2072797)) (node (lf 9372063017957968363702) (lf 127555697704998) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870385950048390) (lf 1080971124496269356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 8855220876281263800364) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 138004682096678) (lf 15906709733) (lf 15906709733)) (lf 17114734817)) (node (node (lf 57727112241189) (lf 100066832859176) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258696) (lf 8855355988668131672116) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 1071984265065775208) (lf 16040943787) (lf 16040943787)) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 16308920467) (lf 138553498501216) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348809) (lf 891797947497889800) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867061) (lf 9076861011850404134926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671480971) (lf 878296495940796446) (lf 10671480971) (lf 10671480971)) (node (lf 1548459) (lf 8855211866882985787432) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 138001058529300) (lf 1826975) (lf 1826975)) (node (lf 136905775554745) (lf 118759604551748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551816850382935736334) (lf 1135014320159031342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953832472922519257092) (lf 9150503889449974857772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798631) (lf 138005219573878) (lf 7986798631) (lf 7986798631)) (lf 1135043461647171776)) (node (node (lf 127555698237576) (lf 117659287601196) (lf 127555698237576) (lf 127555698237576)) (node (lf 120960038027404) (lf 9150503894947532996662) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104127639757) (lf 666607517010395144) (lf 139104127639757) (lf 139104127639757)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 10940039198) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 6715389548831227346974) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 698136016963354636) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461493) (lf 1071939182068793366) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1204243) (lf 1116982328389730334) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 9150404808059149271080) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 101166076878884) (lf 942181) (lf 942181)) (node (lf 136904835801273) (lf 127550328799300) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417827) (lf 1117002669690388552) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 8855256906177794457646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820840) (lf 138005219033156) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293449)) (node (node (lf 130303739125925) (lf 139649654702126) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 9150503900445091135552) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 972852292208853000) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490125))) (node (node (node (lf 891795199122014343) (lf 12214362166) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 135801968418967) (lf 8264961087021922041886) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 137998105182220) (lf 2056415) (lf 2056415)) (node (lf 140204444672243) (lf 972867685371641892) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 2080563219) (lf 1080971124227833896) (lf 2080563219) (lf 2080563219)) (node (lf 8523358271) (lf 7896125290236420390952) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1107975678689460260) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 8560262136579375169606) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436549) (lf 94568603549726) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 8855401021365870575662) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803273) (lf 127553751547984) (lf 136905372803273) (lf 136905372803273)) (lf 3522847)) (node (node (lf 4228243471) (lf 131953610063926) (lf 4228243471) (lf 4228243471)) (node (lf 16443482329) (lf 9372062992111659581512) (lf 16443482329) (lf 16443482329)) (node (lf 140203773485231) (lf 7969633027961332547596) (lf 140203773485231) (lf 140203773485231)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 7583834157) (lf 123158993305676) (lf 7583834157) (lf 7583834157)) (node (lf 135804250415303) (lf 698136016694919176) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194345) (lf 101164599869454) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797121270128132100) (lf 16107724912) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516157) (lf 9298239963929923944478) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 1130512367651176462) (lf 8523620447) (lf 8523620447)) (node (lf 9372058511608756486326) (lf 127550328700966) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5972877333) (lf 819750800632234030) (lf 5972877333) (lf 5972877333)) (node (lf 1581247) (lf 9150404810258172526636) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 138005219033126) (lf 15906676901) (lf 15906676901)) (lf 16980582625)) (node (node (lf 2751766537) (lf 117659019165736) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 9150593965840568942644) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712141) (lf 1130538761970434152) (lf 62129722712141) (lf 62129722712141)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 139654083887216) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 972862740790706184) (lf 5973401673) (lf 5973401673)) (node (lf 139104933028083) (lf 81369229721620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171591) (lf 878301993499017246) (lf 1171591) (lf 1171591)) (node (lf 1564843) (lf 7379481348182792060968) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 1062934734143586324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775456473) (lf 118759604551760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664369572064459407374) (lf 900819991971561526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 16844980292) (lf 15638257863) (lf 15638257863)) (lf 3293443)) (node (node (lf 11745468587) (lf 138550008840236) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 8855446061760190873654) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823949) (lf 738665111048454152) (lf 132507057823949) (lf 132507057823949)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 11274838056) (lf 1543626759) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 9297933719155262193694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 698140415009931276) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 1062931982679932950) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 7896071247040891846696) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843)) (node (lf 2072827) (lf 135247849717828) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1080976068271767619) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 7896071250339426730030) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 1130522267014070342) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244301)) (node (node (lf 130304812884109) (lf 112162266251316) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271052884082760) (lf 9371909865326282195008) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 7969885227341442498568) (lf 69826572574767) (lf 69826572574767)) (lf 3342675))) (node (node (node (lf 9740205152082650513412) (lf 13087801408) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107986675685277846) (lf 7527172388865490616350) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 972867685371740196) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650327059) (lf 1144006675268616232) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243487) (lf 9371864816135868874792) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 16844881958) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544365527102) (lf 1062968266563715152) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526037914533249156) (lf 105563719991326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 9150593962542034059310) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 130852286480464) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260709)) (node (node (lf 61026049810447) (lf 109964048269376) (lf 61026049810447) (lf 61026049810447)) (node (lf 120960776290452) (lf 9150666036628746534988) (lf 120960776290452) (lf 120960776290452)) (node (lf 16040911023) (lf 7969732107153134878732) (lf 16040911023) (lf 16040911023)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 738675560167014408) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896979) (lf 1044913185855406094) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758472325) (lf 16912769148) (lf 13758472325) (lf 13758472325)) (node (lf 516147) (lf 9372080983420424912926) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 1044920335231418382) (lf 8523603999) (lf 8523603999)) (node (lf 66528440295513) (lf 127550328799270) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 153937533648916) (lf 900827139535339566) (lf 153937533648916) (lf 153937533648916)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 16845832272) (lf 7449944167) (lf 7449944167)) (lf 16712081633)) (node (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 7379562420672666271798) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1130537662727225452) (lf 62129722466349) (lf 62129722466349)) (lf 3506491))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 101716973740197) (lf 6346436652957855711262) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120967257) (lf 1062934733338279944) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576181) (lf 1044916484390387732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 10671480967) (lf 10671480967)) (node (lf 1466523) (lf 9371729708147047514152) (lf 1466523) (lf 1466523)) (node (lf 1585320401323098192) (lf 85222218039318) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16712114393) (lf 1044953873154637912) (lf 16712114393) (lf 16712114393))) (node (node (lf 8191210140077751713934) (lf 900825489529700416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430052551) (lf 9372026947921477763116) (lf 14430052551) (lf 14430052551)) (node (lf 1108016365787996358) (lf 138004279394372) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3416479)) (node (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 14966907023) (lf 9298276005921082507318) (lf 14966907023) (lf 14966907023)) (node (lf 132507057627309) (lf 972852292208607240) (lf 132507057627309) (lf 132507057627309)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 13087637548) (lf 4764917767) (lf 4764917767)) (node (lf 65424633258007) (lf 7527055295275178770462) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608356753915930) (lf 137998104838156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511223) (lf 9076770944255903072278) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161207443) (lf 810740302842593320) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 9371810772940340330536) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 972867689868099620) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 1108013059601662020) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 1144026463994478659) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 7527172397661583638574) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 1130533262130511942) (lf 136904835915977) (lf 136904835915977)) (lf 3326223)) (node (node (lf 1062952877763674252) (lf 136351522422836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761491) (lf 8855355999663247949896) (lf 1761491) (lf 1761491)) (node (lf 16175194347) (lf 1044909887320621064) (lf 16175194347) (lf 16175194347)) (lf 3490135))) (node (node (node (lf 13490004101) (lf 13691543628) (lf 13490004101) (lf 13490004101)) (node (lf 101717107974313) (lf 7896125284738862252062) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1130534357749841932) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 1098968476817162276) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 8855446054063609479208) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 16844980262) (lf 7047258181) (lf 7047258181)) (node (lf 9408965512754617893054) (lf 1071986461069115472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88858040197222780681601030) (lf 123155906297886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906183) (lf 7084369478396991160372) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579047833768) (lf 1130531064315183192) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211559)) (node (node (lf 130853629149326) (lf 131954281152576) (lf 130853629149326) (lf 130853629149326)) (node (lf 134155184308372) (lf 9372062994310682837068) (lf 134155184308372) (lf 134155184308372)) (node (lf 62129856946281) (lf 891789697402585100) (lf 62129856946281) (lf 62129856946281)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 4362461229) (lf 117661166649416) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215151174) (lf 9298240000213807661152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695761) (lf 1107962482066587660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (node (lf 106115288703145) (lf 8265105202209998159902) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305037) (lf 738675560569667598) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 12348588070) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003734659206) (lf 918841537910636588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 7084333445201925619756) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 129752774836262) (lf 7852564549) (lf 7852564549)) (node (lf 17114800369) (lf 9076861061328427384936) (lf 17114800369) (lf 17114800369))) (node (node (lf 1384489) (lf 94569274638376) (lf 1384489) (lf 1384489)) (node (lf 118760746303624) (lf 9150449850652492824628) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726091) (lf 1130537661385048152) (lf 15906726091) (lf 15906726091)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 139652339056726) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 138001058430984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 1071934784022380558) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961448981879698046982) (lf 17047249022) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 94905178124558540946620442) (lf 7379472340983537303592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 738675560972320788) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988130267224) (lf 1108015258624950310) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1269907) (lf 1080959579020197934) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 7896125292435443646508) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 130854233006190) (lf 7449927751) (lf 7449927751)) (lf 1144052860462039232)) (node (node (lf 127555698237604) (lf 105564659515436) (lf 127555698237604) (lf 127555698237604)) (node (lf 100344827939109294114947140) (lf 9371846809433940754486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 639585918440816648) (lf 139104396091627) (lf 139104396091627)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 9150341752166807830558) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 1130537656016338952) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641205941) (lf 101165136740374) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171593) (lf 963857187447791646) (lf 1171593) (lf 1171593)) (node (lf 9224227824150015983770) (lf 7379517376979811090472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843417) (lf 1130538756467507222) (lf 1843417) (lf 1843417)) (node (lf 16712016089) (lf 1071965570347876420) (lf 16712016089) (lf 16712016089))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 15503909063) (lf 7379517380278345973806) (lf 15503909063) (lf 15503909063)) (node (lf 62129453998121) (lf 134150821412932) (lf 62129453998121) (lf 62129453998121)) (lf 3178761)) (node (node (lf 7315234829) (lf 131953073193006) (lf 7315234829) (lf 7315234829)) (node (lf 130856783528078) (lf 9298059838636526469184) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007368016167116) (lf 1044936277747367944) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375433))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 11437512780695877238806) (lf 8264952079822667284510) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 69826975162455) (lf 101166076264484) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12147925125) (lf 918841537642201128) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 9150485872852442087464) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547)) (node (lf 16980549869) (lf 1071965570347958342) (lf 16980549869) (lf 16980549869))) (node (node (lf 125906229469349) (lf 1144031964036055126) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 9298077843139431333934) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1130538759688732742) (lf 132506789388457) (lf 132506789388457)) (lf 3408159)) (node (node (lf 3154468879) (lf 112162400469046) (lf 3154468879) (lf 3154468879)) (node (lf 16309182611) (lf 9150666034429723279432) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 8707836055084459556872) (lf 140203907735727) (lf 140203907735727)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 7583834159) (lf 138551887888456) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215052822) (lf 9372081032898448162936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992464) (lf 78070694592526) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 1116994424628740264) (lf 9371909846634584522782) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980353229) (lf 85221681168398) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968232630) (lf 108856349327398) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 963870386419851398) (lf 1116987276527599660) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 134150821412902) (lf 16443580645) (lf 16443580645)) (lf 17114734785)) (node (node (lf 2751782921) (lf 105564391079976) (lf 2751782921) (lf 2751782921)) (node (lf 127557845983368) (lf 9150503893848021368884) (lf 127557845983368) (lf 127557845983368)) (node (lf 9224444023324234301610) (lf 1130534363923857512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 139653010145376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 1130512367248523272) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936103172250681396) (lf 675621313334919188) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222795) (lf 783715955963707422) (lf 11745222795) (lf 11745222795)) (node (lf 1548443) (lf 9371720700947792756776) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 85222083821588) (lf 17114587295) (lf 17114587295)) (node (lf 16712130793) (lf 127555697705028) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960965571011592206) (lf 1144009973803499566) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 108862053597252) (lf 6912794663) (lf 6912794663)) (lf 3162371)) (node (node (lf 1044936279962452104) (lf 123156845821996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1062970472097464460) (lf 8265105215404137693238) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639725) (lf 675614716265152520) (lf 139104127639725) (lf 139104127639725)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 10603749406) (lf 1543577607) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 7527046288075924013086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 1130481581190922252) (lf 16711885001) (lf 16711885001)) (node (lf 16980549813) (lf 891795194960723990) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 1116999920575774750) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 9371765736944066543656) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 138001058660388) (lf 827427) (lf 827427)) (node (lf 9187586568371679461560) (lf 129749620490308) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351843) (lf 1144024267454660680) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9150404811357684154414) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 108862053679174) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326217)) (node (node (lf 130303739125901) (lf 100067638165556) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 9298077853035035983936) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 1044909887320522760) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178833))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (node (lf 855785096552530070) (lf 8855256897381701435422) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1826971) (lf 972862741059141644) (lf 1826971) (lf 1826971)) (node (lf 136905775538391) (lf 1044925280483311652) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691241495) (lf 1116999921246863400) (lf 3691241495) (lf 3691241495)) (node (lf 4228309039) (lf 8855355982071061905448) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 12349300774) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529118) (lf 8707836089169320017990) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6641602578041397330052) (lf 95668115193886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 9150548926545760272430) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 138004279394384) (lf 136905372803241) (lf 136905372803241)) (lf 3178789)) (node (node (lf 7449468943) (lf 136351656640566) (lf 7449468943) (lf 7449468943)) (node (lf 14832836757) (lf 9150548943038434689100) (lf 14832836757) (lf 14832836757)) (node (lf 16040943791) (lf 828744804203675660) (lf 16040943791) (lf 16040943791)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 7583834153) (lf 131955086458956) (lf 7583834153) (lf 7583834153)) (node (lf 119311441649815) (lf 1130481580922486792) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 891790796243107854) (lf 16175177961) (lf 16175177961))) (node (node (lf 11610988683) (lf 16644333688) (lf 11610988683) (lf 11610988683)) (node (lf 499763) (lf 9372026940224896368670) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 85221681266702) (lf 6510338079) (lf 6510338079)) (node (lf 2039929) (lf 108857020432422) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 864786796906020910) (lf 5972877321) (lf 5972877321)) (node (lf 12953559225) (lf 9297978762848117375020) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 12349300804) (lf 16443547813) (lf 16443547813)) (lf 16980582593)) (node (node (lf 7046766629) (lf 123156577386536) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 1071986464089030764) (lf 68726792478797) (lf 68726792478797)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8120901719) (lf 1130522262853320712) (lf 8120901719) (lf 8120901719)) (node (lf 16712114419) (lf 1044916484390289428) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745353871) (lf 864780749256523806) (lf 11745353871) (lf 11745353871)) (node (lf 1564827) (lf 7527055300772736909352) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 1071941933398343700) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775456441) (lf 127555697705040) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671546511) (lf 963870386754863158) (lf 10671546511) (lf 10671546511)) (node (lf 12027736542807803314182) (lf 8855446056262632734764) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 118757658394692) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 9371954895824997842998) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823917) (lf 101164196872200) (lf 132507057823917) (lf 132507057823917)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 13087604776) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 9371720695450234617886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007709) (lf 738675560435449868) (lf 1007709) (lf 1007709)) (node (lf 69827109511283) (lf 1071939182068891670) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 8265006128515753967656) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 1044953867785797700) (lf 2089211) (lf 2089211))) (node (node (lf 29140078370853) (lf 1080976073842098252) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 1044943975603830854) (lf 136905372803303) (lf 136905372803303)) (lf 3162383)) (node (node (lf 846771849111306380) (lf 117659824472116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271053890756680) (lf 8855446067257749012544) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826438324271) (lf 8560181037701221892104) (lf 69826438324271) (lf 69826438324271)) (lf 3359063))) (node (node (node (lf 11342520455) (lf 13423108168) (lf 11342520455) (lf 11342520455)) (node (lf 1107989974287310998) (lf 8855337962174994251806) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 136905775440087) (lf 1044925280483409956) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447049751) (lf 1144021519011135528) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 8855401018067335692328) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 108862053597222) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 1071975465952673872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113556504708) (lf 109961766567966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 9371954891426951331886) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063144) (lf 138004682096720) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309861)) (node (node (lf 61026049777679) (lf 112163071557696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854691476) (lf 9298239989218691383372) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114718383) (lf 76971183210508) (lf 17114718383) (lf 17114718383)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 123159664394326) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1130493675550572552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 891790796914212878) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 16912449603) (lf 13758734477) (lf 13758734477)) (node (lf 516123) (lf 6420241649148895789096) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 1130531059349127182) (lf 15101321431) (lf 15101321431)) (node (lf 66528306077785) (lf 129749620490278) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 153937533648904) (lf 918841538044854318) (lf 153937533648904) (lf 153937533648904)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 138003206307928) (lf 7986815079) (lf 7986815079)) (lf 16712081601)) (node (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 7896071254737473241142) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 1108015261108060268) (lf 68726792429645) (lf 68726792429645)) (lf 3522875))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 6420223629252828135454) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901705) (lf 1130533257969762312) (lf 8120901705) (lf 8120901705)) (node (lf 16443662517) (lf 1062930883168305172) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222791) (lf 900827138461597726) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 6715425583125804515368) (lf 2056371) (lf 2056371)) (node (lf 15101321433) (lf 891797948437413910) (lf 15101321433) (lf 15101321433)) (node (lf 16712114361) (lf 1108015263054217324) (lf 16712114361) (lf 16712114361))) (node (node (lf 1581215) (lf 963875884313002048) (lf 1581215) (lf 1581215)) (node (lf 15503794375) (lf 9372080991117006307372) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 129752774836292) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 8633859947400709554314) (lf 109962840309806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040648847) (lf 9372080996614564446262) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590605) (lf 101164197117960) (lf 139104127590605) (lf 139104127590605)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 101165472776204) (lf 1827037) (lf 1827037)) (node (lf 66528440279127) (lf 9076861016248450646038) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 7748434236364146507923) (lf 819747502097350696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 7527172394363048755240) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1130522264732368932) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 1108015258624950340) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413531813) (lf 1080981569252753494) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745223) (lf 9150485876150976970798) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915945) (lf 1071965573368102982) (lf 136904835915945) (lf 136904835915945)) (lf 3408153)) (node (node (lf 8707709974640019669132) (lf 138550545711156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 9150503904843137646664) (lf 1990867) (lf 1990867)) (node (lf 132507192090799) (lf 1062924286098538504) (lf 132507192090799) (lf 132507192090799)) (lf 3539287))) (node (node (node (lf 13490266249) (lf 13690830915) (lf 13490266249) (lf 13490266249)) (node (lf 136901614297269) (lf 8855355976573503766558) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 1098963530625744908) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1107975676206120996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 9371954888128416448552) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 118757658394662) (lf 7047258149) (lf 7047258149)) (node (lf 17114833145) (lf 1108015258624950352) (lf 17114833145) (lf 17114833145))) (node (node (lf 88859811120685952419553314) (lf 131951999451166) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119310502125705) (lf 8264961099116549947444) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052578913616040) (lf 1062968269717995608) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227943)) (node (node (lf 1071961176664260750) (lf 136352327729216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 8707754992490189996044) (lf 62129856946257) (lf 62129856946257)) (lf 3228009))))) (node (node (node (node (node (lf 548875) (lf 3309933) (lf 548875) (lf 548875)) (node (lf 7583686701) (lf 123158724870216) (lf 7583686701) (lf 7583686701)) (node (lf 103366625961301253300994070) (lf 9372026976508780085344) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584194665) (lf 8707836057283482812428) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (node (lf 136902151184565) (lf 8855401012569777553438) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 85221680922638) (lf 16980386013) (lf 16980386013)) (node (lf 135805189939383) (lf 12348686374) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963857191810515078) (lf 963864889196724268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 7379481350381815316524) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 138004547862566) (lf 7852564517) (lf 7852564517)) (node (lf 17114800353) (lf 9076870070726705397868) (lf 17114800353) (lf 17114800353))) (node (node (lf 2751782949) (lf 95668786282536) (lf 2751782949) (lf 2751782949)) (node (lf 127556839325832) (lf 8855337974269622157364) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726059) (lf 1062977065811017832) (lf 15906726059) (lf 15906726059)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 131956428636256) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 85221278515208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 8560262105793049591822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1215997189164187654) (lf 878294296917508126) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564861) (lf 7527046293573482151976) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111)) (node (lf 16712130805) (lf 108863999754308) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269899) (lf 1080971124630487086) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 8265060173910305767468) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 138004682702958) (lf 7449927719) (lf 7449927719)) (lf 1144052859925168320)) (node (node (lf 127554691563656) (lf 109962706092076) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114947084) (lf 7896125297933001785398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 7969633025762309292040) (lf 132507057873101) (lf 132507057873101)) (lf 3506497))) (node (node (node (lf 738671712145571973) (lf 3506559) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 134702591025317) (lf 9297915704756752678942) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043081) (lf 1107970729612066824) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114357) (lf 82468741349398) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155209) (lf 1080950779504255006) (lf 1155209) (lf 1155209)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 90170355662884) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 1098987168514752580) (lf 16712016057) (lf 16712016057))) (node (node (lf 319523) (lf 963880277192015939) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 7527091332868290822190) (lf 14430036103) (lf 14430036103)) (node (lf 66527500509225) (lf 138005084799044) (lf 66527500509225) (lf 66527500509225)) (lf 3211529)) (node (node (lf 59926403915789) (lf 136351119769646) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783495310) (lf 9371846814931498893376) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368016167084) (lf 891787497708224520) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539273))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503480342) (lf 9371756724247253647390) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 1044936279626416164) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966046916740) (lf 1008898686447255592) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592303) (lf 9298059825442386935848) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515)) (node (lf 16980549853) (lf 1098987168514834502) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517413499013) (lf 1135039060579942512) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 9371864819434403758126) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 118757658394704) (lf 136904835899561) (lf 136904835899561)) (lf 3440927)) (node (node (lf 3154436111) (lf 117659958689846) (lf 3154436111) (lf 3154436111)) (node (lf 16443449555) (lf 9372026963314640552008) (lf 16443449555) (lf 16443449555)) (node (lf 16175194287) (lf 9076770936559321677832) (lf 16175194287) (lf 16175194287)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (node (lf 4362444841) (lf 139651399532616) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748167) (lf 698134917183275016) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 972855590743490574) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1116998273120780456) (lf 8855446048566051340318) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1826911) (lf 137998239301646) (lf 1826911) (lf 1826911)) (node (lf 9150697582724241866934) (lf 5369266214) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026205551422750854) (lf 1135014320024813612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028284) (lf 9150395803058917769260) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 138005084799014) (lf 15638241445) (lf 15638241445)) (lf 17114603713)) (node (node (lf 7046766631) (lf 109962437656616) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 8265105214304626065460) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1099005862830047336) (lf 1941613) (lf 1941613)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 85221278613512) (lf 6510288983) (lf 6510288983)) (node (lf 13724918087124272316468) (lf 738671708118220820) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1171595) (lf 878297595452440606) (lf 1171595) (lf 1171595)) (node (lf 2056381) (lf 6715398561528040243240) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 85222083919892) (lf 1843297) (lf 1843297)) (node (lf 16712130777) (lf 108863999836230) (lf 16712130777) (lf 16712130777))) (node (node (lf 10551960982613777399830) (lf 1144021519413788718) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 138001997414468) (lf 16040927463) (lf 16040927463)) (lf 3187075)) (node (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 9298122883533751631926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900154029) (lf 7969669054559328321544) (lf 130307900154029) (lf 130307900154029)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759972) (lf 7895981169550786134046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454570696) (lf 698139315498287116) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16443547829) (lf 972859988790345750) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422740499) (lf 1135014319085289502) (lf 3422740499) (lf 3422740499)) (node (lf 4094074925) (lf 7379562412976084877352) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 90170355908644) (lf 876647) (lf 876647)) (node (lf 1024123) (lf 130849266335812) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 963882476215304259) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 9371765740242601426990) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 138001997496390) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178765)) (node (node (lf 130304812884133) (lf 105565196386356) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 1098953083654275080) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211601))) (node (node (node (lf 4899020807) (lf 12886237248) (lf 4899020807) (lf 4899020807)) (node (lf 1107989974287311026) (lf 9297978755151535980574) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1728715) (lf 1130522263121756172) (lf 1728715) (lf 1728715)) (node (lf 136905775538359) (lf 891802891542118436) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838725143) (lf 1134999476013858856) (lf 5838725143) (lf 5838725143)) (node (lf 4228309023) (lf 9150503887250951602216) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 16845832230) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529086) (lf 9076861042636729712710) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113757855906) (lf 98966650126366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333810761) (lf 9298122879135705120814) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 129752774836304) (lf 132506789159081) (lf 132506789159081)) (lf 3195173)) (node (node (lf 25841409253391) (lf 138550679928886) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449493) (lf 8855446073854818779212) (lf 16443449493) (lf 16443449493)) (node (lf 17114718439) (lf 7305649320498383061004) (lf 17114718439) (lf 17114718439)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 1369155862459154472) (lf 136353133035596) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 135804250415255) (lf 698140414741495816) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 78070694838286) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13758472331) (lf 16643981379) (lf 13758472331) (lf 13758472331)) (node (lf 499739) (lf 9298275992726942973982) (lf 499739) (lf 499739)) (node (lf 8523604055) (lf 137998239399950) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 972886377069330470) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5972860937) (lf 878307492130979886) (lf 5972860937) (lf 5972860937)) (node (lf 1581245) (lf 9371765739143089799212) (lf 1581245) (lf 1581245)) (node (lf 1099008067021611172) (lf 16845832260) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 16980517089)) (node (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 9371954894725486215220) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 1130534364192292972) (lf 68727060930637) (lf 68727060930637)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 11363716799950764785700) (lf 139654620758136) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526963769417) (lf 1044920334828765192) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641320629) (lf 891794095449096212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302671) (lf 878307491057238046) (lf 1302671) (lf 1302671)) (node (lf 2056383) (lf 7895990182247599030312) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 85222217793558) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775325369) (lf 129754720993360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819095703) (lf 963870381587324982) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 9298167914032467279916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 138003205521476) (lf 16040911047) (lf 16040911047)) (lf 3326211)) (node (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 9150666024534118629430) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091597) (lf 74771354402824) (lf 139104396091597) (lf 139104396091597)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 11544059948) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 6715398556030482104350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778323) (lf 1130493675819008012) (lf 778323) (lf 778323)) (node (lf 69827109511271) (lf 1098960780235767830) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 14161191059) (lf 783718705078321192) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 9150449844055423057960) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 90170356006948) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 1062968266563715140) (lf 2056435) (lf 2056435))) (node (node (lf 88255274378863047984037892) (lf 1135019264605519939) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 9298023799943902789678) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 1130531063107223622) (lf 132506789404873) (lf 132506789404873)) (lf 3211535)) (node (node (lf 1062952877763674276) (lf 123157382692916) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332567834670) (lf 9002902895471056437256) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3408215))) (node (node (node (lf 13490004103) (lf 13422362691) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974220161174) (lf 9150485867354883948574) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131)) (node (lf 136905775440055) (lf 1062939679261327396) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 9150548923247225389096) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 138001997414438) (lf 7315726437) (lf 7315726437)) (node (lf 17114783983) (lf 1108004263508508752) (lf 17114783983) (lf 17114783983))) (node (node (lf 30239724216359) (lf 112160789856286) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 9372026949020989390894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 138005084799056) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326245)) (node (node (lf 104465350082702) (lf 117660629778496) (lf 104465350082702) (lf 104465350082702)) (node (lf 134154915823764) (lf 9372026965513663807564) (lf 134154915823764) (lf 134154915823764)) (node (lf 9372026984762366017710) (lf 972854491232108556) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260771)))) (node (node (node (node (lf 1335443) (lf 3309943) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 131955757547606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 85221278269448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 972855590743834638) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 16913031292) (lf 112711552835717) (lf 112711552835717)) (node (lf 1007679) (lf 6641602578033813061672) (lf 1007679) (lf 1007679)) (node (lf 1843423) (lf 1062934733740933134) (lf 1843423) (lf 1843423)) (node (lf 13872496543863466164312) (lf 130849266335782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 153937533632520) (lf 963865988708352046) (lf 153937533632520) (lf 153937533632520)) (node (lf 614467) (lf 9371810775139363586092) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 138004280049768) (lf 7047274567) (lf 7047274567)) (lf 16711950529)) (node (node (lf 128104447385737) (lf 95669054717996) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 8855301946572114755638) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429613) (lf 1130538762373087342) (lf 68726792429613) (lf 68726792429613)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573477) (lf 6641584558137745408030) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272279) (lf 1071941932593037320) (lf 15101272279) (lf 15101272279)) (node (lf 16980582645) (lf 9076861015148939018260) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745353871) (lf 918821190502998046) (lf 11745353871) (lf 11745353871)) (node (lf 1400987) (lf 7084360464600666636328) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 85222218137622) (lf 1843423) (lf 1843423)) (node (lf 136905641238745) (lf 108857020432452) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1843359) (lf 1080969474624847936) (lf 1843359) (lf 1843359)) (node (lf 13490512007) (lf 7084360467899201519662) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642343) (lf 138004547862596) (lf 66528037642343) (lf 66528037642343)) (lf 3482023)) (node (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 130856783528134) (lf 7527172407557188288576) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127590573) (lf 891813890416492552) (lf 139104127590573) (lf 139104127590573)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (node (lf 11437260579116744491030) (lf 8855220868584682405918) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810643) (lf 138001058463756) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 101166075920420) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1220629) (lf 878307491728326696) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 7896107275837910876200) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1044925283906158628) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 972886377069412422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 95119098552453) (lf 1080981565829988419) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 9371846805035894243374) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 1130534361642156102) (lf 128108608430249) (lf 128108608430249)) (lf 3424537)) (node (node (lf 1062952877763625100) (lf 139650057355316) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 8265105225299742343240) (lf 1728659) (lf 1728659)) (node (lf 16175194343) (lf 1098953083654373384) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 900812293645844612) (lf 13691805772) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106115288719529) (lf 9150503881753393463326) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 1130537656284774412) (lf 8389402717) (lf 8389402717)) (node (lf 135805995245751) (lf 8560262117887677497380) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532423) (lf 864785697394393132) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114341567) (lf 9150666016837537234984) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 138003205521446) (lf 7852630117) (lf 7852630117)) (node (lf 17114833137) (lf 1108016358136594512) (lf 17114833137) (lf 17114833137))) (node (node (lf 88859811084653856798556166) (lf 136350046027806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 8855256909476329340980) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 1130533263338471512) (lf 1925227) (lf 1925227)) (lf 3309863)) (node (node (lf 130854635823246) (lf 138551351017536) (lf 130854635823246) (lf 130854635823246)) (node (lf 65426915254343) (lf 9150666042126304673878) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211053) (lf 972854491232206860) (lf 7584211053) (lf 7584211053)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p33562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3984296873303ce0cdc07590770f791cde0d0807f004a00f401d8e2f1be203340628e0b0e663982065c52d00ba051c18e80c51c16020c0f39079051e04f4082810901960ff4004833720361cda83cc52d028e096413481831cfa1e0480d9024a0ef206c3ac80a4a097412c7f047338a5a01740a3831d0106079c7f787370e661cc43cf87e3105e1f0c3bf8757066e060c07a80a4a0630c743bd882f0f5e40c40198e689fcb029c7f287bca0eb11bc234841ca0e70ae40fb5071818a382a828c7af105e0174828421982fe08647d3cfa70ef141be15581f6a0db136c344506b8c2639e240fc7c1103e19a2817c3ef205e39a2834c41704d20422833c269051d41961c883c4a0c716042d14fe38a660c8c1bd8fe2a03340643e05061898a0e1282fc4a308f112f625e844ea0a70c6c1974f71864614c41bd8f70a08b14947db44cda08a414c266503f830610962128780a05f141473d44cd899a131c81f902ea0bb131c7d2502f9cde131c817503fa07e416e0278e60a07f40a43a587e30efe40fc730505980e6045408b80251cca390c71782490b9d41168299044a0af20bc3fa84d4903f1f8c40f47358e6a1ed282ac6c71cc9414e0c68e60a0a31eec7dc504f822a39ca826ce79077a382a825c13d051d41262968fa4a08f105c7b250459cc2013c8148747105e1ebc822503f82fe40fc0f48e78a08b39a4821c31b208300b4197503f877a40f60f38e0aa07706ec1624faf9f5e1eba81cc02d200d40de0a3852b04ba060281ac1470a5a0602819c6f71cf140c61978e68a05f409c7d2502d83ce05fa815c82d0e8a40a60399027805a39a2812c31d0a520ffc19b502387b6109a810c413203d3ff67fe8780a03f1314227501d8d5639ea800c82f2001406e3cf87c2a0331f8c3bf501788d20ea280ac14703023ffc0bf82591cfa0784809c5350dee40467e1900f89d217da806c02d0659402e7db8f990ff140260f4817ea00f0c6c282832e884b1e7c3e18fb68847108c2338424a00b0f6c2105003863620bc01690018f5e0cba7ffc25d1fb93ff63cf88010a953fee1a6854f1ff313ec7344ff78fc61d2a7fac06100fd09d629c8063069509ce13982b104e93fce28686bf0af13fc628686c10af13fbe029808300113f760a38fdc9fdb00fc031807e9fd702dc0844fe9828e079c0bf80a51fcf1df47f2c81b0eb13f8e20a834a9fc3003c00581049fbf002c0834fdd8a4201640c046ab8c3a1aac347425782c60394129c2570552094a7edc1210da2124c17b86f11e1e04ba086c4a306761072084c10d002e04227ecc14d008605b27ebc3910781173e06980e68b97173c26c85ca9fab147c2a74fd38c3a19427e8c30104d93f3e27880229f9b034c0834fcb89ae13642fb41c78f3e20020abc1450062071c0ab46918daa1b4c392468d8d1a138c3484fc985f63d423cec849054a1eac3ce4fc784c63f16421879590521e527e1c5350dee1a2a7e0c3dd0c4d3efe0a781b500453ef637b85f69f4b01447d24fbb803213ca7dcc52d1f6f0c7419a4fb5863a017419b47738ee6205e40888169f6708841624fb18f521d123b7c0730ede3ebe41787468f0f206c3c34fad8a9a3eae0bf8fa98f521fe27d3c82d0f093e9618e833500e61ee441687449f470dcc1ac8c2c9f4306cc0fb462189e61b5c31084789f3f0c740a387790f72060432f8336906714bc2ba473b90661cec3f384b4904f20dc350873d8e7a209a7cec2cd0dbd3e6e18d832c9f3320b43dc4f9788ca11dc1d54f95828a055a36fc6cf0dbd1b7636786dc9f271b3c16886de8c3f1b5c30f4f91863613ec1b2832c8c3f187c23c4f8f89f60da42a74f8d89120eaa7c5c12105de03b40974f898c9218e42794f878da219643764f8585a616843714f838fda1fbc3d34f8188123dfe3ec87669efb053401f8515048e066c0b94f7b896e1bcc7bcc83d0fc91d7e414875e9eef0c2437d4f758c02146c2a84f7389fa055a7b8c41306953dbe33484cb0a9d3db628685749ed708a41624f698c8e1b327b3c22104dd3d96069810a8df71b5437d4ca387b611e240cc48908f1202641688088e6b1cd440c4ca19946328423c4f638fc61ed27b0c82f0edd1dde06a82c48e731ce43bb408f824e023a7afc39107553d4e0af80228ec73d4c3b14f5d8ba207f23a1c7630e861f9425b4f5b8a2617227acc0d902093d5e06981049eab02fc0fe4f53907e1f927a8c1b303f93d3e24483f29e9b3d0c25b4f4b87b60fe27a4c7b110361d4a7a3c7030e122fe2402c81b10093d1641787ae8fab20fc3ea4783906a1e0a7a1cf150fcd1f6e3f787da8fb31cf43ec4f418f6a1f8c3ba4f3f85ae3cc279ec7af105e1fea79dc62b05a21b8279cc5830b8d15f60d981f88af715ec26b857c902b14d4345473f8e7e205279bc83d10613cd61ef8022840309dc15c82009e67053c0a882c49e6306cc0ed4f2f8da60b7c2e186e89e5b3c7c1874f2b82ba0b6c0ea478d906a1e32794c325064e11e2793c23b1e413c961108f209e470b345064f2183660b6c1624f1f9e2a1e8a78ec2e705ca2d1278dc21d04c51fce3b687a9905a1de23a0c7410f511cbe39787f309a93c6606980229e2f0f6c1fa4f15906a20ca789c7a11e2320fc3b14f0f908e1da63f78768907b20fc41e44bb85b6075a25cc4bb08a212e2786c58d057e11e2785c397077d) (ReplayFast.packedGroup 6 0x1c0cc87bb1cd20e6c18d84fb20193dee0268e61000e06648138f7b00e5335e66b8e689ef7001c29081990e9a1d2c3cf87e310021dfc7bd8fe2a01714843a94f7b800e0ef47348e791eef13ec28d86010a9939d67398db3000e066473783611cea399435b86c31cfa39ec7bb8f7a9fc71d4c7054e759b6639bc028800706c2147c18e8cd9033239847328e7507fa0cdc3e087e30efe40ac81a4f7b89f21a5c7ea4f7780a2001c1b0851f20150cd63fc882d0f720cd273ac0070a7a0e1c80f4df18b0a11e266cc0070a7a069a66bc02d000e0664406c7ff0feb1f8c3a580728f77001c73484fb069a14747fd854d0d2e17e430386011cf639dc73c87b58a22160c37285c4838f1d340e3854c8773071c3a641838bea3dda065c6070a99001e73a8e650d8e032c1a68e65000e36cc0c180631cea06848188e2f1cd20c6c29987b50f7601fa003ce61031a39d40c180cb000e390c0348fe31019001e1dc8e6104ba39f482783b904b2398402781471cea060c29980cb069a3dc420980670d1e1a3470584db0ae617e42f180071cf2079c293817e8773060c0658e751cd20dac73983b91c860fee0348fe28773032c73a83fb1cd20dac739831b0a1639dc2868e7b09ea398402781470306336466b8df100ce382c0f3817b0ef620bc3fa81111c5e0fb47bd8e7d0a56186426a85811cf20ee41d983e987d211e27bdc1831cd2032c1b58e73069a40826f8c0cb1cea0fec734836b1ce60c6c2858e770a1a39ec27a8e61009e051c0c1853306460d3466c8cd706963dc4251840f1cfa14ac30c81810ef620bc08887f51c5e13541f6858108f20ecc73c43fb81960fec406ce7306d639a23c2c3bb08f10fee7308147009e1e1473e852b03021dec41787f501960d3473a81830a6615cc1fd80691c86044471783ef1cf639a430c8505063641e21fdce61028e013c3c28e7d0a5606043c0879f1026032c1a68e75030614cc2b985f90646336466b834b1fc6128c2078e43022238bc1f68479076a0ecc7058e7903ce0fea3c2c0cb069a39d40c185330ae617e43ac8e43209e39840278147030639d47b8800700ce40f40bd4759864601a420d834a800f1df440d87590ef220b43c2877b105e1ebc730804f1cea060c7b89027002a002c03480671c86382c0f380a7042e001c04181bf022237c4717902f014239a41cd83308f7f12241fa47bd83d24132360c4931ef50fee80d85d8830739d4737831d07f601240c18695209636cc0308e431cc214b473286cb0d6a1b047398e7d1cf6100412e86190cd21efc40e418387f60124737831d1cea412c6d9806100be390c7308e0b028e14b40c1852f0a6239e473e81f50806097481f4183a09636cc7328e75019639bc0d0834d0af2142c73b857b07f6017c7058e6100c2390c024906b03ce14b40a3831d20fa2034409881b0f3e1ef43be875b0672060c07a80a8a0fb16042ff85d8a0f3135480dc6130c2a406a825d0791cdd200e417880287f739bc0658e7507f63994365904aa07f40fc0c143c7872211e21e1c3c308d20f1a83dc5050c5d0fee73783fb1cc9412e73983511cd11efe40887bf067140a641687548e63206c40643fb863a032c1a68e7520f60684818807f1c5e009401d8e691be21ed428c852f0a62398473c8e7d03d21cc41fd8e429fdf071428083a320c50fee825825907f51cc60a3831d00b6033412e81830ef620bc3988fef20e11ed6065834d1cea15ec2fc857909ea142c73b81c5074640a43da87e3100e168c2c0906aa0f736cc83cc0cb06aa39a283bcfa7042d41560888e42a07f1e043cf87c3067108660a38218a06300f403f502d8bb21e043cf8812a05339a427a80370661409609a8106903f079c0bf877d10361d64053808320591eee01d8df08f2f20fc3cb82a4876312241d84733869a01fa065ce7501961ccc03480631c8636cc73287bb0d96413a3ddc0671c16018c6d980691c863984024904f06f6051c299818d03ce40a43a587e30efe1d4c0bd852b0a4e096473e8e7908261a3434785e309b615ca39bc56709e51cce06580491cea39bc732873700c2390c73087330a5a1a5436586b50d8239cc73e8e7b0802409430c825d103d1cce730805f1c16079c02480611c8614b40a381a1063a1ccc7398401066e1eec3e0882f0fc61ebc3bf818304b20a3473481131c5e092473d9007006640b60638df08e67398402f8e0b03ce01240308e430a5a051c0d080c71be21ccc717902f2062060c815c25906320a3a399c0cd005e1cca39bc0cb1cde39842968db30e6e01947058049031a1d4c8158778a03739e42c08e768ea7051c0c6902c8e6f36cc72190271cde3984024818d00e614b418e874d0e961e7c3f187c30efe0cdc0789034899b1874344445f8a16160c30785c887ef131c7db40cb899a36cc73a80cb20aa0fda1fdc147018e03146f88e0b0106079c02a81831fce029a1fbc53306fe39940d0857b0af239a42fc84f50a160c6c73b807f004a00ec6f883a3065e1ed43d887e31036201c3a981c50b46024c2c080832099032e73a9055019503ae1fb845f07f5032e73784cd1b6639d473281a101d6390c7308737070239cc73480c71be200cc065473781d6390c73081a100fe0684296805d028e412c06282591c16079c81f40eb863a016c39b83811ce639a420080c71be200cc0628e0b0106)) (q (ReplayFast.packedGroup 6 0xcaa40ec0570fdd1f8e3f1858c9037159c35986bf069613ca409c46708de0f02408c30104dd1fde1cc80228fdf163429681e70fc51fb60538fe702fd1f8e3e1881302fd1f7e22e87de8fc314cc11647df88c20f02196c52106591f4e2908f748fa31b6478647cb8096402a3e4c5ff1fdd1d4e02787528f8305147b947bb8d9e3e123d7c4971f0d04ae090812a82630484098415b828a056a0acc14502b10ca618d832886570c6c195433186360cc2099c121026504be090812e825b0484096417b828e05ea19bc31d066d05fe0a3817e82fb051c0be46ef8da21bba37ac6d10de91bc636886f08ddb1b4437647ab8d9e3cea370c6cf0dc10ce618e83388dc71b3c37146f38da21bca3b5c7ab0ed51d863d587608f3f1fbc3f6479b8fde1f2a3adc79f0eb51d363cf874c8f331f8c3e0478f90521e3a3aac8350ea91cb641a872c8f2320d43e4445b907e116a3c4c83f0f21087e408821e8ef3204440e475990361f423a8c82f0ea10026416800889ab1fdc26a445b8fbe116a3aac7e108b50f663e983d8854b1e6c152472d8f320a9210fc789043d002639680088e97015c82246e980ba40d2313c6d71f81055e28181568b1b01747dc40dd824a03721a5c6d70c4d06f60a781bc82eb05340ba4173829a05ca0b7c14d02dd05c60a68170866b1b642c6422d86460d2a0efc151045905b60a6816c8277048c09d41838da61ba20c0c4a9030505e629c875881b3123479740cb85720acc137400781b2001c73780cb00ae41c2054c3db0839001e06c874b000e1a5419a8e7306fa207a003ce61000e063c00380d902f239a41be8e73069a3984290874b1b663e3c71787f901a620b43bc80070a42051c06c874b00c20cec0548107030204d402a8e0a82f33984003818f000e14840a3832301b21d2c03081791ce63eac20a834b0eaa3fac29b82590f7639e20bccffb000e148406c874b00c2382c02a81791cd209641b48f8f1b661fec717882f1eae1ebc09481df00063fa240fc415203d02ae055802282f33eac003817906d239a23ddc1e90c023ff40be475581b21d2c0308323069614dc73c80070a42382c02a818f0c023ff43dd46ab8e5218fc39343358e96001c34d869d1cca39f473d841b0a7209a435541df865e001a0bcc521028e3d940c040a984b20364734837d1ce60d34003833b067a02a434d869d1cca407473e40a9800e148412c80d90e960184085810901a604a471783351b661eb40bb882d0eaa02dc7058179015107660ec82ab03bd1ee623083c48f6b179c30b474b9c8639847fd874b1c151e062fd85488e97001c0c780d900b214840a3881e83a7074c16245d78106029a19ac037065d0cb60c78fac84eb0df4191841304e9032e0038e6f201a1d2c19a86951cde001c73280cb1ce61a6c34e8e7d1cf609a430e85d71cc1032e3a583351cca1ee47178fab000e39bc28f831d0f0239f434b8e7b1cd200dc730818f1f5a3e7c73c882d0f5a1fe419680cb0a9a0e6c73b85f90f693dbe2c185c48f033eac732874b066a1a540038e6f0a3e105c1348e610d1a063c7d690328e9739bc003900d1c86001c7308ff91cde001c0c783350d2a147c18e874b0f3e1e0481a80f1066e1f043f187ff1edd0cd60038e6f066a40361a98e68866b3eac73080071cde147c18e818f06693c961808f24a01303141e14fab9ff2001a7b7c0070a3e063c7d6854d1cf217e47b7901490271e7c3c040cb831e032a3dcc0d9000e01841f78e7b0d2e39f413490468baf001c7e18e79028e147c18e818f0c0207a47d6817f09921e043cf87c310260cdc3dc85d69eeb063c0a38f7503d23eaa3dcc3fd0f7140061c883ac9ff7031406c47bd8a6a1ef27d6c14703d218047d64fe39f5215327bdc5831e153dbe003851f084936ce01b8db31f1d3d967d4854e9ceb0e441df432f863613ec1974401863a10026d9c7fb19b30c6c27d900099af00b40394821863613ec8204801828e060219ac3351fa91ef637b86888f731bac346474b8f86001c1ffc51f1f6d03666d98007033203641ba83ff07fa1ee4737905b1cc2148408a8e4300d2106c73e869b0e96045c71787bd04b23d5c09481351c163fa400180728f7b14840a381810f021e7c40088211edd1ee6003837503320c7428f8051066e1f043dc87e3105a1ffc3a287bd20b239ea3dec4f90d3a3f521ffc0071b6603640cc83ff1cca416c08a8e4300d2398429087bd0f021e7c40081171c5e3d941348e7d0d363e3c73447bd800e14840a3819902fe402c3de474b800e06643a6874b0f3e1f8c400877f1eea402c82643ff800e36cc06c84290a7a39bc1c58e65034e001c0cc837515be0ffc73e84350d622b92200c401066d036673980d90d9239923ddc5371cc239e418ac147201103666d9800701b20db473440d99cea39cc6d98cd71c5e036420a905481b336cc7398cd91cea335c7178e6520b600a400381990222390c80f80d91cfa01cc3a387bb0e990366034853920ce09a418a828d02161aac06c82548f7720bc3cf87af10021eea66bce751ce633646d98007033239947bd8413082a39f4721851d009a3f8c5728cd71ff53f8e00386971cf6092418c82909ef739cc7328e7519b236cc00381991ef6390c03480d3021609641348e611cfa051c290804f03021dec3c0882f0f3e1ebc40087bb15ca0fbc34b8e7a8f77) (ReplayFast.packedGroup 6 0x15e43bf834d0fe9430602290a6a0fb142483e50bf808a14541258172a16f13ec85b50bd89fa41fa85dc4fb217301cc85bcdb30e8d42d63c38216a15b147c1b0802b09fa071a851c1bd05893c1e27e851b0c02423c83f44c9804e012c039432f865e3b7202dc4c90e8a1ea4783805b006237a47528e09809e0c52264c0311bd242b485180311bd2132470480272167016c03941c7838e01ca851d0a31e0a42c601890b11bd1103e208840f08f113268518f05006237a426490b186e63bf2404c39b1f351326858805b006237a40618e2b009601cc0618e2b1e0e428c782851b00b61d147fb88090ffe1804264854ca16300c48558de8a15f142482950a3806237a485190ad809e3a92854c1c1042d428e77e80311bd242a485190ab805a3b72854c0311bd20d9c76e50a39e0e3bf4301805b006237a403987490eb242a48518e08a1530f4c1cf8edc8f0b0ed43c243158a4e0c52851c0c31e0e00c46f48e2b21521ea48518ea4a1533af485480311bd2012c02d874500e61d3e76e80310e9e37a2854c0311bd2009401580291d0638fc853c19d0a1e42961228172a147149c3a950a18a1a1ae42b9509f873642762848f9aa137142473745258a4a009c7d2509984423d6284ac22104e1422e03990819f6205fa734c5251f4939767a2832a8f331e647db481d8a661b2c1bd85788eaf00c46f48111022e39741fd8f028e9f0d9c77e440186b63bf202dc0311bd206347524031818e016c0c28ebd1d4a39a472e805903423c14290819b1d06382401881c10f821db43d48f731c5605fc0f48f071ec21fec40e83bd1dde3bf4066c60b06b2153202dcefd1c1239a472e8edd063600cc1cf805b018a38ac0418053019a018c7778ea5069e1d5a066ce691cba3824818807f1c7e00fc0668e83028a0704004874f0125016e200834d06fa0e047778f0500b6182c1fb4e699c12100476e9081069a0e0477e8f05073e39a440f50838eb20f4a840ce0921023b747fa803f1d06076484581c11dfa0e7c1d88aa6a1033af40c2819b03423a0c7828ea509fa0704290907f0eda1dc47b087a90f0e1fec41f8e2b1dfa182c2a6821706b2420a7b2c0551ec941fe01881c11f2941461c0803f033e3fd27f5c3fd06713d2612c8fea903b13ec76e47338a2a05ca200cea5080220748288f050e66420483f481d8802018c40e8f491d06424e01f807ea1230b6c7985051903a10040318f491d0600fc1bf807e9e1302741d84733903a10040318f491d0600fc399481d9e923a0c0cd8ebc88033c0c77790931e0a0d740638401030a3a9440e9090880342547a48e83007e3824200817305b64262200cf031dde424c782835d0a3e41447a48e83007e145476e8f090066401c3d68f9908023fd472e5099a12a3cc47818eef21263c141ae90511d4a42440c781e71565424e7778f0321260d5c77e5093a1223bf47a48e83033e143c8288eef018e015c70480830e963c1c29785770bf2424a84aceef1e923a0c01f8f03018a031c7158efd1c12015c1ab90951e0a067c84bc50f02e142563059093a0663b72828ceef00fa3d24741803f0706143c75281731d7a3b741a68f491d063df41228f091c7e141401b9050a1230314715508f9ec21fec2a6505f87b6417a7a4cedd0072142478180c5018e38ac77e8e0906c607041cf80831e91423602e852d0629422e0c38ea4843301540f38521043142061a6837f1dba3c1477e818f21013cbe2978f2ea10707a48418eeea11314247ca8f4120a5421e15981daa10b128c8325051a0a2414a841c3bd1e0d420629080c11c12182c730507f9dfa3b740c78e431c5541f601c90529c87148472150798a4206440bf50718a5a01740f487e2a0d716ec30b505b9ebe0e4422e83bea0b3034c0558fcc9cc3398440f5055860609c21f4c3ed07d1100602d8400a09f04a40a143d588760f52826c1cd204f161c813503380660e7c1fb4fe5896a1d543f343f787a61f3c3e68f451f320fda264c4c920651d2e02b874b03da3f92825c2210499411e1148626a08b06ec279504188ce11bc1e2503f9e7a154281ec7fb0a9140d62368477078140ce0f685d8a05f13842e2502b895604ea2c5c58b204f021c0de4ffd903e0e7c7fe501b8876406a810c0e7203f191c1f8455387a6154c40f501d8a02020c01981c51e93024c7a48f9aa03710bc5ff475783ce01540418033073e029c3ab90291e8a1d443e68f9b01260f4c26382111ead40660949015895e050a806c52f0a16183c2ba500b873a3e427fec55307a53fee2448ff987220ea27f7c30505893fa627b86050a913f9e12483f09f83120c1f94e43907e182c7214fb98c3a1a9c3de4fad9f3216327d5c3911f193ea607180dc903f00cc40f4f9f81e203bc5344f879e7a0ca27c2c4ab1eeb0c0c09d4f7383ce05fa7b2c0831eaf079c3f64f3b806e401a797c6130ae51aa629886a909993c36733818f1cbd39f62638f9a9cf70fcc73cc46f0755154e3ac87b08aa3154c26385509cef018c3f04e73895a04ea66ac395011d334e6698cd508f1080618082009cdf0e7c7cd43f787ee3e6a734c7b10eb2182c1e94e65879e2b8a730cf3d1069390e7d488349c5f20d427d80371c171fec6d9cf4520a520fe02a81e70a4205fa41ac4fb0a9920be29b822c905b40643744829898a1b14227481f873e3e42017c02f073e))) (q (q (ReplayFast.packedGroup 6 0x119463c8ce7227e0ebc6a083a3154e061c684514387462a9a89fc50318f206140ab87751ec631e40128d41205b0e8c198491b855a0afc0ed847708ca0ebc48d8d4118f20e8c0e289a89237119423b83af0f3200fc01282ad057e076c2c085ff205a44fc6078c59031a246a89fc1c5227e0e8c28087c91612201c0f48f631f36307c1b38cf8a27f07146138cf103d2063454e502d8bfe00fc0128185205a071489f8c2719e23e9e0f48527009e085c7d3817ea27f0e8c28087c9100e44f67b18330a05b06142ff8581007e303c62c891b83d2149c027902d02fd1e6615682bf03b6049415a81270f3244f40a6914f00460c8c8aa9143038a31e46308c6518b244fc0fc85ff03d231c4493819f0ade303c1aa891aa2870afc15a8d9503f234140f48860a27b1e6415682bf03b60ad48a181f9194223e489e914b1b2a07a4682514b91f2452c1d08d7322a707a467c513d91f231e40f48c589943328489e8c74994307040e28ce28fdf1fbc0f681e71a111fbe23b846d08ca11cc64381e919411e6615682bf03b611dc09282b508ca049c3cc915303ee455c8ac814d229e008c1d7832322c231646258c6118ca01543f7835306aa31c40cf8c0ea2c307148b088f8a2b30ad415682bf03b6454c0fb879908ee11948ac81c511f20ebc8b0d14b0746457e67881e71919456662c8c4b18aa079c0e188f8a2ab0ab415f81db0f3211dc23283ad22a9455e23b846522b20eb48ab515d88da456e19183c0a29f0494093914ea2b306148ac51538f320ab415f81db08ee11941d69153030a455c8accc59030e063c62a909718e1454e8a99157838a45528a9cc690c12454c62a81c322ab45248a55153877a31946348125024e05340118c6122920d3c4728955128a01f42b78386a2a33ec4039514f82e2053426e8022a29b0ba4187514b824a049c4818905004545268a483a1073a31828a4cc69074634c28a3d147030e064c60f5147998e063460d5141a28206540c78cc6a283337c0c38d008f33049409387990046450469e514388ee11941d65141855a0afc0ed814d19c631d40e0847708ca0ebc8a089028f330ab415f81db18ea11dc23283af1a7a1e648a18ce28f3334141918d590a5a34f401984dd02e206143cc8d87033e30ec1aa8fa48f33061468283231ab201742968d3d06a613ec3cc852d0ffe03346b751458a3e3e928a1c1c1120a45061cf8d6ea11f065484787c0a27f31e463a84f7055a0afc0ed8125056a049c62c81f903d223e40e18c55029a008c630832318ca01741a9832c91f3049409388f911ee008a89ec1c318a944ee077812c82df091c0b751398b4e16cc27951378a220fc289ac47f1e5a1b8a2c4c6d90b1211e2899c14f03ed44c6072864701d544be07c80ff004544b60dc81fc8b630c941d445a58b621694279464b8c76192c279512b89263bbc7bc84b497a712442498bd29ddf0bc477751298ec612e2893c46f08d21082892c13122471d8c25a43c9907a3c4417b910d0262174405183c8a2430f6c251833b0882043420f865301d23f6a17ec2fd06161ca288fcecb1bb60d547704dbf869e0d9c6df511d81660d1c1e141ff8bea07ee0ff82b303f5446e05c85e703f91eee23e90cb0f7544662db83a8a22f032c0fc511588fe1eaa889c3e301b944461a38fd6a21f174c886c2f709361bca885c5430d49403e271900ea2131204371510784921942882c6a11e321bc27aec0a31eb9440e289816e8f271cb43c9825ea2030aac15382a903f243fe37b826ea1fb087411b50fb82f20f0a777c4931ddd43e624087baa1ef179c05c83c4a1eb0e64057808ea1e719f434190f18b6a16a427950d3892e434a877c2eb0de143b63ed8408a1d70574111824ca1c7026487150e9836602e42fa830903f9439e0ae824ca1cb174c37950e3812a008a870c15d0345437e1108250a1bb11a41d650db8ca603a4139479b89363bf21d2c79b07493f161318fc50de1436641e86f2a1af02c40fb50d58e8220aa869c6590de143460ae824ea19f0f6c20f50cd868a13ca865c8390f3e12c2864c19b2125296617a82f714b1431e17b86f1218b3c3c09850c39e2a1eaa859c25521630ae40eb50ab8b4228c2853c6a11e331cf442143e787ce11e2782c6670de13c0e07882629dfb0bc4777c65b0de11f6e3ed88468f371e6c41c4edd8a2a05ba0b6c04502d93a96074865304e139de287816e9bd3142483f46cb8a1e00fc0b8432f86fe39da02dc0651e3100c60188de921563a9402d832f077a3bbc0188de91dfa0d6c36590b29d4b016c19783bd1dde00c46f48efd06b61d147cc858d1d493af606b80229d0714b40bf4e3f8ede41fa715c4c702fd1b2e02d832f006237a402886ca8feb035c073475780561dbc85e474f8a4213f4305854c8d970ef4777432f806237a4752832f0e9e062436580451d051d3e3a780311bd238ac0258edd005a01cc3a287a91d4a3dcc3a780311bd238ac0258edd005a01cc3a38f45098e414a365c32f1d4a00c46f4818903223a0c75e90a71e090cbe1978ebc880300a41b59052865f38fc71584011e0a00c46f4802900963a940c890b100e61d1c7a2832e880300c46f480291d4a38ac02586cb1d0606243ab8eef0a5a3dcc3bf8ff7080201ca365c19d0a1e016c29780311bd200a47528e2b009606343ab81171dde3c0c29686cb0ea6) (ReplayFast.packedGroup 6 0x1d5e1a68d2d1a720d7c29785730d8a34d21eac3d50aa315441b683731a6115466178365184d0f562a8819907aa1d5c6368c690c16314a3abc5510332009c3ab8f070c163534698805121751d5e555847708ca1d5c1d5855119960f5429e8c830c16326469a838d073e2f6a64cc3d50aa21d5c641860b197d320e6b38d731a62180465747578aa20f5480e8757215a320c64c50ad8aa20664003860b215a339c28d8e61199d42b62a8901d15561d5a665c55107aa17e48568ccb1e0d1d5e0cc847708da11942398cd30eae42de0278cf49c1734b47058cce9e0f009c0cc853d08ee11941d583871e0e3ff68a28d2c9e0f009c7838d4d0a3e01444064f07873e280a665c55107aa42b4092846508e6049c1918ccb1932336c0a68023008a0fca64cc1990eae3c1c0258d81077a3262665c3d50aa242b40918c831ffa13140a1831919953ff60ab855107aa42b430885f9197f0c8c0928127029a008c0228caf195a32ee8aa8111197532be19181991ffa1fec7a28caf103e04448aa8cbe9ffb3ddc7fe8d72995f0494093814d00460114657881f1959320e0cc87571e0e012c026915519860ef464150ad8bf206646368c53a15a42dc62a802b18a61d1c7a28c6118aa00ac27e905298a701cc0268c52a16f06648568323024a049c0a68023008a313c0888c53a2aa314a856cc650a3e0144630802d101b203441a501d804e4072705c051215915462a88c3f0c02309c6078ffd185d208623b846d077d1d2e041874a8aa3055c3088c27181e14f423b8465185e0eac305839f17b62aac1c3453f832a42f21eac3d5184e066429f8c61104215443058d309043009c0cc87ff1fee01cc0278cf08a7f10a40ab86950d3a1a6c23284731a2a351429f8d4887ab10a40ab8e0b0d2a1a7434d882103320f52410c46508e6308c6218c470a7f144430e86e5220e0fca1eace0b005a42dc41087ad1e8a3e643fd8f7707aa20d4305853f22c633d421a91608a7f013c03943d59c1642dc4108f450ff63ddc3d887590a3e148429f8cf507aa458a85bc02d216d458602883369c17382c0cc91650e8e3fdc7a287ff22c215428b2ce0b033213ec4108f450ff615447bb8f8f1faa182c2908cf522c731a46b984c9077a3252705cc0f1c16063c60f4e0b9c16148460f4e0b806613ec705854ea2c313ec3059043185d456619183889fcf049423284731fce039a8abc51d0d36153a8aac12502461054083515382ce07527e7c125024e13bc7e75143898a0c640a1513d818a0f1272ec0731cba1d1a6ccc0110026142c15d84731037183c2c18573103615da6cac35b1f49328628a83f882b7056c89e87748f33028c81a46bf88da0f020abc1570f321afc61d803f055a0afc0ed8d3d18ea32846b7846508ee0ebc1cf89a88d7f055c3cc8d3d18ea00948a18ce3008a1afc6c3819906da36648a98d59077a3654300851b1cc235ba8a9c36d203b06648a24d9982ae1e6469e802518ea450c67180450d7e361c1b68199193e13243a38f45103e35ba35fcd3d1966407435f4cb3831a341235fcd3d2286338c65991530e8e1d147a28f99200e366435f8d590b1a341235fc50f0a66453c35f837b0af206746905153822e04440398d7d198201441fd8d58a287064c6f487751ec6407484d8d6ea03b0d9c6b743ad807a0fca0abc2ad057e076c3cc8157075a407423b8465075e07148a489a8a03b0094607803f007a31846508c55228631c4297901d229e0e047f981a118b9453e232847307e5450e0ca87c10eea3d8c8058c68875b0eb48a18c6500da2aac0ab5143875a1e6471f914306b631a28a1c02500a201cc3a38f45004a318428091491f3538267048e3f831a3162704cfa50a5a31620e3c0510c0e13dc0cc83610a3e071a1d6c06d02ae38fc1d683a11a9a2aae1de80c8875b38fc23b8465075a2aac0368157055a0afc0ed80c91c120714036902d16420ef41c3502d86e60ef46aa4e3f88ee11941d68aab038a01b415682bf03b60ccc8a4902d06b638fa816c33300da35ac1b08e3f870e2c82555c1570f3200945558503032640b40288e3f06aa41fe1ad8d30a05b01b406483bd0326140c83f87751ec600948168d2ca27f44fc6a683711aa144fe1ad835f1acd38261de8d4c9557055c0e282ad057e076c23b8465155638240ce83af13520e8c68a501d88ca11cc1fc4e09838a0ab415f81db1c1211dc23283ad000e18243098b289f4f3ebc0394aab838a01b40ab82ad057e076c7d391470c262aac30480069f4f1e6415682bf03b611dc2328473008a143c1d78fa702de0fe27d3c1c519da34540c6914298370e8c80e4aa780da032248dc8071ec63e6a0abc2bf056a055c05c81fc82af1e6415682bf03b6246c650913f0bfe2a9c0ab8c1b228e3e9c663514b892a4492704c3a1000d055e553891b228e382415682bf03b61e6448d913f0b0232842ff850302ae1dc440285a307421e1c8a982169c132a9c15682bf03b61e6448d913f1942009462a8c0f0a06064c7ca876d0f52382462c4aa7855a0afc0ed8799123644fc6508aa718aa452c0c38c58a297140c2ff8581004a453c7ca4aa788ca11dc3cc83af055a0afc0ed891b227e17fc2c08ca122962a9c2818157229f1dc440291490b452a9e66783a300f22a9a8a5d14b199e0e8c58481e9198d452e0c389a9074633c289fcca108ee)) (q (ReplayFast.packedGroup 6 0x1cc3a28f990f52048c03380651ab23304690852d0dd20cdc0ce80f512d132ce2648c3b004e013c03987471e8a207c69e47ed99c61fb469e4b47899207d60fa8c3a8fdb132461d8027168d134e0c48072899303cc64f8091199503ce23b809101e630ec23680a30782018c0ab40f39a0a063407981f586ce34f2079c083009634140798cc1004e13243a281e7001103ce6828027009632cc0fa84c90e8e1d147a284d30f52200412c80f289a7131c7378d3c83eb0d6c1b983711ab2361c1fd8d7c81e71d147cc8125024616346ac8069020902960fa85270fd900260a390290f5205fc0bd80a509a603cc0044ced893604c2665c05f02ad330e1ad902c997f13dc0c8854c901b15444068d30995f152479e881e990b35cc18a8cf898fb330c08a8d8098f33c4c1874c6988ee11b40178c6918c20322634c0b3005d318603183c098ab11dc23683c48f37126c3cd8f0f1f15312e05980c8984700bc61180b31825310e0f490770629206e285801900360aec239852f1035308e05180c88fdf00e428487ef1bd12a762908f6491f301547ab47ef9e823e6a3abd0b50ee11d4619183be800b0e7c00245298c2a15d2017c757055a0afc47c81d50a52055c611802f0fde31e41ea87510a7e1dd47b1881f22bd1d4664d81e71a010f5666381e7190900be15a82bf03ee21742948c23056a0afc0fb83d5055a23e40ea802f02ae11dc0928465024e0eac62187510046312c8a08a9d0382333c1b28cde953b01e454e4c4b88ee11b46254c438a520ad415f81f707aa0ab447c81d5005e055c23b812508da119409383ab0ea2008c62191411897117c1e24c4380f601e45594c23857e0ab447c81d50a52055c23b846d08ca31646258c55030e0f141d58c611846117c7218c70984711dc23283ab18c2117c1b28c708d7f11dc19986be91f300bc23b812508da049c0a6803f00460c8c1e08757818a00ba3a8c323005e3194696839f018a0c8c67a82bf056a07dc64881e7123914a60178125024e0f546a683230a52053401f80228a5333e4634802f057e0ab415a81d5000e07040c380c503ee32540f38a9d00f223e21eac333005e024e23b846d018a0f02017c093185e00bc6a68c9907aa303c67c43d5805e024c6a68c2f06aa34c2049c15707aa00bc611850b08ee11b4049852919320efc30787570ea20e7c6968cf1181f063482447519c123192294c093181e0e7c613409382ae0f540178c230a1611dc2328529181e30ac1d58c2700660d3c41085830c1e17143728c430a0a3e6c3d68f990b1a307a002c34f00660f4c81987cf000a1d440494c7988ee3e3422f4c6d8ae615dc36381a298a7142c6294529805e14a41ad83671a59314e3078c528a5300bc2948c651c7e014464c8c6100e61d1c7a2905d1f3514a61ea802f1846055c23b82bf055a1194013852902a6064c5a381d5075634b422f85251a8114a6017847708da1194239852919a6451c028802700e61d147cc8c6c8a53009c017847708ca0eac2948d2d18f2061467a804f1cb931e64c8818d19e914a601383d5005e308c0ab80510a521f0c3a68073030a063423b846d077e40343638cec8a530f540178c2300a2009c63c85290b1a3edc73e8cf08a53430402887b70e9a01cc0c68125024632a40888117196e33f483481071a220ff4294916098f301440138c79031a33b263cce5d1a2931b62c68cc6988f014485b4c2398e230dc6b58d5518460d6c23b846507560e1c5014c23873e34e25a3c367199631b2555caab1a6a0d9c6b34aab86d60dc4698481d83aa172a319c49b218d00be15f82b5195e00bc60f8633155607e461f81e9183e30bc6078477056a119415d83ab184e0d8c1cf8c331ee20fec6238277182e09745a34633955618cc0178c1f185e32bc15f82b503f230fc0f48603185e303c23b84650756309c1cf8ab516b615bc5b14633805e32bc0ab850b08ca11cc0c291471846430440e83f2805f055c657850b005e06140c6914719da430440e8ca90aff045c67e402f995e14cc0ab850b064611dc15f8125055a1194093802f18b2013c2bf83ab1932318403987470e8a3d143d4831518f2160c30785c90b8a07540a69007004613cc63e815f0c664032398c0731f620c522bfc02f18d20d9c630402f995e14cc191802f069a055c23b8465075632fc80e909b009e07a418a877b0efa3d843c3857f0e620d9c63680068e6334c46678603215115fe02783150efa1cc429381e9024a049c0a680230c2a0d3428585770ae6057c2e4857f0d8a17643018d6706d634c284dccf906ce33c280ecd7306ce350265fc1570a160afc09282ad024e160c30785c90aee07540af814d004500be657853302ae142c1918477057e04941568465057611cc09383ab005e160c30785c90b8a07540a6802309e6057c80686330d5a0d2a017c027064604940938cbf029a008c022901d009e01cc3a387451e8a1ea418a8d731a8200bc65a501d997e049c0928323029a008c0228f079952044408b8cb707f633f265fc027197e33e46788cc71bd2332e7a0909a997f009c02780730e8e1d147b087a9062a339c6f48d40995f0f546388c371ad634046578aab1b1532be027818d004e0c543bf8ff700e60d9c69c4c99804e00b46304c838056009c62a4c6d832637a23abc34d0eae0d541b58d551aa2314e29786c50ae5) (q (ReplayFast.packedGroup 6 0x30ec0ab8525005e3e5c0248019003600ec026850b18ca009c03987450f5233d418a8d5d0b06183c29785c50f9613ca292c04d0a4a009c0148c471906313c8608c5c8a4b1494623c3331011303e00d8fba8a4b0ccc01d804d0a1600bc00d80190a4a160c307852f09e6303c3e5c7cb0dee32ca607c03b009a149428585830c1e3e5c2e2452582ae303c292466b857611cc33590a106951f2e23b846d0f9617da406cf9b1e823e52404c47708da1f8e06183c08f9702f41e0445f8736316204fc533001600bc15f82b5013e0ef40fb4401818600ba012c45f0802002c017803b009a055c15f82b5004a14bc04f8731817207da012ccf119ea0d5401285259cd2342222fc00b005e100422f913f008600ec026850b00da055c29283850c1e14bc636445f809e1004005802f004a00ec026815708be1494297809f03c21cc43b78d630a56422a3b7c52d0fc51cc601d81570802013422f806d0a4a002c01780430d6640343b781a28a4b009402780730e8a1ea47cc83150b1a3572263c52f1b31117e22f835506ce353222fd07f1a591006005802f009a00ec23b846d0a661cc4200837b1b3215fa200c04f0a66010c0208025001600ec0ab8aab0a4a10046528073066e1d1c3a281bf1e8a1ea484e83150736117c65a44019556013c021802502ae00ec03987470e8a3d143d48315098e10047cd8cdb1b020e6c19b81bf08bd131e02181570076131c284817f19ce078404fc0110026142c2c1860f09e633042e2809f0b8d1cc6026800b005e0104783457f81860f12292ccad022e32ec69a404d80da01342a8804d1a720d9c6b5404d82ae013468087cb1aaa149429687308a4b0134680804f0a4a34e4016806d02ae00ec2bf807319be1d1c289874903a205d47a281ab048e401c6c747cb809a340402785251a7200b40ab803b024e1f2c00580670afe326c0398cdf0e8e1d140e88f450f5202847b9839b1cf91f2e191804d0a4a049409387cb19be1ffe0a6804300451f2e0268d0102ae013c69c802d00e61d1c7a290ae8aff34e4284802d02ae049c03983370e8e06fc7a2880901410136026857f005a34c22bfc04d188e1f2c02681570afd1f2e67c804f02ae0ef464a91510f951d3e027832c8aff01b46b9851b0c0233e4027880c809b14946388041001631a462381570e9e01cc027804d195232dc8aa857e8e9f14946388043002231a462381571fee1ffc63a874f1fee1ffc3a38f450646055c01d8cf118c2182c2c18537200e20d4686851d0a22344430e84f28e9f055c7fb87ff0e9d31d66678cc709f6182c290854c98e331a4623832302ae04940938c71073631d463e80730e8e1d147a287a91f22333c678814d0f96008c0338c8c98fb04940938049009e008c0a68cc698eb14946348c7102ae31d41cd81570e8e3fdc7a287ff1f221d3c6784c71988e31a42928157024e02840df8c710f821dd47fb8c7580e6013c02580c3190d31c601d8127014207440df8157198e182c0278521188601cc67387451fee1ea43ff87cb106a31c2634c52500da00ec012802d005600a46344c71877a3232634cccf195a144c3a481d102ea09140d54c478a4a055c01d8821188e009401680291a62182c7058cad0a2607440ba82451a29311e6238c691a99311e623815718e21d1c03980510096030c6484c7182ae00ec23b846d08ca11cc0938f451ec231c47c8839b014206fc0e887c118d2334a638c1571ff9311e01d85830132026c021804102ae31c43a38c4700e531c60ab803b1ec233646568e0b199e17e427e81590b9208cc2888d4498d3055c8a24c59837e0282398c0251f4914960ab8c3b193e31d43988c5919ea1494684473182ae31a464f8c3b18ea1cc464c802f0092055c03987450f5241e40f4802f00ca31f43b78d248e6300bc0248c711a02362c0138730993f31a461d8cc3193e35546388d01004e303a64fcc3b18d2330c017804902ae327c3bf8ff7193201ca64fc157187631a46618c9f0a3e32647d24c9f82ae30ec6348ccb007600bc0328cf5197a3ffc6b18535193d332e058802e9987330c6b583611a99330664f8cb3857611cc372834a8ea714b43a94c9f8b061bdc30885f698eb31d41b0835b1ad531d66aa83731a9931a661d903498c334046848f7719e130ee036802f00ce03225a3cf4d0dc5055e01d818502ae31a43a4c0430e91055e0ab91468a53142c36385288fdb1a1413b47358e6a41ea3a4c51303a205c20abc15703eb031c017415788ee11b402f8c6081e71fcc7ca403b9ade07d46718d3d0a1200e423284770752055c64f80f318ea00ec61d836700961d2485c476f8246450a01dc2bf055a049c01d81d701411d260fa819319c50cde28480390ede3e520fac0f318ea0494093814d008634140fa8337004634f41918d590e92030461d8799805a303a3a4c0f318ea049c0218477024a0cdc0a6915d00450cde0798c75066e1e640618c9e8993028c1e04337809207d468280f318ea010c23b8465024e018c0338c3b193e34f41d4802d014206fc0f3818d1c8601cc6c387450e92143c29987a90f0e05fc10b852b0bf2367469086b5033a15d20fac1f50992018c19b44c981e631d4021814d024a049c0118323066f34f41a78d5882af03cc0618c7481e72d1c68284c9187606343f684c9187603cc64f80911966361c0ab8027009e) (ReplayFast.packedGroup 6 0x11643784e738bce3d52737c2cb1359382e2e88e0a83e307c4377433588ee0cd233bc2db0cee0932730c15d03b139762dd81d89c870cf41c24e3f9a12107a373c6e71e52192a715c153049d384637282529c17028c8324e09996621226d9c33b078536a61588d549b47308c6cecf0f025d36666118ea5025d363e25585e7017e41926c5c1511a21361e8868f5d19d9360622e90dc9a4b17d46924d7d8db206dc1624d738ba2028c8424d6f8ba2185a6b5c2b904a102ee3148c5c815702ec0554d678ada05740d2426184361e5a0f8c2a103e2098265bccb70e55358e78a86e29abb04941118f20995311a46544d598ac6145e0b485169aab0ae40fc4d4d85d231e44064d498b06075a11ec2db057208f40ea4d4581e2046a6a0c2b905560afc67e4bad85720aac1274a6b975a03bc5354d3d844a0d2a39ac7351e7534d61278251008a05c2593c599164d34b62408a129a4b0c24690c0bf1ea134561cb83349a23088c0114c9f8912327c1f84cbd8d0632f2686c4890751342623783be9a0b14e43474d0186121b54341867d19fb3ccc82282c499f3178c254830521e61bea67ac761105533c60ae81a699d708941624ce786460e0a671c33f0715145e327851699bf136c26b868e99b70b1479981b709e51d46192875099870b6c6614cd998f23e2a669c05f04cd333e0d982db004a3c9c0ea4ccb81d2098a044c0890379331e0b381d89987075c11dc23b05893306256830b0df532fe2f884f2997b19f42794cbb87ba0fc265bc673030132d61728f2c99671d041874cad86060b12654c1b70669329607a8499025d327e23783a89937165c8844c9982e200fc1c6466f8cde09ba64ac22118b919de15c81dc8cdf19bc33b84f29923086c1284c8d8bb6177c2794c8784424152642c15d0359320e25183c498fb0b6c0b485e18366075a2eec5dd0bc213ca360c6d10d81029602a80a498eb148465f4c71859a44d210cc18f0431033628f80cc98db0d947304c6986ca390a632c2f521c91ace28d86b2809b13e40264c61893244ea62ec2db21a13156032902498a700e484443d980aa3dca10fc32107b1052e0a5821e9847126c6114c1f85e2307a627c49f20c9311e01c909c987f0174741416f8a2a05ba61dc36b207130de0308fcc907f063c41f4c178956305a365c19f0d9530ce17b8f11107a126c611812f0ca603a42104c2f88fa0f3c25b4c2b893620c4788883d0262309e0f6910c98470bdc3784c1f892e3c1260bc307017e04ea609c49309692f7e254830b016e1bec87d8266955704047c248d79f0204ba410c2b310370a9c0eb480d893203bc0974809896a3de437847ff860207da3e5cf83096d1e0616d90b1049d1df63a1813084cf0c2c739426584ce0a6c132476f809e41e235fcf4520f91ace27b87808cd712241c8905e856b14c4359857882af055c0cc818d1c21055e6d1818f1b51043e21e843b086a2f7a04fc125024e1ffa049c4130d19013628e86970a9d012601c8db2804f3f8c0bf4025807611dc15f812508da0ad40938025021e024c619804d182630bc33586bf18560c8c6138363183e07dc0f3809f004e24640248022804f0094049804d0d7e30ac191866b00760494093809f004e05343b74027804a043c04986bf185619ac01d804d1826307c0f3809f229e055c19f82b5057e07dc0138fe703451dbe19f8022813f11dc236809f07891afe02686be8cd7043c0128093186630bc61b836f009a304c0ab8c1f1c86309a026c02501260132292c5251aa235341b18d2c8a4b149469a83571a6114961a8834f1acd0f5628483d4821f043c049c09300c607d2263c09d0b89043e0128157098e024c613837b186e13ec617860b069a307c2908e43106a304c3fc87a9077a019c60f8521069a04940918c3f065a07a402c817d0676305c12c810e898f009461180c3004a00ec2638c3708ee11b462983c4898f15440128c23012600ec2928c37018611dc236866b098e0f12335cc13064611dc15f812508da0ad40938c1f03ee079c48c802310360f12292c025184630bc6138157183e030c7218c128127024c01288091845117e02e876e87ab00e4406404d8186308a025c0390a123e52013c125024e235c46c8022804b00ec0268025004e44fc1a68c531042009e026803b08ee0afc23682b5004e00bc03381f7009319ac1e24027818600941a6803b009a14cc2858c550c1e15cc3628aaa804b00944048026804b009c0618025009e012c6434025856a0c8c01282bf03ee049c0928049004605347e78027009a00ec0ab85250c1e0f546468cf1199e079c015891911ae01cc19d85710e8a1ea43de8f730a5635221eac14d004a055c01680730e8e1d147a287a908be1df41cd909d1f360f54715477d82ae0094026803b029a117c01680730e8a1ea415a82bf03ee14cc285806d024e02840df8c6d066e0cec1ea88d702fe05ec2b8852b04b21a3c675445f824e331c3e5845f066d0126013804d007600940ab82bf056a049c024806703ee19ac292874903a20674050839b1a2a00b472e466b803214cc191850b0b06183c2fb84f3067e19ac2b945258efa14946988c85005a45423bec12719ce3504015833700e606fc3a380a11e8a427a292c1270c0614940df80a107361f2c18a90830ef91f2e6638cf100563e9c84e45259886331c19b8cf0804f))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc257870d0285399e166830e9a0b0b2c16689b28df3065c37c84131a091d8e3b1812e84871254891812e8477090c11d41978daa08847f7418b9cce46140c581971b6946166d881911cbd399e8c28e66a41f10ec21c8ae4a41b146c2a6520b85720aac12a520980ca4092903c37b240d1eee1e587baa40f0fe430b864f0b99481623f8f04a407091c0754bcd88fe11f45e64d058df633ac68252019e223e2a8ffcf331a2334441624ea383da079c75151fd82ee3a1a5abc461077d2d461018b5721f22d428fdcf1521f147e624a87baa3ef10e458348cf85e6452a455c8c1115643e446751f585e644928f9c49505d244928f8c79f097147be21d86a2a3db10bc21d8bd0a3d7057478341ef85e604840f751898c6a46228f4c3c508f20f742f651e785e620328b9d1730f5547961088994a3c717cc0fd51e1886a03bc863880c9e6f319479b8c9aa3a70bc48e98a2883df3c443c48797025607bc12f51df87b630ca8eecf370dc52a1610389c2847318a411c4a6b950a29aa131c2ef04c53ce62858f38a32f145432851038506032c3ff413381d204ca78cc12112f53b7678c86a2875f0c048cb416d9dba440c7ec816d075d476e2518c3288b3040460b41f1907a1b4422c81f0a3b303fc1a3806aa3af0b3437151d5873a2f6a0f1c1e304bd188629c8620a3a73d0432d82638ece1e5413151d183620b3c39651cf89021eaa131c21d04c5427e28981a48473037c11c4da385ee427a5f7cf1519352cde18082f709363f446d1826e966b3ce42c191aa964f2c9c5f88b370b363012593cb350b2e2c9a59acbef1669473616f82c49ffb15947fe51cb8a2617128e4c305095218942f486faa38f16b42df8cbc9a8b10d46a24625895213cc65e85ef0df5077e31283e303bd3c4e17b8f12a38b0c047ae47b988ba1ee28e1c3010af94706175915ca37f0f941a55133860e02fc8994d879e2220f46c351bd836602fc3ff51bb8ae211341c651b9859246a28dbc5cf084146d619d838aa36718fc06c51b185a2326a8d7c14d034946b610d826ea357135c2fb4fc781e23f1a8d4c2eb061d469e3d0883d21a52ed617282eb17694696077811a9d070c1474151a38a6613ca8d0c48d0b6e40028cfc7ff03f60ae487f5117860209fc8cf8769108e308c88686530ba2445a8cfc27f05ee126c676812f014603a48ced19d0ffd355609680e904e63f4437b8d54a33b0ae47e84fc785e2199c7e38c1ea333144c8cc519b83ae010c2878172a33300fc0b951979e2220f46cc82b91b0d465628781d8a3270f6c8c94d8785ee361a8c9c6530841464601e80e6994b0bbc652518f89ae19428c6c30721f5462e2868650a313190c279518783b6075c0218732a30b064c6e24631864e0fc2316c04300820932265c631099618b265fc5eb197d460e16e90a90305460616e80130c9645fe1288045049d45f624d82f7025d45ee16e864d22f3122c0c14ced85ee33b28bbc0e51e9d0ebe24483af08de0fe2789c30f1e263d028bac5e720c92fbe2d08beea2e7114c2045171872217d41e2516f8a1e1434129516d86763cf62518f3ca2d302fc8b44a8581e203b4542516b8ba2028c0fd51698bce07ea8b3c4e909c21a3a8b2c44107b63d3a8b1c5110b8d457e0b58252a2bb38243795155829e07e28a8cfd100ca07ea8a7c39720bd451625286faa18b443417b849b2189450e12690b702e140ee36c903a8bdb17b42f984f2a283034c128513f87b6110489dc48907e144d6285857509c2171a884c83d20ba1b4417781211e2220f4676825b01461e5c0d781fca20f03f407b8022a1f702fc0fb425b85e2126c611825b025d33ae36b8ceaa1e7010402182529947122465146bf906a1afc3fd50e584ce106c1e150dd8722178c1e24f038cbe3c0a868c7db080943361f18478a18f1d9c3af811aa17b05340a8824ea1770f141e183972199366624d82f71e2220f46cc50b7849a145412850b58ca6109a858c397078942be034810aa0ff0e4483f4cad844232b2856cf1118c142a612785131a69428e24685b70305427e86988470ed220320f8c2ed107a1e240f88796a13b038c128509b894e04ea844c6450c6e3232841c4ab20c9022e23a808b072e428a83fc3c50bbe44e41d4507d88e2118c1f94fe78a5e3f9a46bc49911ad41e62f49078a0f70cec20f47fd900a1ff2661c05f03ed08fe15c823f03ad119636982db1986075c2328247030541e62f7864aa0ef126c17b822104de40946d1c65301d2368a834c199031a3a2a82ec5d122194156314824ea0930cf41e1466d87c219b431b8d3ca08b43c481ccd1509e540ce66086b10e55367617b849b1b3a4432816c3531ba13d7617b8f5ca04b08841364cd380c2334a80ec0ab2055404630983c2a01b191c1274ffd8ab213ca7f3c5310df53f8e19d84a3077d3f3e15c81d49c7f128c71f4fbb8a621a2a7d8c49905ee307c07a8d9c9f4f0bd48694f859e0e01840854f818a6a404237ac6530de93dce2e8910d108e1da47a04f5d836607dc2be80a30ba23d746764f7182d21e02787cf0f18c93d76787910c9ce706cc7394f57860e3c8263ec5b518f939ce1838e7284c703b41314f4d89460c143428e7c9e83126c7c54f3d9026107a796c2e5061d3c9e783810a8ee71dcc3174f078446034c1264f05859a1b82741c6850df539f62f186fa88b3) (ReplayFast.packedGroup 6 0x290417b912491570e1c455925b089d22ae92f8aa124b20e1c22784a307b619ac78592290b9a008c32786e781ca0fe21ddc6f9095e185c36292550c2e1b1435d80af016612bc16a83bb0ab2481c2b78565089e128c1ed875124d61b9c1fd8fa9004618b48c246e78ea22a8478584f30c7a0fe412b83ea87770b5430b86c50d7602bc05984af0dce0c8c1dd837b07f6113c929925909be45bc07280228dcf1aec06186170d7602cc1d8802f24be0b541898f330e32487455080b30d8a02bc05b80a308521be425792590dce294427783250ea2417c2478c550d1212d484a87e717623c544554a51a4b24874214802301ca45bc93585791a6a11043548a8d1ece12d45d887e50fce294441e8f151fe51b9e2ab8531089e3d9c251810520451aee37c84af0786410465480c90d761854362837b10520fec92a84a319063ea416a831320ca11dc1cc8f3320ce089494246bb819212bc373871d0d7643cc85ec143095641941e28a3b87320282373c1ab078612bc30b832301921ee437c874914761c9416e86e524b2460c85e924521e608840a186e7215e407251dc3c3095e185c2c780250646032465484290df20b5438c813d062649647998a3b012e026c3358023067e113a51dcca90b1e00947999259243a07ec6e2902714920b1467584b504421f943f3883d1e2a4a147f98a3aa50b0f0c19184a30dce42ec941c64f21e54a060098011211243ca524c493092a292293fca41096a3de488648df91c223941e588de994b44345668ca515f121566e28854a2b70c948ad5077933a41dc4b44c0fa1f226921a4c32323fe33ac1a48c0ea4fb005400580a0a47f19148794d158c2e1ae435685610aaa0f0c82080c9064648fc69e90f30556028468a801d09e549ee19a85b90c2d49e604382c4961308241078b0907962c1a684c4a30a6614c46844e859d0a06346de4a8d892612542488a8ca4ef11ac1e0527585d22032933c9a31dfa26c23fbd2070af11b9e1918c83068e1fda19ac2db0c2a40443dc904119522d14191853324ce1c943738aa9057e0cd2933c5610d5a1ae49334ca988d611d41e246e78c261ee4299861506461b9c6548aa8a4e7128c20f48f585b62d1484488f4a4e30c8c0bc90890d9949be034822ca4db1d8c25b526b82a240e291fc56d0d5a1ae469e923e97d710ec21c8beaa4d3320c11650398572089481c48f585b62d143c0825102d223d2933cd3d208b13cc0db90449c1f07a4707524396be490a373c5b905b614cc1e28b4508c20e5c37352439b96490c6f15237a46e378c0c78dbaa4cb11bc23083f4a4c70b740c150d9a1b21f92930c49321dd491615882a7049d23d61128c8c8dcf0b74373818291bf237c52288f4968b05349224a4585d61b02520ca45148244ac5244a69a4ba2d144678a7714d244ac53c525f88d611d41df525d88fe283292dc4a30ea14966007822301c6450a92bc14d029e075292ad17b0e49494e2bc82b50a66408a528ca55149644ac528525187be3ea2313c2250c4d493e1b68ec8995b048c656524d8e4a492e2dc917aa4933a640c68dd896bf2d7c76a83551dd5491e6ec8e4f022238e2922c14f03ad490e1a98dd296bf0d841b68ec0968b2d745a2912b16bd490628985cca47f15542b086b90c2a34d40a882b9207148be2c78024886f10dc4bf4ff39fe643e44f78a391dde28d26f3d0f91391342668484269b5f070c0e08e028807108c6f28daf1bce374c201922ea47b370c0cc8ebaa47710ec5ee52398a1a143c12747cb89261f2a91bc18d03323a8272dc65f1cb548d632d89e6a46727b47d88a20a46325fc89589709013124c40482f505e226e2856cabb119e292211fc2db047d41a623e912a9fe7285c50d912b13c92d5e008801315530b743258182954311745ab4a3b95422ab45548fb114753fbe24988089b8b41a46e2818f1b6937168348dc499f31af412a4bb1892a452c25a82f705de1f948568bb08df312bc2f1870d19f23fbc37c807d1fe51be62f1870d1fe6178c25483c507320e5c23b846108de0f0c832856f0df20e3290cc2f3048547ae16d91eaa423486421b921aa40f05340d14743892a1d0c096518581ca011e0b18046a0cf18b40504cf98bc612a47f783c507320e5c23b846108de0f0c832870d095e33e437c85e31fe72f7c0a14f278a6615e47f984df07f20394071844f223a008a37cc6ff0e1a1c141bd837d0c2e03240a18cc11e4e0b6c0e686f89e4f481c07280a099f31c1438686ff1fde12bc0a185e309520f141cc839708ee118423783c320ca1d4436a830b19822f7c1338539067e0cec83391850c2e484489b85cd05b633e479351858ac60cbc1f980c901c64614085522f949e2a2c2d08a7aa45b026c0114fa984463ea2915c47f1335461636a8221060a1bec33e8cbd19b64612914c4df09da1732913c0a101ca0fca912c5330af2137c32780eb01ca0faa891c495224604b2901c2452405488e327824ea443007c279521f87ce094a90ec47f08fa2862313c63d0c4d2f8621d842f08722f82125c3f304960fc21f5c0e300450f9e1f583e699f30b6c67c509d8c7a427266dc2db19b5486e21d8a0aa433282c1e58a16a42f02dc0a1521589e6484e00f8104a293452401d5211829a144c68885cca1670b6c859518580220282688c2db0396059c6884cf98daa0c147998cf89fdf)) (q (ReplayFast.packedGroup 6 0x27490e834906263714201842919c6483a201d0770add0d2609e8c851b8a100c2e88c851b8a027490e809501320b6c189885521c6362c2b78f67204a229c07d8688866b04f464282db168a174406481d903b6028c05983bd0626059c0b48dc5245616cc15c82db125e3fcc27988a71f7d022e035808b095e1be438c927b0186092a045c06b095e022c12586f90692030c19a434980d612bc045824b012a026437c82db0c2e163c2d485b503a2073401284af04961c94061834886f70b946384349878632a41a486472489092e90b80c8811701ac045837b0c2a092c0618e608497022c061808b01660dec03582db0c2a2d1456780af03b2076c0b382b904960c8c29986ba84971c74035837b0c2a0ec490e82db03b60ae418981d9011602cc05780a3027a1be412588d9064a00843a883851fc6123c2148107096a40943f28bb1107a23344598efd11a523661bd855700d6059c16d8615168a2b3c04580af01661aee01186bb2089229e7b390250c3a450235dc2db2139092e550921d02ce0b6c5a28acf0af214c413786bb0852092a35dcacf0af21aec8918bb101d234221bdc08b00d641ac90e80c306f5100e214838d241d0dee0358c85015e02cc05c80a3027a1c7416d86f924ae0dec6e28a4908060c8c46c88a7070e483c8fa440380d6371418986170b1e0094642813d0e3a0b6c37c8d8b00462ab4201833d213a43c2201d20f08062942556c023027a0b6c92f8d111e0e40942d98ff286f701ac16d816703aa0ae4072824c811701ac16d83c3195203241918313013202540458617168a14cc567926b208a0dec31e8c5c86f70f0c191806b195203241898099012a022c30b853305b62d1482087b90e3a12bc1bd8aac959f14347b84aad87e2193c31e904486f70c8c1bd8f2681170b6c2c785a90b6a0734012834880d7022c308917b0116184c0d5806a94d332348df8022925f29a449788cf11a529a651d82f705ea22ba520c2e71855058e51d82eb05ea26ea035c08b0df201ac2f381630c2617446e2922b133a1eec51d842907191eee17582f51561058e03584af242e022c3dd83b3095e01ac30881431a1a058a51dc49321b212d2366c41524dd058e04586130bce371419184af0df201ac39280c92502174493e80a1105e00745559089088649c4366902b0ca60b8c0b188ab10821bbc21c8ae891573c544cd899121f22612404c439159d058e915816310122ab41028aba8f77022c25786f900d61c9406492810c63050c2558fd714760f022d9c4290716483a035c06b062604f438e82d50116184c2e886f9070e0cfc19d8dc524560e345468429096a49643f281071e2220f48128ca5148101ae189813d0e3a022c2f386130ba21be42d9806b01463714907922b20ee29422d9cdc50806483c915856f9492290493f84b5159a48043f2406b8116179c064858b062604f416a86110fbe15bc04b809b1fae16c4235846d09460b148ff8221021201aa2b7c08b0bce03242c58313027a1c7416a86130df212bc93e8dc510aa15bc40987df244e0e641e084a3215915be22784a3078211dc23a839919d647fc79992831919158e32386312262407c75e80ea88073d9c0bc902487770bac17382e5169d088e21c8bc482c72b6c56c8aa3159e2b4424987ba8117058c04584af04460c8c0a184ab016e03241e290bd072e0044879864b0dca14cc30b4223811612bc1118143048312ac05b9064844712bc04586f90e4a088c0a184ab016e0f140648397217a48fc2e64223828612ac05b90651a29058e1e180b7202a022e04581630c2a090405c813d0e3a1c641dd86f906260e346e281ab2456028c16a920f04463fcc7b3841b20490fae6e583651bc5022e0b18615048202e409e871d0e320b541dd86f901860c4c82d838b0b1e0094051921d0356088c6e284a3241e0efc52882210115088e0d580a317c248f4111902514a1058e0b1824101860ec20b1c617080614cc191813d0e3a1c6416a86f902c615bc2b1833b24d634d431486a9062609bc1f585b3087610bc54445b3887648cc2178c0087d7487454688aa82c7185c2018533048202cc1168323015e028c09e871d0e320b541dd86f9018616cc903856520720fac0b1802307c63ea407480fb14d2315421bc4372435315690e92110e8529a690e91230d7748c44c143eb849a46141f545b386464892201c2411542100c061900088070eec1c282410186090405980b9027a0b541dd802f0626100c2518e3f077e426404544038e32497c18982d5048202cc0178f33154202bc05c813d0e3a0eec37c84030346058c125c24b064e3cd2201c0a305aa100c111cc5501a6003c111914288072f8490e90251fe61a345348bb12492100c1b38e8484830b541e18ca901920c4c35d858f004a090404b809b0b4e16cc1a481fb204d090618980c905aa0eec12050ad933a25a44cc8da31325090665490410f72090235dc0c905aa0eec3dc904119520c4c35d48ab896a1f9c78a87e5107a22ac8548a3513de44ac51c50a985a61b82455d26713691aee7fc824187e20fcc9138241024e49e21ddc3bb11561aea833c47f113d22ae30a81aa8d7722ac35d84af242d22ae1dd858f004a185435d80af016602e405b80a308521be425782d50e321c744558dc506263fcc1108f672152104c29c84cc9fe748ac528ca49215a) (q (ReplayFast.packedGroup 6 0x1a5c34e8c49186a024e049825904d23f7460c40938dae1b540498815185a4234620454f83361d1c2a78c288eff3e8c61847458dae1b4c3a2454f8336117c3a3819d0a42061427d877f188a30ac2a78365186130ae0c28c2b186a1b5c36a86950d2e312466b8353185a342629c84130d11335e0c286d70da61b5441a8f770bf23104391827f102930ae34e8f8e8eff1d1c0ce852108be066c0c286d70da6091c8cb86c31a111d1e3a387a90ff21dfc7fb819d08be061461587998dae1b4c3cc4c2b9856335c1b9836d1a65335e290854d19ae182c6994cd7809e335a3a3c04f033a06143a3837306c220fc18a8e859aea353c1de8c968d871b5c36982470d86465a3a3c45f0dae1b4c3a38799848e1af48cb4747833a1d1c3cc804f030a06743fc8315107e350c64783bd1f5a34ba3ccc19d0e8e1fec7a28c2b20851d1e6158185009e0c54290880104b215342a7860b0d2a35dc0268799005a01cc80187468f331b5c36a8d4b102a350a1dcc54d077201ca3a2c247232d1a4618c8690833b117c0ce8d03033630e469d802d0f3231540398323033630e402781850db21b5c0a687470e8a3d143d483151b1a14dc27984f5208531561b38d6c8f3330e469d8d031aae31543cc4e79a0e236326f9c5ff188520b6416891a9be31b6436b83232345378e1de8c409b5313ec1b690429b171b6423a82c308d6118c6a58d2f0646188222fc45f1a2d349e29981aa9a3b09d468e445f833606ac0cd8c251b1634641aa8cef030a117c2978d2688bf33bc0c2845f1a4f41c4693445f830a184c36c86d50bee078422f4d8b8db21b5c0a683231b16347c28791a29b17066c6b3c53d035534b61d18f9a9a131a547c78c348d27104c3494cb99f320ffa645c25d197109d636986d5098a1c820cdc19b1916342469682751a23359c69b83651ad109d613a8d109acf0da41b78d329a5b3424645819b030a031c0628d211a9633cc6318c8f0a3a3d92690c3651a35345668a835906ca34ba68acd4f06a634ca688cd1906b2346a684c19f0336347a645c19b033e322c68f4ce388c611c46524c8b818a066c67187a919de20fc6454ce38ff2066c0cf818518d2347a659c4ff073a0ca2652c51507e131a66778d170a4231a441a4c858a3e148467b4c698c16346a62acd571a760d5461c4c2b89f613e46a347f38a5a061c1ec87f30095009e0c7805d004d30060e18f9497c301540c781e7004d2f160e18df297630f3c2cb808696b314842a74b57869e0e742808fb700023e6a5a8c52f0c2615da5a7ce7907f1009e2908026968f304c58fcf831e592c26175847f10112b6e2e986c095b30b4c2cc808690330e4440c415b8a12056a568c2590dd1134e01584d280e7013c0c68072955b0114075491b8a5a3ed23e4c3a30066246c3e44a699d5e0d447544a51846638c2524ce0921dd24be24a84b71ef2308a230c46f08c20fc247ac4391de5237e2378d0c91b302740ec48d3887612e2459c0ed05de090a455c483087e3c5a453d1370b8a1b646f84855843a3f1a413c2eb0f6a12da404c2cd0f77304c3daccb30fe11e764138f048ea308942f68da88d7719049314631861e47c43d345b38b7a19240c145a985ee434a2b7c2c9061d158e36881b10f3a3192216c491085a12d228bd269078510ae17a8fee88070a246b343f7860e34821e4c18f18d10d2623f8d2c845708ac8df4335857e00942c782ad03b5092e01580068013014c004422389360f220b1c34f07ed055e0329058810f11fc5a3406b895e0cd412580c3010e12bc19a824b012a026416d806b0df2050c255915b02ae088c3088613168a493435e86b102c60e2c19f8d8b0a2e29a20b1c6f900d60cd404384af0496050c73984ab02ae088c2e88613013a18449268711051248740b182db22b6025404c9203168a075c159902b225e07ac2b78209138210ac4de416382c648dc4ce4223895e1be40358335010e055c93d87b92082407c39241578d924932043c33500d612bc1258403095602dc04387110d92055c3088241078a1ee493e92290732158a0abc06b010e1b1c364827d05121af43888403016e12bc19a824b0df21ed430b85d10bbe0d240ab82b1054e0b8c2d98255008218c41d9838d0446267424986f31082343445542238d7607ae21c89f282af0d2405b902b071a055c4ce880909261eec682915c82af12ac05b915b095e092c0ab86bb044616a423f81eb012e026c7eb926f225e10e449d46bb8412083c8fb45a9963e080c5ac41eb8b520bac0f585db85e22d0a2d9c24501d516a624986f30d8221045848f1516a226921a4d23724560d22043c403016e12ac257833504961be4392869105ba16a4656808722d206f42c590b08b5312bc19a86f90e4a100c05b84ab049601ac14785a90c2618542ac83c50f7242f41cb8b568b530cd4035828f095e100c05b824b0b52184485e8043034d16a619a84af0df24952201c4af02860cd618c806a811706540c38e9a80d701ac925806b0116184c64285e70ba21be425783350496027490e84030166050c8ec8dc5069215be2178992880701ac19a84af0496027490e86f90e4a022c3098c850c2217446e28403085215bc8ac88de8adf0b6c5a290e301c623d2201c6f90bce17441a4c16313390cd6035808b0c26321416d8611168a176c2ef85e70ba21be438e813d066a) (ReplayFast.packedGroup 6 0x472a002c77f06661b6436980051a76143c0cd8d091a7d066e66b819b0b1e001469d850f00ba1b6416086d7055e053429784f3002605c40ed8cf3000206340608c2883370ccc066c47524ed0016000818f19e50006000877f0db21b4c0028d3f0a26171402fc61119ad00160008d330a72001469d851f09ee18142a683ff0ff10016000877f0a72017436c86d70da6053428780cd00be00146a5853109e623c4472859711d5033619986d90dae2384279852f24bd001628780011a66017436c86d7029a03343048004819b017429c800100be34cc36a86091602196c32c882d19e5017e19980518c26497a002c00511d61d1c57f40058ad6155c47684f280031dfc18e853900ba1b6436b86d30daa05340008037000a1404028850f00be0e7456e8af111ca238c5798f9b09e61eb428c855b0a5e14c42ab8aef15da17f42c88d9f0caa1cba02fc00101be017c049d07d0d86346a02fc0df1885014600080df08c611c465080050a02000401b877f063a14e402e86d90dae1b4c36a814d00a2017c6b6839d15e223944718af31f362bb42c884f30f5a17f428c87a91b1a1cbc29a8d031b26198c374405f8a3e001400085390c0e38ba028c0010a7217e402885f9000a140400080370efe0ccc29c805d0dae05346b6839d15ba23947cd83870f6200fc4028171037e418c6468d8c800b00043bf85390db21b4c0028d710a2617142fc86151ada014628f8e2e800b000406f907d0002037c3bf83330a72017436c84750dae11ac2318471029a0fe428a80510126017c0028add089a2bba002c46b08ea0ccc1df814d08d61b5c23a86d900ba14e419985150126017c3618005089a112c066400580ba0adc36a82bd000a2bdc58186530cce09bc56540cd91c22b846468e648127110421f88e115ba2b8427983cf15c6177c1df405f8d2a1b0c02e82b70daa0af4002865300be2be432d826f158d017e32982b70daa0af432c865f04de2b32002c5150a72017436c86d300be1d242e285cd0bf206fc04980051901024e36b86d50d521a2468185351cf1017e36a8d890d5200c2028c51f0c1638ba000c77f0a72017423186d508e232e485f83f101260004019839f15ba2394579832b089a11043d68f4515de2bac3d487fb0cb2066c15a805f019a014215ac6d90dae1b4c0a6850f09e614c42ab85c50061066e29c82b50336014636a8d930d1a2b4468140018126017465c90bf08e2118c1f8877f0a721b5c36986d500a2017c000858f073a2b745798329089a11042248f4515de2bac3fd8659056a364c39087bd0c2d0ad628f86051069000602e90bf00a2017c29c82b51876144c6c480cd0ff61fe47a28f9900010ad602e8d230e92317a02fc4fb0a0a3642028c05d217e0ccc0cd805f19ce01443a485051b35017e860850f0a72017423582b70daa0af4238838120a22ba481882b5084e017c1388adf02762b147cf86671989014629c805d19ce1d240288c3c8337143c29c805d0db21b5c36986d5029a0e7456e88e5089a112427985570e41024e65c80931ada430468d405180a200b485c409380ba32e485f847108c60fc43bf8429012635c428f805d217e35dc28285390c0e15343fd8f452086343c6898c308127017485f8d770a72144c3a58c3b1862024c0cd4d13818e31aa687c0331a591d2e02e86d90da61d2428985c518d61d2c3088d748e9714e43a580c5192d34262e2860f24bd339e28785390db21b4c6088c77005a17143078e6918f5335e199925e9973118c23883f920fa1b0c6554c558ad6339a1ffcf990b1a33ca000d05300020ffa348c6c90d21310e231847107f130ee02290a4982b1a5c60a8d8498571b2468f4c1984d2305602e90bf20f91d1e2ad84f28a731d1c29c8c1506b60d546994c1598620d3c61445398e8e14e46168d2f06ce353a3bfc05d0efe1d2423a846307511dfe23a846307551d1e3a3805f08d614e423a83c08e8f0d3402e90928d271a4c3a38d53069e35a23a3c36306a2353a349cd2f1a660d5c69b4539869a14e4349805d1fd914e629c84f91a7614e41b98d328e8b1a5434b8d170e8a351a2fdc5810bf6168a349c5391851153e300818f00aa310a29cc53906ca0db41a6805d1fda30c229cc05d09f2315461c834d1fd913e60a6850f1be1117e36b86d50a721a4a0cec02d2015066e27c851f1faa20d434a85f91a3901760cd818508be067402e8c2119e6013467b87470ff63d142a7474789f6033467d454f80ba06740cd8c211b5233ca026c36d0a9e33fc3618d0f0d6e344c049804c8d6f1b5c36a86b71a11153e191836d0db211d4161846b08c605342a78d130c42144c28a8d071a1e181c61d869d207d153e1b684fb22ae024e3fd8f451b5101760ce819b0e8e024c3bf8747033606742a787f9012630b402e8cb881271d1c0cd819d0a9e1fe43d4883f182a0ef43a3819b1882066c22f8747030a153c3fc87a9062a00040498c190ff63d1435e8c45200e30a260cc7470336117c0ce809318321b2461a409388be1d14049826898330dbc618426988c611c41f84093833a066c3a3845f030a14842a787f90f5220fc60a8c2b04d23e640498c491ffe306466b8c2d00ba3fac7a44cd7882a0ef416082b70daa07e462081e916f2199c5b64c2b82fa1ba40f48de3185909a62a787f90f52066c22f8747033a061434a8745188a)))) (q (q (ReplayFast.packedGroup 6 0x51c27c80a7008614e40008d3f1b1200b427d8d0700630644290860b07710006018814709f20c8c05380430efe14e402e86d7029a1d240cd816321e214dc000839f18e631ec62d84fb0e9d00060a681470a2613e405380010a7234ec1228d8b19e61d1402787d28063051c3bf805d05820adc01882450ba205bc0fc8cf303d22ad2018c14709f20c8c053877f0a721b5c0a6802d006236240cd816321e2146429b8d031b1a07a402b4031814e00b4036814709f2010c0be838d0efe14e402e86d509f63e443d68f450f521fec0b78af30062066c19485f9241900c627d816f028e029c29c8d070a42013c5ac880104b2196c22f803082fb1dfc29c805d15ba05be0a384f9014e06640c68d02828f029c03680430efe000429c805d1a5e051c6ab838702de356c3a48c67073e066456e416f800234bc0a38d570086029c03683870efe14e402e839d15ba064467b4147814e0004697802d00da010c3bf853900ba1b6436b814d0a1e05f46ad8501073a3e6c3d88805028e06fc0b78d5f0a5e0ad427985f9128a20cc362838482df17f48314147800234bc021817d1ab60e74053802d0a7214047cd87ad0a1e0c6c02e86d90dae053473b9097002613cc0a38d61048e3462053c0430efe00040a680a70a1e13e4697816f02fa356c1ce925f056b1b6436b852f09e6184c4aa417d8efe18540cd416f8002029c27c80430efe17e4304819b1ab5029e00080a7185a010c0008d2f1aae05f46ad816f18ce33dc1e480c1192505be302816e82fb000469780430efe01743a4819b18ce17e40b7ccf7190a0ad2053c0430efe0174053816f02fa30f4614874903360ca460885f90a360ad4610417d82fa3062194c32300861dfc02e86d90dae05343a48513033613cc2fc85190a6e31ec68582b5831e31b2122c3230db21b5c0a68d3f1a86144c29b84f282fb018c01f805d02f905be053832300861dfc29c805d0db20b0436b82b708c611c40a68d891a7630e43a4851318e613cc1cf8d030a6e36340fc81e916b60df468f879907e1029e29c80a702de091469d80c5193a031c60d8c72848b018c01f805d048a350c0be814d0dae1b64191853719c613ca122c043073a18142c783230efe017436c86d708c611c40a682450a6e13cc28a83f100c6118c238837d20620fe2122cd0b0c2e063c576417d86fa01fa0b7c0a70646010c29c86d90dae053461c8c41185213dc29b839d09e61454622816f02fa3e1c7f4417d98721484610416f8d2e1a746248c350d6e3092053c04302de30a41ce85fd0ba2163c3bf82c1056e029c30b81f916c505be02185fd0ba2163c3bf853900ba05f427b861706520e743e48bdb06fa0ad4060824518de14540b78c7e856b2bb42e882c1056e07f45b181ed05690ca627b85fd06520cae0608c8f17c233ca194c58f05820abc0ed8c6307420714594416f82de32ca122c03f00ba05c40df84f70086000429c814d048a362c631874507421acc3fe85fa848b00fc02e8171037e11ac191814d08c61b6423a82c30c42146c27b8063008614e41ce85fb100e200c7b187fb103e402c7f48c81006e1a6c60a8c5106fa40c20bec0430bfa163c69d839d0ba21dfc29c846308e2185c5ed837d194a14e43bf8bdb0ba2017415b8c991a0615f40f48b62828f146429785311abe359467b85810c32051c397416f9e8a1a743fd86b2814f07a461040939f5e01ca02bc18d009e422a021c0010a72017436c82c108ea1b5c161846b056e118c36986d5029a1dfc6a78d33064613e46b6804300ae35c428985c521e2188428c853719f607e46bc8d75031e07a47bb8abb15661fe41a087a9156e199c0be405799f600046a784f91ada015c6bb80031a6613e46b684fb0a72024c3fd8f451a1e31ac3038be10186325a049c5210c0e152202bc05d217e024a021c0011a9e13e46b6877f008631ac0b18d7100ae029c6bb405780ae346a0b1c6d90da6490202bc0031a660e8c314846308e2015c36483f080af071459540438002353c27c8d6d1a661dfc29c805d0e92010c7ec8d7102e208bc28a8d770006346c1228cb11e761cd402b87b30c32205c6bc84cb0d62165c2cc8b2a80af13ec79d87351e8a134481e40038d2e1a746bc8d1b0d6e35a2000c0030002015c6b6818f19f5029e02e816f1a35015e199925f0666184c36c852f08ea11ac36a805680070ccc36c847508d61b5466b80030a5e184c02bc5f7000b02e41e04003800a0174001839d073e015c6c4874918e5015e0028003073e154a001ccd7000a1dfc19985390006066c02b8d89019a18245ed8387018231cc195832880bf1b2439140578efe000c0cd8005066614e406684c9103e1eb43d88f990eb216341e986051a0d000e02e805f00061d2463983ff09923132001c05f0bf2001400085390ab636246398003193a340c0c680c11871000e280805707a6058c3e787cd0006200c7a28f9920522d5c05384cf0406168a2adc05f0aa70ccc23a846b0782132600084c90aa606640608c208aa7063c00044c9831e316a1ffc33308ea11ac264405f80be00142fc8cd70efe14e4194855306571a5404882c1055e076c36b86d51b12140468781c50f5a2cb46818f9912360ff432c87bd1b250ca604882c1055e076c19983291b1207145958b2118560e0a194c51f09f632ba15acc9d031e32220cdc6d90da6) (ReplayFast.packedGroup 6 0x17ee07684c88b630bec2be445f8bf63bba194c021111a1c6419480050646226445284930876419c25a87e51e220f0c12380a308bd168e13c90948b230bdc406458d88fe42a22b1c3190359154e7868195030e3a2a277c2f50ac513ae05c81fa88bf33b4427432d8e761b8a0fec0010386001a0cec2c109dd00ee1ac83731b8d0016002888d0043117c2c840139cbe06346d84005802600140108749033a13ac2e886c105ee0bd409e803a802700843a4819d09d6124c00984b6833b091c27580210ba20cb40fe89451182067417b84290e9228ea0fec005065a179c27584930ba20c8c23e83cb117a29648868a3b108e10a43b48131025e028c0748f3d03f90cb62758021000a17442f3832d118222bc23e82f5147610a462a843b11990cb62758493004200142e88323064a443417b88470ed204c405183c109460cb451d847d100d0cb62148c5506590fbe1f7824c89d7001419488a4802700142e887e5107a004a272c4930dd9137617886c080430c940108d0c856b028c8624021848e00142dd858f0b460ca42e880208077179c4574021914a227c42d884f08fe0b4c00dd1dd2219004e37982eb05ea179c48b4005848e001415a884e800b001400d888d0042004c2148323064a12a42fa83c1048e1d24051887f079e00ea15ac0050036223436a801308520c8c25485f51fae028c43082f3229611ec794922f0b6100ee46488cf124d008601d802110b621cc10988928077001401086d5002613ac26e8325056a1c3c38185c7027a154c794803b075213922a9c88d0852122442d884f10fe47e444f44e58aa6259c487859b12b10ad625480048043091c00285f5000a006c44687cd1126004c2e884e509ba0c8c19284a9078200842b980c50f6221e2010c88d0952008421484b909520c9419183c1056a031440142b58fd61cfc3f28f11014614f4306858f1e12213c24a813105e61c0c3fe4021864a0c8c1e080a3111a10a425c87e51e221f3c24a813105d21f4a00dc0050026128419283230782006c06184c1005e0ad2002c00509ca13ac2fb881f09ba0c8c192802101721f7c1e083ab0752127c04e85c70e2a050a010c81f06460c9405c83c109462264452884f1b46221a002c4e509d617dc19183250042127c00244ef8002075a010c021111a1d2c27284eb0bee207c00984290ba2213c452832785ee28ea010c4eb09ca0c9c24f888d0946123c2fb881f002610a40a1871506321d2425a87e5107a139427786890bfa207c010801b020e09ca193c4e509d617dc19283230009004e2c68591111a13ac27287cd0bee0c8c19380b90fbe004c1f9481f86460c9425580bf0781201e40689508027008400983272041200e19183868ffb24742cb892a8f9b091c3e647f9859a326a3f7c2c91e591f4e17989168f9f2324457820d116d1f3638490148f9311fc45947b397de1e8a3d8c3230f62447c1a9836186c237223d8c3231d7e0f4c7704799861a050a3bfc42f01de090a3acc27b18b91d3e86187e68e9711fc23e895886530c8c19284a906511d2623e887e8b4712342d14747a4ea03bc86347459e3e453239ac2c91a991aa617586a88d870b346a6469b85aa191c34d46b385aa1a6a358c2dd04a11aa6164869da34e46a234dc22104f2094234bc2cd1e591a4e173830e8d23088413c82f904d9198e144815d04a504b6051812c8c430bd451d445f88be112443c460585d63fba2fec86d114a307c44345fb9ef212c22d1c325223105ce0cf81728b23127c0ce8323064a0f04062838510f116362c684e509ba0c8c2b9857500fa0e122c6c3230706067443c45538aa625542d0890a8aa7165c2cc890489ef06540c38ea087ff0bec7d043c987360cc20cec3ff033a0d3419183c90b1a0d5c27b855314d116361e483ff033a0d3419184f71d4e154e27284dd0aa50f261ff819d069a006c009835106c60f2403f455383421b1c2bc45398a06300227bc32309ee3b0c1b78ebe89ef0d741ab8eca87ff0ffc29c819d09ee06842a9455b818a387a2a9ceab069e3aca1ffc3231d8214e40ce8edf06ca0ffa2a4c305233d14e60ce834d0036004c03f4525818e076227cc1c11c0d13de27b8ec906a63bc227bc359069e3b52270d1f1107113465af835f06ea0dac76144cb86a20d746e6419d833a132a0adc03902b5133e05c910289970c8c2658dcb1ba60d3c6ec44cb8646132c1ad83671d81132e1918ec906aa3b7a264c49505de49b2261c2cd163e12e222fc323064a0c9c26284c3097e1a4c2928478879306741918ebf06d23b840d08eae833b067419183c887ff3bac0d08eb087a70db481643c98772371c1ab8dc887730d8c1a88dd0833b0dac0ce437d84420b6c873424786460c942558246865b10ec21789628653178c1df42b58daa12847944247816e0f02122c6d50cd507f62178948833b0c8c1b8835f1d7d066e0638dff0382001a0c8c5830b0e07f20bec4d709c217220b7c2d30b3211fc37141638d4e14443728fd2828f0e7c3f740a78b0646ac2e240938cea107202ec27d1ed1015e0c78cee809b13143484043809e06346f9402d88762c22000c001028e13e405380430a7200b430284f7009a33cc5f0804f191e0cb41de8d42809b010c0008539014e051c27c802d0c0a06747a287fb18ea06640268c68805b34ec681802d0a020e740498f9a8003)) (q (ReplayFast.packedGroup 6 0x32aa007c1950006033412482af0db21b5c15b84630da60af4238800f04de1ab403086131e5e15ec26f923903f9018606680030492003c15e82b704de05e492f400f88ea11ac36986d5001e018439086132279018600786d90dae1b4c36a810b000a018403f8141027e1c8c08285590aca4882007c00500c21b6436b800f021601fc2ae8567027e4852085c13f1fc1003e0cc80610db21b5c23586d30daa11c4195800f00223f84085841d1be2158409e872686570014030807f0aba15b42b3872709e604f4909424980020abc23182bd08e21b141f7824f07f200f42e740cd800611d423582b7057a11c406686c5105209d4309826d0332109c2998063018a145a066c003056e0af4066826d0331033606280cc8433061c67740cd88d611c4210832f0199085e30a85c683fb00140fe855d0e6d07f68c583f083331ab441a41958006347a0a3c5df0a75030600081950431029e8fd87a280bf07f46b840278002009c3a68ce4804f070c0e08c768007134c000800319c235b469d8027037e017c61c836703260cdc0278d0280bf0b041578001018e0752013c4d3000634ec6b6854d004d01363088b34804f134c00180270002012667081871a05009e26980031a760004670850900720cac36c86d708c61b4c238804d004e17341cd8c470f6e1ce40ac822f07e200c635e8650804f118c238913680070cac0008027000e34cc2848195009235d40188001000e06540248d7500be180428d8d331a2a0db461880030a7e31ac0608ca880070004003850900721b6436987751ec23d8c3fd854b000635dc28883c90b99017e3008001000e06546998039037e1f043b8878719f607a410b40499a66000400386d30daa18440248c3106da029c0df85cb166a0e6c0f08c470f5a1ea402f40a786da1844000800700721b4c36a83d50f820e6c3b680a70f52078402fc76f19f501260a38001058211d415784630da60662013c32b00020b0423a82af08c61b4c013804900be18440a38199875620720a3c2c1056e051c06081f6828f1b4c36a85011669017e1b2800100be33a40ca80c7028d017e000805f033208660c78cc88333146c1b2860b08c611c40cc804d07e1066600086d70da61af42888651049238bc653405f8a360d9430581950d7d0126195802706ca13ec3058001058211d415784630da608641d581d50b96184402f8199028e146c7bb8c6d0ff6012462b4147800233a40a38c7a80bf31040008c1d032a017a10cc32b004e0d943058a090c2211d4235857e80bf13ec018c7c31eed009e305800119a213f401381c118c633cc02f8c2906e600ac018405f99e6000466884fd00be2f840608c8e80bf33cc68880c1191e0864186805f0c2232a2013c00119a213f40138c2906e600ac0188cf2804f0b0415780010742075430580271a8633cc060854f191d009e16082af0002075430880270a031b4c36a809d014d009e679800119a213f416082b703c207dc1de8d2f1a2a009a1d0c60b0a3a0b0415b8b230c22350c67981f903d22c1a195c4d300020b0423a82af08c6075c1d485011a66334469d8d3f0c16140c0e181950d6e2c8455283a118c60cac0d346b79a7614760268d108a03134c427846308ea0ea400082c1055e075c40285010a3a148435b8cfb073a2c840e18cc88d6f0d9468a8d110d6e35e2402c00105820abc0eb84d319c235b40e1839d164215361b1804d1af51406280846308ea0ea400082c1055e075c303854d06a60d941b6800703fa30c401c81950f821db43b887a9100a21841d18c6b0182216c64b486183fa418c742885b87b233ea2a6c6070a02000442d8007073a2c840e28c570a9a06640638c1c8a9b3e1c2a6485b8c0e140401c81c3211d213e0008d7119ca3624305819506ca362442785211a0d213e00086bf19c91f0e02487fa8e9b071462b44d38db20b0415b86d50e9a134c29983bd0c2607dc2fb44d38a66118c238804d109e013400082c1055e0adc36986d503421f0c0fc81d709a631046c18d751b2e216c1b88609120221b459144d3800221842698cdd19fe30d40218d7e90c300040038cfb1ae2070c0f485ff10c1134e000860309a6308460e8c3d03d2070c430cb0b11ee21b2269c18500020dc44308d0719ca07a4293804f2102134a430c60308ea118c4398df10aca0ea48ea886090e700044808919038607a4664486d8aca37c2430c00119e634fc6148cd11a86010e0e180428e9b1b1c36986d524be184c3a6405180a215ea42dc00119d2070c6cb47c38d8e18543a6c3190e4501ce3e1874d00e5213e7f883f087df000436b82af0da60af41f7918a906b1b5c36a8fba905b0f6c21f83f0903f00140ed81d7010a3d4a316c1b30ffe0c041628fd1004a01942c787fd03ad049e0028301036608847928d5d024e0cd43168023241207da403c2ff22890aae15c82ab0499017e36986d500bd200e002809724591ff6002809f005d1f4e0078fde8f9f1f3c3e98dff073a37da3e9c3a107463b223e7cef31c0e0e7c76b42478cb243ba010c7a12299001600282470042050a194c3071ea90c968f981ed14750c8e2b58616800b0ca44498323000a0f0c05c80a3064a0efc254848f027a213c45288611e1e33b23e6c2f7101a10bc89447b18fca12e22d1c2f90b451d2e13c8f668e93124c63245fd85ea2b6a194c71d0651) (q (ReplayFast.packedGroup 6 0xd360a784f103f61ffc2f288148433481c03e8900826f03040078857240e031403691af029e054410c80e910de0b2c1a6813f026e07dc1d4826f0fee10f408e875f0f4a08147968912875303a429e8653040a24a4491843d23de33d408e434d859603a49038019018a053c00f8151020e04143ff83a904de1a142f6834d08c50ea618283a908c7081445643a985c60b2c1a6c205125a126c3c34219a40e031406391af043221bc139834d0a7a053416584cb087a118c3e083a909ce137c2b9870b02850ea643480ed11a2196c1d447c1829e081442e830703ed132e139814f029a24e41028463125203b40fb83071195086690380c5018e46bc29e814f02a2194c3e087ff04da132c34282e306061f0c10c87f7840a24a210cc2cb087a086418747c38ca614f44a08943116a10f476e8c228f83194c27384f1029a1a2c13387c112621f0c45a47c1829a1f0446589390f8703b423147c1859610f41d444639c8207046f643a98d4620ac3a08f2d229a22c210cd0d50d4503068d7856d240e003c0a7814d018a086406081f7060e491420f8142827304e47eb42198c8e003c20f8143042f44cc06041d1892a06661698bb08183030447b891504262492060c0c111fe083448440c1840a081c49f406185a616641e88086804f10e4459400f8626003a00ec4891059003e0fa801d001e007c00880e709be13c436986511885003e18c801d083e07d436986d509da137c38e85c7001e01248d787c111de23cc47388e90926166456c860b1b11003e27684df0da6171c001801109e2054406686ad0ae209bc06080270332236c46e80611a56173c0074199818e0662060c14d11aa0864666401d818207d436984ed09be00741429207042e031c3e1401d818207d423a82af08c61b4c27684df02a2053400e8319049a085c42881d1075208640138c57120633941d18cd081831fdc06081f48fef0a148d740c190a201260a680c100911f8e21d88b28f87009c42b47c1829a1f020fac7c3062e053c00c815103ea0b123e1c14f02a20c5c1628319029a451c90388508f6f398c0c78e7e8f5b054440845ed85d20bac468441f828204fc432886f083e212a2d8cd4d1105107e164844b0e0e12fc8a68d4d11421e848ef88828353107420f865301d23f120c5c14d031606a4428451190761d042b744d182a2053480644cb89ce13c40a8826d04e60c14344446d8d0a060215dc15f034508f603280690fbd074602083a90141027e17d82d5036608f40e882bb08da11dc19a824d013e13443f1446b9c8a38c40888dc083a3132c11e846b0a2207447084511a2f611ae17d846b1e420b5479981b30a2212ec0b485ec8a23132c04e823d0996074412985110b620bec2e280c3032119166d18bbc8b63132c17d81b305aa33ac2358f3318fa0db40618fc88aaf170c39044cb85aa06cc0ea82fb08d642442898ceb1e66146c2d8423d836611ac16a82fb099608f419a82c489a3019c0fb44cb85f606cc3db43b989a2490c1dc84cb1b8d11ae16a82bd0002093c17d80030db20b0436b86d30daa050423586470e421eb432287b7004e1f0c8aa86170aae05ca3e1c0010dae0db430987c1834a154c46a47b7818607da322c2c10c891eb6160819d0c8b18440fc446b857a0004127847508d61b4c36a864521ee1c823cec4a306763f5a3c3cc79025d1dc68d48c330f411dbe79e83c301d217446ce47638bea3f223a8c42f09691d361f180f908411ce6340867b02e51cde2fa90e503011afe24685b30da6048c255881907ba0e441e28fd70cde343235ec33b24e51ae61ed810c839f431c09741898c561e72079c5ef0bd205ca015c02b0312013c07988008397072c0e782c48c4714c431181728d6b14c42bb85730d6a068a039c52d00e6458235bc81302190c560c68314810b021402080048d1f06cc40d857c8cdf160c29b81728c97126c17b8f11107a33b437980a30ba2313a054c49d015112ce24a87630965189630e86a70d1d016e25483970bd20f12002c00500b517b600287508bbb001466d45cd800a41122d2c005155115fe00291fe8ac300148f4454f800a46222a6c005238d152e00291068a770014312451d800a472228dc0050bd9145e0028cbe8a13001483c4503800a41fa280c005217513f60028c8c89f7001480e40ab800a02aa279c00519f9134e0028d4087df001465e43d5800a340204fc005013d0f2600290f087430014337436d800a177219bc005225d0cb600285a48657001489c42b7800a192a13ac00521c5055e002815684d300147df4249800a3e220b9c00509e5008e002802280af00fc0b9400f991633ba001c003001e015c6908d1680af003c29e8003000206940018057001d065623f84930659042e7b0853e80bf0b3465a8f0480af015c4c7405190921d04796400f832a000c00086d9058211d436b82af08c61b4c0078051019a042c36282750c2a075c0fe8199184a017c1d48d1b049209a41b38d1684d31b4c5728ae7154a18ac0e18d9a849300046688ce506ce0e7456e405f80020b0415781d715822a7c02f83671a7e070c66841fd800a481c7fe4199984a00040c98ccc82171b4c36b800300a203341344051800a000436c86d7055e0af412792390d72042c6f884f300a2068c2bd40518ab20142085c4e70fed033635c918a80c300046668d290466) (ReplayFast.packedGroup 6 0x21b6220865090c320f4788849b10c204ba434c2db032d219607490b490c3436c611485d87b610fc21045e182c21782049c3db0886128c1a2809290b7179c27540bd817a07ea42bc65921a610d476e484f835600fc0d246cb844e444a02bc0570d96143c0a6832f0a660dfc2bb85790cda17323abc53903861d5a004c0090ed920661ee88189097049413a8334906b10bc51d482d8a96305a415c3011f411ade23486b6839700040e542478926091a311c1231ead00de01b833087a70d941e942b1856241ca18ac04f062905460a886229037183c79c40a9887e02a23a6c4a70e991d2e17c874a8b6701042e742c1891a16ca157c2b30581015e2878056833b0abc0ce41f185da07c21d0c3010741140625185008b9b13f42e6453b860a14ea40ac50b213d0046008918089a7142c567423b800208ea160c2c109a520063359035024a0d1c4018f968ff708a41a546bd87b6110435e45ed894645d21f9c3df07e513463da84b48317027472e414f8bda053c0a887fb05ae2d142c7802503160c4c415418b902a0b5c5a2858f004a206c0a7814d03aa131c268880104f21854063818a9003225409e88009037053c0a886d505fe0b12268c2d7050e134240ac89b029e053416b81d5168a163c43282d1098e027443d84810dc620e43cf871d112a0504444813d0e8e212a3fdc5ed0ff62d1416f8101820221ba3fdc8150bda21bc40d87fb10b920ae36991cc903716e40804815902a17b40a7814d10de0b5c40d83fe902b17b40f0814f02a244cc08086d305be2d142c78025058a0c2440a481d86021cc240dc0c303a9201624091d68bdb003c47f801d11aa0854104890911ee44cc1d442b5829e0ad21d4c00f11fe04dc2f689111152053c1d4890d100a0c0415ac1f903ee174415a43a9903a241c24d815110363c4c3c388fd01d219e41d4481d90363532276cc2719d9131e27684df029e05340ea84c71689206e1658856902b217442588a1060202e44348f7303f51fee106888e802705340098187032636d235bc46f0766107234ec3db20f5194619d86b687530c0413b42198ba63672083c27b1ecd040644d82cd020e225408088a105d6086434e88828433086408083db093a228444d843f059a0bac18787a1186604fc42541018752220c328810110d20b9410c889b059a0c3c3d18f1502461b54335887b19361c2c44746518752220c10c84a111360b34425914d0f4610fc1ed8f150e16223c64d887b0ca2114410991d710ae1d162c78f088ca345343d08f1105d21e1c7c580e910d21a1421043a991360b341d48d4d10950ea609f82199136041c44a82cd111211fc10c88831a9a10b442587f10e820c3c173913310b9086644d8107112a222421d8b0911420b340a8821910d204041828685109609dc17480e90e89086644d8107112a22241d4886508762c2445086d508fe1a5c45987a310963c54091821905b6215c87c866b10f50ea621d8b09114211fc3d586511076212c3a081010d2e21a2083c89b0752223c38d88890e0a22843fd8869020e10a421c842f10ea220c408c3db0cf20432083c2eb08fe0b340a7814d182606543f881070b1e1d0425d856f10c91fee249847f059a1a5c5a387a1085210e4217883d10ea220c87783db0fef194c08647c39e2220f4408441f859a45321d4c3a9083e0854083885105b60a2426843a991360b340a68889041a041c42e913310960ba424a8bb110f602741d481d88d7319c435c4107820e215a3a2c4950f0d194623f83bb859a1d143d542179e8610b2083c20f003a2142060c4951f15007610b801d0c52030400784df09e21a54083865104f60eec43786291a0a0ba418787a10f463c4478a885710d2226c7c5845121510eee1dd886e8b1b10ec89543bb9a0a212c09f885710d23cb43d18f151136163444442e1886a197c350421982460862083c7c310960eec06087f704f60b843fd801f00321f0c083800f02861a5427384f102a20ba438b8701061e353434487a112ca257413b883d09363194180891e8fef00740608695001e1fda3fdc01d0c9a1fea408cced22d64432402c8fd11521e6c4884801909621a43cd88a08ff71f0c0078143098a121c008801f01ce0f6c1f947c3801e1f0c43747f78c9a0a2a00ec3bb003a1f0e89987c28fdb02dc55547c390ae081442e41018606054408087ec842f085c44a47c19e2a445200ec84b042e007444a4747892a10ec231c47f096900761dd80c1001e13b426f8151029a050c231827b09061d1c16e926304aa1c5c38080df0b92132c00e89350f3625923a3c3bb1a0a353444185b1890620b2265c4350e8d118e1dd82e1003e0044073800f028622ac2d843bb801e21ba10bc00f10de085c0608289083e003c0a142e185920b2c47d421790ae085c06086fd0512107c141871111120b2c89983bb061e1e8441e885d111e1d244504217801e085c091800f01820a24170841f1112053c0a8814d0ada069c063807d00060b14171889b05960c3c3d18f1518e243e42c783b110f50ea62c78c70869b11847c642198daa0c2c79941378612053c88d40c1a40e003c09b80c100fa24ea060c34d018204dc10c9207235e139c26f814f00fa03142b9894b040a24640fd87ad03ee17944998307129a1e6c45c434d818204dc10c9207235e139c26f807d018a15cc1a682051231)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc3458fd6863b0804445831d0e0a1bfc37c87a3112e22743e08866880b080444580d9110a04f443884b90fe21d04202831d1121101609e840510e10c7637f8f4d113a1a5c435429d8d9e0a7214fc121063e0c84367847f0eaa1f9c231429d86420c7c14cc1211fc9036606c80ef01e203a438f429786420c7c25a829d0fca0a6414b845a842f11fc10b87aa853b0c8418f84d1053a0a7c7f240d98ec2142418e83210922101c3ec87e907fa15344388463113a173445184311826225c23e863f10fa03643888859042622422e6c491063a0c8420387d90fd215344388463113a1bfc20288908a130c741908491080e1f743b581210b9a04bc8be829f0a1211fc45188710ee71c0c44e47618402222a2a7c27d0a9d1c7e426886b095602dc7ba420184020504438464b8ca60c6a2a6c13d10991426190831d0a9910c6451871f11090dde7f385728403142443b82010f6d0c6e24e885c84030ba43b08201093e0ddc18d89530f021c2c38b895b12ae10c43d6894e86370ddc3b085090f8e192c18d895f087e000c3ed464b8e161c5c451889d0c961dca3e3c43d0ec10dde100887d0ec21504174843d06ee1f1c10982150ade107c42c885310ce227404e85c31cc11f1e1c884850a12000c3b087a50e7a1a8c329905f09fa1f1c05447db890a0e4418e843d20be13f46a887c780ce10023c0c429040210fc3c047618ec2225a3e2c64d01b11d86383876111451e062e6894e8ec3080443e87b70ec214243c083768ec304fc10085090ec222fc45d8433118a1e0600187718cd613f405984008ec31d84100850900061dc41668f1310fa21ac33c80a90cd613f41a384008ee31c4c44e47618a1222142198876874b1d843e342018402224438583a48d3b0b243b843a58d3a1c5c1d2469d84022242218c4310d390e9609f88a3113a0e9424d884c874b120442686d10f010dde2e68884863704fc2e688c6840314243db866f074a10a4225843f06360c742e6894712c20f343cd8541126e0ddc3e28f11107a33b48be910d1846443c05180e90ba2194c1008920874b1edc1cd83a48b9b12642e68f7f24e919be4518405841a084c42f90e910b10e961d2887d113a142443b83cd0e021c4c45188970a82127c18d831d080a10f41ed837718661f121d2c66f059a142418d831f10ee21f464d8597079a0e923dbc13f1099142609f850910991c7e175869c8dd70a54781469d86420c7424b865921a2434a2a6c54d0fae101a319c6290dc6163c64f45098a121c0431988a28d1f170c78446338a121c4c2248633080b22143688405112d18ce24d82f70b5316a405181310c661da4329884720ba0cec31bd0751fc5142644e868f0a12126c45145098f6e1c7c18686370a12225a202c31d086a10143754509889214246d180e9110a127434e47b78d1e21c445182cd089212fc6a688850f5b0f6c61987728f0f01f48dd478182420c8418f845b0ee71e8420f476f859a1ce617487868a131b3c090917d1b3a368c3b285d10a9a1a2c240850910f91c3e031801c8dd70484190831f093210d43aa87d70b991a3e38584490e1e126437582e9059a2244442830f0f460f6c78a868f19360e4443e46eb8dd618da387c6eb0c6e128422482e9059a35343c3888501d203b4802868510d51afe338810c8d6344ec43e468f9fc61bdc086468b86762212337c48110f918de438870f114516a619d876e880b10143ed85a88b9b0c8418e80ef080d169616a8fb284bb046c75286a0805709740154579895239f20d6c1610aca06b227bc4f70f6d158631e801e8abb14cc1e144ed9e2220f4276454f84421ac22a6c31f06421d52202c45308a21964202454b8b56007a29dc56b071914a603387e08a3b121c0c144bb8aba057425d84d30f0206dc31b801e8a370c242be4517816a07ea284c49f1ce905ee0f3805502f50566119877302b1140e29886ad0ae5003e007884a8a03003c41644fd801e2002042c00f010913ee00786be89e3003c33740f3801e03ca273c00f0e71049e007812689bf003c40f44c7801e200a002c00f00090fbe00785cc8793003c2d243a9801e15821d0c00f0a9d0e06007854c86ff003c2a5436d801e14ea19bc00f0a390cb6007851a8657003c28b4311801e142215bc00f0a050ad6007850084eb003c27e4249801e13ea055c00f0155080e00783ee83eb003c1e44173801e0e820abc00f06d9053e0078336829b003c1964137801e0caa080c00f056d016600782748093003c0ab4023801e092200fc00f02e5007600780228033016481b40138b1e35ba007c019001e012442881f500260c0409b913312860ad445a4019801e012400e8185051e004c38881008027053c007804900320072007c01d029a154c0098613001e053c00cc851042224fa007c01d029a154c00986130032003c38a82d7098d004e101801d03f603140094019862200740a685530a7a061427384df0032007c2ba85790406185430981370f5a455434782e305f60c1c08283a90026083c1bf83810846215a188c01d029a154c0c284e709be13c435685750c26080c09b915506021a2a101c14f03ea06fc00741f590a2080a024c01d030a139c00782d703ea2d14294804883eb0c440fa4851803a083c0a74203803a2454101814e803b214400e81bf029d21be3388cc090af250c4a088571279) (ReplayFast.packedGroup 6 0x26ec37f800d13f6081c4d2400d86161bf447380b704ce2aac40780e911fa0a2c0068873097205dc5bd91fd157d21ce214832110e505de3f2878913c22634176817691fb02dc473830b101e039447dc8e7061602dc407816711f5003603c800c91f70b7c0ea81d905721b9412a4631887618c247bc20d14621a5c4f548f393921a5c4dc48e585ce15bc4ef8209133a39840ae8099012a208447248f1841a2852477c9c50426267a476c9b90fde26da475cc0f13fd23a64ff89fd222a273a473c30b01320254472c0c30545238e4fd85fd1401236e46d8a0091c30cec3fd48dd867602dc808838291b727844fe88d58876117e249845e91a32cec2cb8b3c8027004c8e048cfa2de15d2278cfcb09e123362e88db29197028c07487428117022c00346218ba6188236cc6d9229d0aee25281ab0e120aea2c4c33b206a162242fc01f09fe217a464cea31c3d162619d84a31b661b2c4098588805714ac01548c7887210ec5ae48c584d207520dbc1b71a9112ce811841d01d210a425948c39f162d32460c4a50dee109a45fcf8b174901960328f588aaf16ec2ab423b8476075245dc6d3117522f6342874a9177122c82f44e58ca6174427248b9947a0304557480fa05603e41518399101d22de285919488bb117480b4225844a13fa45ac4a51d05229619d9035053a2292458d115133508a6114867f0d0e0fba114d02304e20d1411448ad915a271a457ca67222a2a6215dcfe710f9003600682bb1fc122b64e487ab136d17de1f085f685770aec151429d89461b2c1e183c11026109c14e86870b11229625183c31026404c213422984520fba365c33b0fbd077e07d86ca81bb07640ed815d02c20ae413481df01b92056693887c8ff7128c1e183c120ea0e5c45245f78cfe1fea2c1c8150b06171438185f690fb06ac43e81a2915306ac0d1850f1e5d229629a8fbc91470dac62948a1a336076a44fc5830569227626b902e8eef04943bb489b8b0a320a2c4c5890bed19be074866e9133076c28981d4912f1b5c2d7447588ea3f8c001489588fe11f45b241df87c2077c6be801e91270b444ff437586ea0da46e4450987b6110c80f431187861f7c02d85ef06220f2428484fe8fbb0a243ee4891867638fa447c0e31e9d2236327913a91170f6c20e80692009222621d8bfa910f12341e446ab8dfa0f6c38886aa910b110c441c3db091618fc1f8487f88fe27fa43ec50f0ae51ac620986b090f7159430b4879888621d243bc2cd147121d619d856b070521c6788883d19da382c886432185be122c1ed84a30cf61a0437b84ff064221c2439c48b07b6128c20e83f1068a192431c802301e60c82438c02303051aae39386ab09160fc2435c3b3081d219e09290cc90bf06dc0ed485d9b82063474344df8572137a42cc1db03b20114134477d892a1df214ec4a50539215e08180fb0039170611082768b5f17042d7801e86c3447c1e983611d7d176e17a85da90a7075415c8cf90555203e07f814f04d2023a405c1151d6507760db81dc86970f841a5425f8882116a0bbc21d02ee097a3bcc15d1e5607643728bac8d3336643f24669804649922ecc39700450ade1c8861f056d160616489d48a4711f450844ff8b7e16b400f425b8506190464a414988fa17f206cc83d09fe498437986990c32148c2c085d91016203c06c87790292230c12d866890a3287c0b789aa909b3c543ca484b88fe12dc7a190f8905b288491a8a24902f165c2cc8b248c5f18bc40b84d48daf1b5c7b548198dae206206cc0d920ad135606c84d48e5f0364397481f9f16279a401cef11de60dde28583768a77113429d48018ba247023eec56d1ed11e563ca8a208fb70b445d846338c661b823cac7ab13a91d3e13f854901463552396c47f0e9e1d1a0f1c7650ece1cb43ca81e284c7098c7c547c788fe06540098a3a8e771cec3d547c1850e027a3dbc5ff14891eb62b587e08f0341241f7425b85ee1b440908f11107a096c3cb4773844209ec59b4051859a014477e476b8eca2104611917d0ca603a42d147618912131c73d46b18d6233023aac0e921291c7e1ef90ae8d630ef4133468b8d0a168a27ec42909f919be33c85a28c6f191c89f45cd83720dfa2a6c3db23b5144636987708a130f8469e4321872e16b43e8431f816e099a14bc4a9052d080641e845a81b3080406c888a8547129c0a7813a835314448eb408587b61e741c88f4f010a3e3206cc0d9085210e421d842f10ee225c44283db03521afc45141a989261b4406c842f110a0f6c21d8897087221dc2148321063e128c19d810d219e194c33c80e910d60bc422d884110861e5478d88670c8e1ac423e8755054606a227ed1271905116e19d86f30de21744329863684930c2c12444319f061a5a202c785084d0a76342829d1d050c7622086b6853f12941ed830b029e330409d83bd084d0a761d98426852f1bec2f1872a81b30804445829708fe2274369847d10fa03643b88884853302e427e42978402222c14e84930da20c8418f8297053204f443842978402222c14e8493052d0a6614c884c853b228c14f88710ee6228c14f8871080a0804445831d109a125414e44058402222c23f8772853f080444588a3063a21343378891053e1bfc44e429f892a0a7a18ec0d9110a1294100888b027a21c4202831d11220f3c1e8887d10ee)) (q (ReplayFast.packedGroup 6 0x216220808489770a2425d402187360082278d00f09e121d62da8d5890db16d443d46b1882a1ac22d2c2db21d5141617c85a4820f0c0408340378a0a00da02bc19f00ad049e16d8126801b008400686b91002111c4414801895e20040a1484985be16e40c148018042285c18e802100b602dc37f88e3155626fc50d89e5040a3bbc4d4884924961d042b789d280b70034010805b0d73280c1e88a148ce32f741e88bf280b7016c80a466985ce0ba452d405b8cd2224a010c00d063a016c35c86710f4a20044368443079621d42a68f23004121d61e5897490db1c1443a480180b6003435c87110f4919c635c805b001a0c7443687110e0a21d41e580b7092619c4791880090eb0f2c507486d8d7200343d2c3cf0796282235cc05b001a0c7422388c90d7221d43d2844708fa0f3c2c480a3110a21b424a81310eca3c443b48f150f42211c2b7845b16ee302c10282090d2e1eca436c447152a2a4c249845b059a3822328c0b70b1336cc2c485350ca11e9617382eb05d2298a02dc05b2029023604681bc80b700341e5831d00b61e9421880b70cd22aac78e8a0b07963c8c23e88e70926283a3d2c05b001a0f2c3d286ff016e2aac505847d0876283c89589e28f4b016c334c44111b9016e257872b001a0f3c1e58a0900b602dc5558db31f0221b202dc00d079e0c7405b8aab0622016c517431185ca27aa02dc43b067602dc6d9831104ce03a42f7805b09460f0418787a50ebe046c06f84410cd10c4616582c90dee26bc18889d891ff03a435e48f188fe23c247ec47f11ed004e00981a891f70ba447348f7859a134247ac08f003923ce1668a1891e30b34473c43b09a1238e17382eb16cd13f624a88410eca1f9c611910d22fa33b425a86530ba203a405184fc863b27d4006831d079627ca18ec4af063a050a35cc4470d710c7618e88c9888e21e4464431d93ea12bc18e81428deb0bdc37a431d863a12bc006889508621c9244ac3cf13f50c7618e90148deb0cec2518f11107a04c409780a301d236cc40985d10dea109a2edd14b1476028c466431d93ea0c74388800d112a0f2c23e80b71556238c05b8aab112a11f46d985d11402176c4fe88e5887628ea471cbc3178e16345cd431d912a003418e90148d6f03a4051829c863b129c35b8bc907a22efc05b833b0b1236cc1e0853506391ade25383cb079e11f45e08bd9016e0cec55585891b660f045cf85350d6e10a4223912b17ad232605b88e0912b225480a48a58486452c07480a31149225637f800d112a2f241e58893178122561e883cf177e224e05b844111c1203e2cb91d68f9711f44df47b5859626a23d9ca39133a26d44f889df1e0a0574144822105b64152155c99d136a096c4f8425d855618a406f825c856b09d415a429d867640d414e46bf814607b42614321859a1ed2006c00d202907ae22181499c3e079c74c400d83d602dc5558149001a225419088f30f96272a190c0b7139210c455589bf059a23cc3d989c4829307ac19086bf101e02dc23f88fb0291203e44986bf864202dc55581eb001a10c435f820d101e1e9c3cf84b9085210e44708a08901f081434b8b108d7f34141738431016e0c3c3d3879f097210a421c88e1141910c618580b70d7d0c860f582e7016e003490e832111920b34318843111f628dc43c830f0f4e1e7c25c8439141d10c690e80b7155610c44078493096e1fc43a088f6901f08345dc86970f4e1e7c25c8439101e2f9a218c2e7059a18c447184930bfa12dc2188bb691c72fec604859718e123261908893801a48740f580b7119219c42e88892919312bc3924893948a28e2437c20d1461203e04985888d83026455681d88ce3110c04983db19061ee41cb83a187420fc2261ce2503ce3a7a190c00d03d60b9c05b8aab0616239c407889306421c1433883db08861b04086820d098615bc4378a0889872e1c5bf84390985224e05b8aab06421c1433883db0886043447b8a0d10df1e9c21c91f0864302dc19046c1888644c20f5c1eb13751afe2f190e50af107ae43786bf016e23940068bcd088621e450082f50d8217440f588c890df1afc0068bcd11c51afe472800d0e0a27d443785cb07b6110c35f89ff13f6081c2cb88f5163121be05b886f0616239c40785d10e0a0f6c22186bf13fe27ec44981eb0971224e2cb87e70fd63c5439f8c9b0c1a224c105853d139e263403c8cf091cb003405b8aab11ca2f3446d48e5816e0034190c4af0616099c14b84170e56178c46e8bde801b22140068321016e2aac4e589c7087626fc83489b88d5726a41098a14829308144da400d801a12bc22186aa801b02dc555800d0642052447282051361239621d8205136a26a44d1847d08bd052605b8aab064200340a485b911ca28dc50b847d11f52396173843b0c62082425c82c90fca1fc441e874111e23bbc47248f1955627344c58e6102ba208404c8095054505264788a37145e052450b48f1887623c4106847d146644ac4f548fb948a21ce0f481ed1c190c8619086ff001a23bc37e80b71556099c07489c711a610ec3f487f10ebe1d0408d88ed01be23ea190c00d0dfe0c84435c205041a26ba190c0b715561bf43698123091622ec1908cc10d6e21ac188828b1d0e079c709400d9376003405b8aab10e61c444fa847d11c521ce4fa847d11b505de2578728801b) (ReplayFast.packedGroup 6 0x3406e870d08fa04f40b088c717d6124c25b87e5086e0bd418c886082c30aec006813d01ba1c34029816107ce08a425c87e71e2a04f4386847d130243e44b588af027a09c416b842b05ea194c18c87c70c2a032c45043e7857612e43f3800d01ba1c34029847d243203a434883e7146e28e478a911513bd0f9e25c82f3063221843f24161857612e43f38f15001a04f406e870d00a611f413f816107ce260487c896b05ae22bc21582f51476194c139810301f6016406581db0c2a21cc06281aa87cf04f43868229930606b623e842b0ca61d2a0b0c00d00a6037415d847d243203a425c827f0fce0be438683e7094611ac11481ad02c216d4292446b9e2a28e487c89b487cf0aec10fc21f09710aee006813d01ba1c340068319139625b425c87e71e2a1f9400682f900a611f46cc822111590a3623e81ed916626e208cc88313050376029847d001a12bc39080dd085207b42bd920f051a0464074813d0575046625290050dee0462146c4a50d0a222c18c808b212621720f6c00d027a03741ed88c7085212bc0298721094a11f400681ed0dee1084074828d057710ec21c8a7709922e8a146c4af0e421294214800d118e07b437b888b07b6108407d827f05fe0aec0658079003a031c87a41ed8e420bfc18c82bb03bf0314082c87309850376006813d020a03742bd83db09721f9c78a84af00a61c8423e800d051a0c640ef83e70a89077e14681df095e1c8437b857b07b612940f683e78116217401f8ff500fe0d1c46041ed87b6000c23e8969243212cc074834707660ef4802925103da031c03f9031005e00fc90f41ed8192016423e921901d2000c459846b03da2b142a883e883bf15ec25c87e51e2211f440088b903be3ad2146c4af0e421bdc25c87e71e2a0bfc45e831d063211f413980cb04de03a408180fb055248642eb896900b2075442e919903b5041625780530e42037445a857b09721f9c78a847d07ce151414681048a8b26644588a3f11662af21f3c3e7095e014c390800d05fe129437d83db223a07a420984171e162a841df925109ce0e6432786e70039150e32780e522bd0f9e25780530e42003406e88b50af612e43f28f11023222e20efc5450a862d7208cc319020b154c6e2803f223a01fa06ec00d027a00341ed84b90fce3c5425780530e42129423e8105063a04642d286f701ba12cc2eb8981071e18a418c82ff07ce0f6c46084a50fbe0f041cc81df1fc2173c1fc438f8dc209c6168896e83bf040c07d80590292007206ec00d063212bc0298721001a12e43f38f15020a0c7400181190b4a17bc36683bd068e0ecc37b82ff094a0c5c40a80c700f200bc1f481df0b0603742eb847d05e6452c25c87eb0e7e22cc4f58207071e269c46e8b1283bf09c40ef82b911e9169617f84a50df6104c1e1831907cf031415d411987b604620a4c0790191041600683db095e014c39082ff094a000c16a8285020a172c2f485ef07ce230430d8075018a01e481a83c1073200742bf91eb0379041608283db095e014c3908119894a07a437b841d077a0522082c00d095e014c39082ff050a0b541ed84b90fd21d7c2528003020a172c2f485ef07ce2304074861b00da01d40628079023240d41e080df073200742bf85a503790f9e14282d507660d1c366925110fa031c03c802f003a0fa41f38d6b21e9172e17f8285094a1bec209900905750416006828505aa0f6c25780530e420bfc252847d0c021bdc44584210b96057478388bd0209172e2e5861b018e1f3a30dc28505fe0aea300c4a5116a3bd440085ff0c02200a2ebc97d040e25aa2c4c5970b36294a0f6c4b90fd61cfc23e82f31166452c4f581ed071f165c2cd8b14863b11f44564053801a1c6400687150b120c7423e800d00a60e9c09e838e874f0f2c1e7843b17c90e3e5f58429092612dc3f2854d118e17f4111c43914e9014e2c487a508fa1afc006813d00a627144be8493096a087e27687e480a704f416c805311050346127858f004a072a029c47d0bfa124c25a87e51e221b441fe8121064e24bc111917d19da0d1402980a3074e0e3c10f80d11fc90e9e2e88c82843f122c23e84b50fce1e441c783971fca008c30d8183043e163c3ad85d7074d1afe18e89cb0d7e28ca259c2f309651afe006831d0b1221ec09e847d0d7e260c179914b119228dc2a08a0e8d7f04f423e898305e61afc8a548dd8a8207b60f6860c91933f2c79781e71d3521ee1e583cf17cd21967518e0e83d33bd40f48e988e873f2c79745898b121c540064589801a1c642c44223892612dc3f28f110946088c497917d08de21922c4c31d001a04f43a1887b079e232421488dd0b1121ee249813d08fa12dc3f286f510f5237605188dd05ea0bdc52f48dd8852124c22d884708761da46768a9091930f3c249813d08fa12d43f2883d0dea297c12fc2f504bd224e09e888388fa21ee4be85fd12d91d0e006813d063a11f43a183cf18122a545bb843b10f51d0e006813d063a0cec251847d1396220c21487fb219e028c07487431305220e23e898310f70bcc452480194be22cc5a5431d8e06003202dc4392475008653e83d114e5003602d887b10f20c74010880111c60034479921d061e1e9c3cf8a03143610e4609487b801a0c7401088011432286c0168a169003016c25784310285003600687111001))) (q (q (ReplayFast.packedGroup 6 0x36035800d000a1c240b0898312fa124c1e78bb115b209c43e0896a82c31c2424a816103a23c447c581df05020ebc51981991369077e4f58199134507463f28831185e43e44d74161892a1c2417d81b30f8204cc51987db13bd04ce24a847d1b0e1f9461784b50872058208cc2811b3101ae42d8004801b00140358119026610ec87481d112fa25ac1e7800c83a310ec17d847d0e8e22cc3f38f1521f244544d189a1116a088413c90fe826743a4517897f03a226c208cc4af0db61c84035c70d000a01ac08c80b90bce36cc099898312d625d424983cb109504ce21d847d0e8e22cc3f287e71e2a43e488a89b51346268413c83ae825f09e404f406b800a046451b897f13620bdc035411985f606cc88d40af89460cec7f18db3154211bc0518133080902362cd90aa80cb03b40e74053891622ec36c808c801b13840b7400580a626fc029822b000a003402dca1b0e064872002c00500a6003409e8976800b003400287090456014c50d4005801a014c0ef822b04460bcc24a813d0946046421488890876016c36a82ff06760f6c38186bd083a2fe407486530d0a19ec340812f1fc22eac3b282631e2a2e340b78b2b04be02bc0598065000a003c2ee864f01d5097e251833b07b6107433d8db30d9603cc32783f0823322cc08c800d00a608ac50d87031431046624a84b50fce4864029825f13ca3c5488a80e90456014c0068a1b0d0a046212fc053142d088e24a8bf70e122fcc21d84b5116648643f38ba901d23c54381868504462fd2115c00d027a014c4bb81df00a628543a488470f3e08ac0f584b884570f440f442238b4644545c5421f8ba623920efc053137e0034386805303be286a100c7152439077e0ef800d00a61c6450c41df801a014c38e81de83d710e40f4d1211405077e09e897708fe13f478a82f5142e10ec3cd91151fde090c32980e913ca04662d189d280d7124c23e82d321f216844188f15032a20f427e842908b610da029c06b079e014c4e28053001a087c006805300d61c7411183cb08fa0bdc4e381df1379014e03583cf001a014c08c87091466014c035800d027a0f3c4be83cf079605868908a088233014c035800d027a0f3c4be82f30f4a0f3c08c843b145d046623e88a480a70034029806b02321c740064119879611f40b081190e1a28e208cc13d0231077e21d85da8233077c08c912108762fa20efc98105ea176c506416182c204f40f4843b03bd07a60ef870d13061c3423e8495243212d407487e71e2a4454114869113bd077e3868a3682c3058409e843b12fe0f2c0d6d121141505861e5813d08fa124c25a87e71e2a1f9441e81611dde44540ef8971035a25ba0efc493096a1f9478882f5147617442158653243233b407480a31b66278c2d189d082c3282c37a897e823310ec54b410d9362117c4d1406b80d60584111800c80d70034086870902c201ac09e844708fa046425b8493130504663f2883d1306124c17a845a821b0584006810d027a10ec4bf410d82c2077c035800d02320f6c220810d0dee07a208cc13d0231065e4c08271193625f20b0c06b032e058423e8495096e1f9478881eb088e20420cbc16108fa125425b87e51e22077c0358197051a10a423e82010d0a0cec47088cb0845080623e8495096e1f9478882bb19da1adc8be419782c211f424a84b70fca3c440cb849503d73e2c4dc419782c211f424a84b70fce3c540ef806b00a600340f584a5116a0cec10080e9020603ec89180a3206a0f041cc801d00f6032418b80590b16065c18e42018d0a168c18e41eb895e1c820b0c16100d5077e0358053001a077c0f5822283bf003438e800d00a601ac0f5847d03be080409e870d08762a62100c42909260bd425b82010fc9077e006805300d607ac0ef806b092612e43f2883d04bd07ae38e81eb02c208ac38682bb88762de2115c1eb02c211f424a84b70fca3c44115828d892a10ec461422b8fca20f461186531e2245f407485a3057507ae38e816103d6087e38689ca83d70584146847d092a12dc3f2883d1846194c788917d01d205843f385a3043d058623e8495096e1f9478882f311fe04ba035c06b001a0584111406b801a01ac0b0870913960584115847d092a12dc3f28f1103d508ae23e8495096e1f9441e8c230ca63c448be80e9001a014c03581610e3a168c24a89c513921f6c4db4223827a25b20f5cf4113710586006806b0e1211f40f5871d02c208ac2fe813d04450586214847d092a0bcc25b87e51e2204bc07481610946401433c8495087222fa0b0c495096e05843f2422b827a10e453c41eb801a01ac0f5822b001a07ac1c7889284571c24115438f801a1c74035422b827a260a0f5c47d05e61df405181eb00d5087e78a831c81bb260487c896a80d7037423e800d0e1a01ac5f58493096e1f9410f813d086d087e5f5816188521532035c161001a0374386821f00d608ac09e8a62845711f409e8a5708be2982035c00d00a603740b0806b043e077e09e870d130501ae10f847d05ea28ec2e8822b03be01aa115c22b069704f44c0422b88fa0bd451d85d10856194c25c87e71e2a43e409e831706320e3c138896b0c5206543e3911d0b1e0f9c436855907de08ac1a584df02090f9e2a28105018a217210fc21f05190aee3f38f151159087e386821f08fa08a645989f082c3) (ReplayFast.packedGroup 6 0x288410487dd13250ac61758493087623c48958bae80bb11f414687a10f4e20f43cf92611826194c21484390876288402e8a04851b0bac187813b859a288a046c06b000a023409d828d05620b8a1d3c47d04510b8e23e842f0c0a196433382eb147617441718653139a27641e785fd042a26dc267898885c711f45cc8b81079e17f41098b4123862c3a158c47d085e181432c871113b50a364ea813b85d6124c23e82c9237213443d3842f0f3e30bc50f871108fa124c16482eb09a210bc1468a20811b01ac002808d08fa10bc60987f10e8246e44ee847d085e304c3f8874123721f9c78a86050cca198432c82cd032a1b842ca859d10c618ba046c13b056211f42c0828d144204ec1e5849313aa0bac8e08a23140a174404681a884530bac3dd413b892611f425b87f10e8246e44ea412d8c82153a08cc66721d9040e21791a480d701ac0818a0108fa001409e8a8d144a10bc25a87e51e2228cc4c1877f00b6318411482e30526272c0518bb114720b6438a882b136a08444ce827f025a20740fd87bd03763ee426d85c922f1040e035847d000a12bc2498103028627dc21784b50fca20f460f89e108fa124c21784b50fca20f44fd83cf0bfa26ec05a83a7027627f440e81b90a02046414184cf00f21ab40d543a7879e11f42fe882b1375040e249847d027a0e9c21784b50fca20f412f847d092605844be83cf0bfa25b405c882b12d6212c4c081030e2a25fa1d3c13d092611f450f8979079e30bc2fe87e50f862702188c47d13ce03b426482b1879e287a0f5c0b300ee0322035c85b00d504ee15887ae80d711f4002806b03d604f45e98a0113ee26ec21782f5085612d451d86670fce17444f08f15060612ac05b83c502760f0c1cc80f701fa0dfc3d68711140227fc87c89a500b21f1c06482c705a200f401f8853139d07ae23e871d03d5097e0b08c1f12e107ae50089f712e6058617b877e80d711f4002806b04be10ec0f5813d140205844fb41eb84be07ac21d8a8d096a1f9441e83111b463e9c4b643118e3227da12fc25f06f501ae23e800500d60e9c12f843b06220c8a1d3ca8d06f610ec25a87e5107a0e9c1148982874f44ac4dc8fa713cd0dee4e38a2100b625fa188c493225612d43f2883d06223e9c09e8b42862304f45ce416182c226ea035c47d000a01ac1888323827a2802188c49304be10ec25a87e5107a04f44fb8fa71375097e09e89fc80d711f4002806b03d728944e5805b130501ae035897912da07a64bf843502c31964215406b85ee1dfc5118a2113ee27043a3843b085648643f3865301d23c542d1879480b70bcc3bf402185d60ba4541400d85d23362002c00d000a01ac02d80b500420c1c7d086aa821b1b4c18081b305be049c3bb80e68043003401089f4811b163c191405d8ad60172039c2cb2351016e80a8021827a0034010805b0e12286a02dc00d12ee0014006806b004202e4100805b011a04341e881610ba201cc35c41619b3a0c9c07480ed085245b45d0410d811a080424984b70fca3c447c589e4811b08042498281075e1f940f584b480b701ac0068a148043001405c808d00d6003402d8a7d150617d4381876300e62a04526802104bd016e006808d000a01ac086843b001a016c459800513ca11b450d410d81722fec53f85f50ec61254039867117f62fcc7a38ad916550236002800d011a25dc035800d142a0f4400681e8811b25dc50b843b02c212e2006c08d001a001405a8736811b003400280b5155601ac08683a7071e0dec1e78311110a0f3c4d7808d18e228c21bdc005001a01ac1d3838f021a02d455583c1110a0dec1098a3286f7234458b837b16790f0623e82b114890e9e035800d027a2254006813d14020014006813d016a2aac23e89e109ba0ac62e88516821b01ac0068005016a04f455582b1074e04341e78a3308fa26bc165828d145d0e9e002800d071f0c1c15dc0b51f410ac623e88db079e2e7c5eb858d17b109ce03e80c8821b11f408682cb056209cc51b42b1859611f42498826821b26d44d8843b02190a3624982eb11cd09ce318826f85ca27c212fc16f10721e7c12f84b8825b09cc13780e9025a0ac2138c3011f65097e0cc8436801b003480a422b934643e44f7412784fa049a0e8c2cd130106662fa807282670f3c4694119934a263410889fa80e702e46d9400d80e60034002806b03a21c240cc82fb02660ae438a8495146230bc3f28f1102323e2c4f741d18e2a26020ccc715147101ce0068005033201cc4be897f1302040c3818982820710ec1e7847d0926235425889710fca20f405c882b12d608444b4827f0ffe07ec27280ca80e70664006800508fa0744138825f092a0a3438189b5146628dc617843b0fd21d7c39e8211133a09fc40e82b9037206ec06580731fa21a1c4ef810301f608aa039c3fd0572032c7e8865301d2106c20b86a3023604747588e890a820384039428d892a0bec51c89b3146230bc3f282111e221d3c4cd427188fa00140ef825f84be09c421d8703045109c623e8a2f13da0f3c2fd425f93de1f8c51a41d1833200140b081d08457004400e42239aba11942c78ccf21ae01620efc0b91055074624a847d096a12dc89083a6833300340cc81ad8e3226020ccc70d001a066438c8a388333125423e8199096a10e421d81ac833300140b0c7c30fc9)) (q (ReplayFast.packedGroup 6 0x4054256830b05b611f412f826f092212d43f4875f02660574146811d023601b406f8cf11fce05440db8101044a42ca0a8c30b095a3f9c660862522ce337c0a88254851b03a418f413388fa124425a87e90e7a1d7c3f28789051e0a34078813315622b5c1768d4505c23c0c06f8629192104ce08e811b00da037c099428d973e2d0c1058ac284df47b4256830b05b62d4c5e78bd1079e234c10587e915a61d7c0ae80b704ce03a408d811d01be01b4678864d22f63f9c112c22504a9097e124825b895e1caa124c6f900b907b67c281a2826737147f388ce81e704f402e90e9026606fc079897101e2001408483191c8a0f3c4be41bf8e1a0172099c13d00ba0014386831112f10236039805d000a023423e89f7026610bc0d9830913c222cc87d8972826711f44fb8491085e12d43f38f15037e097c37e81bf08fa124421784b513c203c43f4873d0ebe1f943c4828b023a01b40998b83170a2cfc32f820b23de359c55f413381e204cc32f89fc837f11f4248842f096a1f9c78a8705037d04ce78d82ed13750236099807300ba1c0c002805d011a1c34079813d032f11f42178491096a1f9c78a819681e711f4217805b03d902363868311027a25e2039c05d0daa12bc0398221011a04bc3118142811b0234039800501e627da05dc221060a09ec05d419d84421934124825481e70174079864d04b645ea079c6f905b61b54257819d195a059c0da82210492093412a90330c7a193c079419d88fa0672124c0e501c60dfc12441678daa0b6c65681b5060a08840918d7d02d2059c101837f0b8102ee62e81010d063d9a046c073011a11f42178491096a1f9c78a827904420174381870d027a09744b6897d1302165c10586dd017625a212ec47d09221dfc02d8293024f27245d889c4811b01cc13c805d000a1c24386813d04ba023424a812684bb11f400289c1144210ec12e921912f109760028a210876017418280e9212a194c4e087e90e7a088423e837b143e1a84105862918ba264a039c073026743a402e407380ba0014039813308fa124421784b50fce3c54039813d04ba1bf4382825f939e27ec8d889fe84bb01cc217847d092212d43f38f15027a23a423e8491085e12d43f4873d13fa097431486490c721a84329833684bb0b7c245818304b716fc2d68381208e0db20dfc6ff11d104ce09e89f680e711f4039819d0e1204ca0cec97300b626ea099c13308fa124421784b50fce3c543868703032d04ce23e8491085e12d402d87e71e2a1c0c18e407380e6023424a8a710e1a1c24093ca8702662a22046c47d096a30bc04687090e0a2f3a046d1ed0e1a406a039c7e71e2a27dc3848703144611f43ca406b885e134202ec00500d6017423e8073144a124421784b5136a08144e587e51e2249d44c1821322d228ca039c47d011a01cc5128491085e12d43f28f1124ea049c4c1838f1395049e248842f096a1f943c482e70412049c14a89f1133a3c0c1068a37080628ca093c4b50fe21d043494073944a1244217826f00e5023623e808d04422894248842f096a1f947889275024e067436989830c46272a0cec47d092210bc25a87e51e2249d409387e71e2a08844c189cb1472188c16686e30b1e0672093c4b50fd21cf43af822105b609640df8209024e1b4c4c1899d05560c0c656815d04f6317412e8a36824f12d410482e70fce3c5411781bf14721ecc4788a36811b2894046847d092210bc25a89cb0fca3c4493a91bd1305023623e82e7144a12442178073896a1fc43a0856f13bd0176035812700ba023423e842f18261fc43a086050cce096c03989a284b711f421786050ca60a3412d8205042627141078107132d096e110847d085e181432981610562096c36982dd04be190413e917f12d6267c64385cd19590ac623e842f18261f9441e8749135d0a3623e842f18261f9c78a86050cb2194c146820521f2083c15887111332041c4e342b19392041c4cd428d84b61c4412fc47d085e181432c89b084b710bc68283a6824f01740358005024e0bac24987a1107a1bcc2e880d909d62702093c073135504361098a1e81b308144d5405d811a01ac002805d01b2043423e842f0c0a199c60987e5107a0bac51d85d1024e26e40d9832904bd049e23e842f0c0a199c609924b0fca20f43a489ea821b492c249847d143e0f3c6178a450bfa1f942e889c11e220fdc40f897881b30174046806b000a492c23e80d9085e304c3f2883d0c0a196411086d305b60c34093828d0e9205dc320825b04fa04b48bf810d130d0a36186817704b6265a093c209042a27140938a2e81b3492c23e82b108760364146899304421b4c16d827b0c5a096c5b640d98442124c10480d9108e1e7c6178af50c9a1d62158c2eb182628ec3f285d1107a03648e189c0851b085450f40d98e92287a02ec4af00d60c34393808d00d6001402e80d908fa10bc302866705d6124c47b89ee81b311f402e842f0c0a19640b0847d18261fc43a082eb1476174406c82eb061e0b344e483f71301036623e86050ca6082406c8a3504fa100c52383031ecd0366175880880bb11f402e82b1051a1e843d187a70f3e304c1758493107a1bcc2e885f901b213ac5b740d985d6124c41e86f30ba23c541668c71240a03641fb89c0856311f414687a10f4e20f43cf9261182610a4329847d0562) (q (ReplayFast.packedGroup 6 0x28540b7820d13523c944df418d802202fc002812d142227d490e80730fca3c4493a8977143212443828a1711e20b9c04689be82a3286490e80730fce3c54902862923ae163c3f28f1124ea25dc3f8874113a605442b78a1705ce19cc38289bf1982411c50a832b02de08544d489910bc20a0c880412d827a48740028011017e284403987e71e2a06340968a1912ee05bc02d89a9025e26fa0c6c0050022284405f801102a21c2450b412d8e1a285208cc13d14f502fe0088a1b017e00440028a1113ca0366217849305e2199c08c84531fdd02fe05d819d017e0364369810d002204b40918303031a10bc2498011036e11ec4fa8a1513a618fc8dc82c90f4e08348e0879f0f96174425c80b50d72410422683f0836f01cc3f8874113ea46e44e9412d885e124c0db812d01be25dc07782f7039d06de4bb89f50e6a274a0cec0bf021a05da0c6c2dd044232b413e917b0c9a161c12781cb1eb50376245864d230502fe09e8011017602fc10080dc81b348740028011021a284403987e7085e036450c8f15142a06344fa40d9827a03620c6c2eb23ae17fc51d418985de197c46b4119983e03c408c416788761cea086c011000a04340b38523243a286c175818924961c443da8a171c12091a0c4c9d30d5206220b3c10d002200140b38a11143610bc302865903131c4450b416791e6284450d8491085e0bac268410d8022043409e89f482a3286410b89d2821b02ec008810d017e08044fa410d8176004450d80dd942e368c4bb40d98176004490e80bf80e61f9478889770b22286a05dc00500222842039c4910ea1017613d90248023017405d86fd017601cc008805d08fa001406c80dd092210bc25a87e51e221f5493a8205021a1bfc05f88ee821b1bfc109897c81bb1bfc08640d988fa26ac4d8842d0fca3c4493a896b0dfe26bc10688ef0bea145a05fcc17030217d405f80e902a102ee039801100ba11f40028d0502ce0364248842f096a1f943f387f11e223c543a0927501ba3cb411586730e0a33042fa886b01750366682830d095e03644e089ab144643e441d87411e5a1c1465b89e682cf01cc0088d05061a017423e8005095e059c1858189092210bc25a87e70fe23c543a08f2d0456063405d808d196d0636173820511ce26c20c4c30d095e0a5c329847d1442288c21d81890e561be44ea41679a0a11f40b38491085e12d43f287e71e223c5493a80dc82cf25e4510849511f502ee6f3899e811b179428b40738022017400280730dfa11f40c6842f092212d43f887410fd21d7c3f2878901760854046812306163494106816711da02dc13380e901fa03dc08e8059154d02ee0c6847d085e124425a87e51e2249d437f897d02460c2c69289c5085e124425a87f10e821f943c482e7041215bc0ce8295145e27644cb8f03017627aa0cec2e70ade08244738f2d15fe2e6405d8bb6831b43a40c6820d1381063637f8a1e82cf271c4c380bb01e626e205dc2df017503ce17286eb1e5902ee1108d7d017501ce008805d08fa001407980731446124421784b50fca3c4493a886f139234944c04073800a017400880f308fa0b340c68491085e2ec425a87e50fce1fc47888f150e8249d490286970c5206740db807312fa34940b38b4a836f0c3412d419d88fa124421784b50fe21d043f28f1124ea0b345d8897d1a4a2714173856f13b1065e3238166831b0174002801101e643a40c689c105ce399a0c6c47d0f463c544078a1e81e7063451186f908fa124421784b50fca3c4493a87f10e82260469289c901e627720c6c18d0e0a1be4874847d092210bc25a87f10e821f9c78a88ad05ce23c42b789da831b43a438286f9059a11f44e082e7061e21343d14167824621a413e81671759049e3f8874113de1fbc4ee40f385ce15ba046c30d202901ce25a82e706410046039805d000a03cc046818d13ee049c0cb86ff13f600444f0819d0dfa27f20cec0f108fa124421784b50fd21cf43af87e50faa1e24108865f040e09948f7811d081a013c2968c3f0a821092008c2dd0616048c36a8221195a08444c6827b063e081c4dd81b92076041c1bf86830021065e093847d092210bc25a87e90ebe1f943ea86fd0c9a122c4fe819713c203c46a2865f01be10241eb83f8832f1bfc58e917b0c9a0b7436a8221195a161c2e48513049e067413d81b91546082c582412788fa049a0c6d015011b04f402e8073011a1c0c02e81bf08fa10bc24884b50fce3c543f287d51e2203740778c610146063412e408d80e60174381805d000a1c34046418d830217d40a8410381be040a0a8c3c30ca60ccc2064133817207fa079c07300ba11f400280f3027a04cc4fb8491085e12d43f287e90faa1d7c39e89cf134a1bfc4fd80b704ce03a40a881810dfa194c4fe840d23de08442a0811b023a147c0708fa482a326944fd8207137503ce25780f3028504ce23e89f7024f124421784b50fce3c5447540f380e60174381847d000a017438680f3085e124425a87e51e22065c3bf805b18c20a4c05181ff024d03ce381808d92f2287c24a8c2f0fce3c544288a2280e701cc04680f300ba001480a8133063e0b6c0a8815d051207b20a8c47d13ee124421784b50fd21d7c146898d023a01b40a88dc50d8a0634744415180da1b2436392368267017480a830b057600148f6824900ba) (ReplayFast.packedGroup 6 0x10e421789a710f226aa136c64d21461ca2134c9c9005a272a130c47f13b9079606c8bba80d7124417282cd08fe01aa0f1c12101da078c09581e703ca1e4a12ec09d0b760ec212ac2611b31092631586a1104620943ea8f1522e5091e29b823f9e1220642d742239f1a0e4c1d89163069904b6096820184020dd40a8420186c60dbc1b88dcc825b0fac6ec40d1822238f203bc07b00ee0072029c0530d1e0342087c311021e2ff2068c05301a20e3c068813d0259073604c8cc6825b014c100924b047e014c10082df0da6057409686410512198c5d692450eee091a096c0530402492c029820101a2048c16f872905fa12b48bd8249039a33ac111812c849319340ae82df1e560ae412a80e501c602ac1348cd30191088e7f384fe81a3080402986d3028603440d9809f05f6088a068c0530286034410082490e2a1c64381825d04da297212ec27504ba301c5ba820b15f909d65a48bb304162b22136ca4304162a3a12ec36d04d909261428779018e4382123c77900b201d487040d180a60804110814304f20be416f864d01a245ea11fc247047e2dc41048afa848f2d545ea820b15a90806123813d0e2a091c124820116fa2e4c532879b0e062e5a100c24904020dfc4f4420184ea0802124c053048e080412482fb145a3d744bd4201848e1c5412387190402091c1e4825d16fa2e445cb813d06da299212ec201048e0a7409e825c853b0f24516425d865627a2100c2470e32091c09e83c90401039e00580e68403014c16f8a291426289c4e1897b145a368c24d85d3143a31946ce8843108a211c074873d0e7e1da467680a3053a281c21e854104021a942c7825c87931c0c123c053048e06cc8c68142872f02e419681fa84eb43a40294271888e1942123c9f9048e014c24588490c9209c42dc904f12f602dc1f782750aba185a123c247144d09c62458639109109763149178829b02742e1900082031c640a14053935a014c38880530e3227e40a183d5145209c4029810122d2270a080c2cb05d60c3c3d0883d13d2196c37783cf0ba2097402980b71b66320c82083c30f72281c1cb8345079210f40a681011a7a104c43243d5828609c410289c3016a2aac51483cf85d60b2c18787a1107a434c50e43a789160e9a1e5c0ad22590f062518867098d0976029871904b90dfe516832ba3a625ea12ec9ad13ae27e40a1837f00a61c444f4832b016a09721d3c5b704d5097618386ff043a0b94514825d074e1aa432d87a1143a1e24665909a874f46e4516437f80a61c641bf885b00a50dfe029871104e20dfc4fc4381816e40aa1bfca2905d639bc0a1830f0f4220f4869832b0fda2cba195c205138509c612e805284db1e6c601405380a6289a132c0b909460caa12fc48d05c1014e029813d04c9086e21a825e80a7014c4d641c9804a0b643698271044209e48f181af03760722029c97b04ca1c54029826d04350db67a08769108e1e6c8878b7284db28a43cd89e880a70994029822104f22a1410d911701b907260e481011c55086e1b68a2c80a709941b68053145a445c8f2405384ca1c54029826506da28b4288837e80a709941b68a2d06fe275c167849b05f2048416c831900a62d842e984ef1b3a086c074826c80a70b3c24d81210da6166c0128053058a086c27789c286ff0bdc36882f902420dfc2e9910f1b3a210407480ef171e474410d831904d90dfe5b48da316e50dee0778d9c84cb09944fc436d84ca1c0c4fc432b8722421423c83e106590ca6183829905750b861708321816e12ac83284f11fad0c7e2bf848d0c9a03945a7427d84fa305a188c43306210c7618180b7095640ac1c883c501fa03dc7eb84c709e24002188c43517c50c2616e80b709f50b8e18180b7205609f607e80f704f90b8635d872885630e4415842bb8956048c1c880b7205611e438f88128563219c155c4a3210a3f5c278834704d50a5e252848d0da60e441418867051b02cc26383aa8507129424686d307223f5c433834704fb131c7af426f895202e48b8426b898e4002133c5bd110d09964d68213144d097e32c90a71f4d097637f8a2c84b702cc00e424983660c2416f882b018602c420088990dae0cac28d4247841a270a11fc215041a2ae20dac1b521e908ae1cb87d0844b094c372867684030f342a0860c83db174c00d41cb8a520f120dfc48307e906de1108254833b08fc8c3418d85be16fc286818282a33b2c778836b1bb504b679580c719e1046613583d48023046407980bb017e00444fa812d1352084c37f8a14825b1bfc6928a15041a26fa08cd01501e7054405dc0bb243a03cc008812d143201cc3f8874100221a5c4fa40f381e61c2405f40f38022001408c8a11025a487403987f10e821f943c48a1701e627d2096c011025a279208cc13d243a0014008812d031a2e9c5f6843b11660462093c0bf024e1bf4093812d002200140a88a1113a6279410e89f505ca1fbc3d0819d142d06260c48453116506763c48f02824f48740ce812d002202ec03987f10e8204f44fa81270d2e27920acc50702b106760968011000a4874508818d885e25dc45989e4825b04b405f818d002205444fa86ff142a084c10689a9237a26fa0c6c12d095e050c0a8c703017d04b605f86d50022001490e812d142201cc3f287e71e223c5450c89f524ea25dc0918151031a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d409c8c1682ef08bc014838f03ca12241178029016a0c1c0bb8c1700d23eac26380e301b60fe47fc819122c505de0f28005095e113c244822f005202d41838fd708d211741d580c703220e1c28585c6800b08bc01480b5060e048c2538005213603fc07c84c7037a0a8c0bb822f00520014263826b037a10540a481e884d706cc16d915283d3131c0f480031946122413580e50726458c7a541e980ee0ec489a838683cb0044369822f005212340e7c27d065106f60dc8cd482ef0f6c8bb40f581ea396a067c48907220a32014c0cf085e05dc044802d005206f40f281cf0d35079602d847f00521c5438489ef01b228e20dec177005a02240678029037a1c2438a842f0e960aec329842b130506f60bb802d0112033c0de897101b2260a0e3ca6f01b22a6a0dec7090051062636a84a9078d00a621782d500520bcc077805b08a611fc46b86530312088413c81cf216e437c326863d066e28e46d18a34831300a402d847f037a1c64386818903ca30320c4c1890c8906f602d847f037a1c0c179880d0ed2211c1fe831113e2062451b41bd93de062451a402980521c6438682bb03d2260a014c011095e00a40de87c50e4106f60e3802900220ff425787210da645ec326858f0b561acc3488fcd002a06f40128504838f00a425782950e4200443e281c6852b29b406c8a94838f071c06c8970838f081c52a402985c211fc03980290fce1c0c78a82b10e960044341867d0b5e3c22014c97f08fe01cc3f4873d0ebe1f9c78a87e50faa1e24217849112e20bb4078865f1e06351408e840d0d460a5401481c70dc50b863818980858f178c1e141cf81be0bcc24880ef039d033e14e802d02ee0b1c067870d0e3225e438e8011013a16ec5118a25144236043a388710fc9033e0448177053a0b1c016871912f21c3415b89ab1102288c51280cf0e3a2882067c43b019d0b1e163801105bb02747d542c781120a74161ca1f040e26aa030ca39136a018450740cf85a6033a158c2b112f9097e12f8004853b0aac00241b18daa1dc20a5c439053a2812067c1b10d9e0bcc24a8121096a090c8958fef147606543f286570caa17542cf879709aa033c0a542bb88fe260215bc47f14450ac64b5816f130107b62cc82d303d90aae05582c30ee10a0e25186d3091a0a0c158429f8946444214bc715139109d630186090035053623f816f07a2432a044c9b7005a02240bb87150e1225b40a6842f138203cc21c8274829b272423f8495096a05343f2828705f208846cc89ca84eb18dc4de4089805a05dc04489c70e321c344b682751392272c17c822104f21a643a3414d92da27243e489b8811300b4044817682070c9c6b9914a8113271c257896d02061c84079848d029a1b4c21d917b0b1e16ac13a82f9044209e406e80250a0a02248268273138a272c4de8d9907a21ec213ac9b90f36272a081c0f312da10ec36a827508fe22cc4dc81030ee22702081c7470fd21d7c3f38f1508fe1dfc14986e10c52040c35942758e0627220c4c0ef08760622138d129018105de80a802d805a05dc09e89ba84db138c8c7423d847a00420bbc13d02ee00b44e74177817605da134c0f10cbe10220b2c1652445087e214913a82ef00b409e80bf095e05dc05f8a0105ea27fc23f826913fa043410f89fa84d311fc05f8a0104d227ec3a488470f3e09b403989f684db2804249826d096210e431b89f284db27ec1e8827113e509a608680be832f0bd43a490d3145d05de24682dd024602dc255827505c102ae3358003010b021435e402d815600b44db41278ba20902055c02d024e0b8c0cb80ab061a1a540bb4245842626820cbc197005a08f40934197805a02fc1738123032e277c24980b70956419413a85d1058e47020cbc19704d102ae01680ab024d08f625680b721b902ae17180bf005a09144ed89df0156275406c89cd0e2208f2122c2e7048a09a605b84ab20ca27744ef89d50ba211fc41a424585ce065e25380b70f3a41944ee89df13a2174423f8439147502ae24686d3094e02dc1c88fd710ce0d1c1d382aa805b00b40cb8011048a09a405582ba84d3091434a830d095e09b2122c26905760914134426d85ba09b20cbc011005a271c12f89c1092210bc14b86f9138a0c244e4806b08c626e43f381971e2a05bc4cf429784be27042178491139603644dc823d05d61c4447e89c884bf1224284423d86060c8418e8381047a03dc26383b0848f494407180db0f7d043609180b70956420c2ef8391103204dc686402d805a091a055c2dd095a0c2c36a812322f60b04651810d053e16ac1ca80e50d62139c055402d80220c24016410d891a0bf2016c02d061a12bc34a872a805b1be405f802d04be043401682dd056d00b605f802d10d60c84784402d805a0974086402d840a26d401689b2848f091c05dc01105760a5c05d42fd8c9a3d2a05dc0bb05c7091415dc30b0daa122417182ba848b048c122429f895a1b540918ca3072a0e4c1ed888d09ce0a7c445874d01ca1d82123c2fd048d0c463a489eb183e287a12fc30d095e097a17ec2fd061a12bc12f801085fb0b7400882b7891a428c09180b709560ada13ac48d056e428a055c2a3029e109c1f180aa848f09d405d8123016e12ac83282471fad0a76226863284eb004443580b705ce420c2e88205136626c44da847f1476) (ReplayFast.packedGroup 6 0x174c0cb89d914621c5439a89fa816700440168a39019e02340598a24819f00b451c80111466033c51b91b3040e26d2067c02d146628e401489df00220e6c0c489b501c228940558283024a033a070c43b05e61254090805b23ce03bc8f0845508a61d943b38f1111ae03848e8875f0fb21cf43f2865d04620474203910b1b2a12e205dc47f0926059a016c0bb202a00b41378010816307cc511406183660b5c79f8335112d00b638180f300520184016808904c225bc02d81b113a90186384813d0162018407981b103e7288439689788163018451181b101e5018609e8709016203cc4e4813d085e12444c082f300b603bc40684530ece12a403087d9019e101c1998fd6816311fc10b80b08127048c24486d901260f6c22183a08167123436991a1072202cc1e041c9817217b20e3c1cf0285041e08389b4837b00441908ffa836b02742e182df1e61027e3fa83f0811b027c04681b5000a1c344e7409f811a027c2178491037a06d437f808d000a27720dac08d036a00144ef808d013e11fc002816112dd06f623f84b50fca3c44002927512dd06d6046809f000a06d438889dc836b00140cec96f13be368c4ed409f8022027c046c19d0e1a0232058c97f00b6271a046d015027a067438280b108fe10bc24884b50fe21d0410b819d13fa15bc173808d138d0676058847f085e124425a87e51e22085c0ce81270e3a25fc2c88a36824f06d42178491096a1fc43a08161237225ca03bc0770a7502c605886ff024e260439a870d13fd049e11e80b18162049c38e81bc824f02c4248801105921cd43888a391302049c8e041bd8e2227fa0daca010e6a260a058c0b10e3228d451c8da3069502c605889ff146a1aa451c40b18022067434780b1059e06d45008d4d130506d60da8da30e6a27f20dac9730d5225fa0cec10d002102c605889a4826304c40f9910c831715bc78f91148313286c3478a3882b316ec0c58159013a424208cc09504b5021e166847f092a04643db808682ef10d4134416d857206720b5c4290401056612e816c80c3122403040ff8c9e03fa059c0b3053d00a61178028812b02540da415585ce0c9201ac03502b105366d78006827304e40e28bc4827313e4740411988fe09d2083c9df02aa267206ed04109e2204a05ec46708e60ea2058c9b10d5226d204fcd8f0059025e14b89ba812327bc5118c1f1471018609283df0311017659888171665009e23f8a34800b12bc1178029000a009c008814305b606cc17d809f013a0cd411d404785560ada013c027045e216c0144027802200142578143004e0014023870900ba01844be8a31146611fc0b08a1e80c3009c023870914660014023805d004e25f417b8a3108fe018421c86371411018645982430cde27aa013c0470e120174048802700c226d44d9847f02c226aa030c02700ba018451c847f02de20e43cf807314490186013809100ba01843b5874b1e2a194c0b78fdb01de288a030c2f7045e00a417d806108fe05bc169877f106244244f3406180c20adc06c89ee80c30bdc3bf8a22804f024403089b5045e00a4023828705aa025c023805d0c8e44fc4d9847f1346009c4d34061808e024402e80b1092a191c89f80608163011c1178029050e0b5405880978442025c88b80bc8163011c02e8647227e110c058816f0a9a20c2058c0b124ba27bc21c83d104e102c60a684391419024602e8005012225ac15d80b1130102460488221008e0a1c16a822f005219e40838097017b191c69a40978cf2088414382d52472110c7b44091800a017415d8091012e02c45278a4b01b22952058c16f10721e7c0398978812f071c545409184be011a02ec0470e2a001480a4047808e0042024c3df111d011e2578139000a08bc014814305f60c6405e8221012e017439080490c9a0374214821f020e091c1ee87bd008d0176110831905f60b54048810700ba15240b28119015b02c4200409184420bec16a808f24b21d2c37b867d0d064544263802f003a150c2794049895e08bc0148005028602f404b822106320bec16a8721151a45ec32682c101ba163c86f8257020e01740248c37035607ec329850301d209cc2e88091015a2cdc0b58453144a26d420488d70fae0a4c3c181c882d712d412187e705261e0c0e489b4815b2a344bc80ad08a610244bf89830fb2210c3d740ad896a1f9441e86ed1305025e110831905f60b54047816b116a1a2c11185eb02ee215a047c1b9015a0e5404b808e817b00141178029095e050c16a81bd04de099a023c3cb017a131c00e80e500f2011a133c7210d1a0b043138396829b125445989ef13d605344f1416b82721c848bd864d0b1e009413380dd22fe094416280e303720074058807502d607ea133d17b0b1e009415c9073015a02c4061831e84cb1f4c8a141bd845e00a413781bc844717c43408806837b12bc09c822f00521c8424681bd04ca02e4092829f098e00ba0dec4d709b2099a0b5c79d115103fe072816b24150016008822f005200142448123095620640e7822308e2000c226888c81f302d4183909b01fe03e415184c70379088e196824083d3189c00f41e58abe15a400f4177a2fe150c2b041398daa1b4c39040db81c60072002c011045e00a46c7801103ca00141178029071e05dc111809b012e04e460b8501215e036c0698f4e8273)) (q (ReplayFast.packedGroup 6 0x1c044d9841f0f463c543fc877113510036049800d0e0e26d2006c00d134200c624d82c905d2024c39a856f0e7226ac3d080e9107a00c2006c151135e126c04987131a0a0834006899f134605563b982151309054638d80928297052c4d282e9012605446828d4d061e26ac3d0849d07b630cc38589b482a31c5c049414b8282024a0a4c211008d04de2428ff8825b162452685991501000615e8001049904a6029872a824f024c02d8205011d01ae1dc81ab1b8a01aa092c30b0af1046e02d820d008d043e3c280c8820f15d4419904882070aa47e74005800a043a029c00500a504060028a6a81f3001478c40f3800a2c9a070c005176903660028c0481ab00145f840cf800a28aa060c00513d102fe0028a1c817b00144bd40bb800a2a3a059c005161902c60028b88812f00145ca4093800a26b2047c00513f102360028a2c811300145034087800a284a042c00513ad01de0028a2880e700144ca406b800a2b8202dc0051385011e0028a268063192c611402d893616a2014c58f0b6a009401440278a163dba011c2a7210d006e1da840e8027143c0cf8576802304b40b5801102a20d9c76a401186e6493a002c0050026006c01180270021008e00989d90062273c011813d12dd008e009802304c200b44ef801102c20aac4ea40318026008c4ee802d13be004400d8087042625bc10a89a1017209042558307131202740d985f31fae052413980c9198603e411640238026004400d802313b2009e04681c913a9008e0098023139e04f40098023139e009c14e89d4804f004c01687150339008e009801b002206d412240138022016c011801b005a01ac23f8047087201cc0138a0f0926004c38e89f28027004c2b68159131e083c4d340278046016c0088073003610bc023806b05a211fc04784290ad618cc03b838310760f7c3a08f4f22760354321863502ae00c430b871d0b4e04dc0b98341004e46a44fb401385a20bac0094073887210bc023801100e60aac502407380221e1c1558011143e264c7d5809d042226aa023c047002101ae008842f01e5016e02d87150022008c023c42f008d016e008848d0da6006c25781c6808f10ec1558a20804f00b44f88a01043a1fbc164842f08721e8c5128085141d008e02d8493004e008c008801b00d601cc09e89810576025c02340738046009c02d806b0926004403982f101b20aac51188fd13ed01ce24989ef13c20bac47e406b80d6036414e8011091a006c36981cf12f101ae008848d0da6006c0e7897080b7009c01689830646016c0168a39004627c40138983002201ac172818b144a024c51b405b804e004424686d3003600b4059402780460044013805b00e611fc4f780d901e501ce4598161017e279a02dc0270046406438a8495005a01cc14e805a80e721546d189ec80b7279c4168262804f008c013802d13e21f2451c4027803600440da8495024200b44f889b5043a22cc06082ef01da0b3c22a8769054a1ce40d78a0105f61cc2011c0730046016c013813d0112124c008801b13020aec04bc2d1032a12d42c787e71e2a025c38e82b0812f027479f4089827a011e4bf80bb1301009e00d805b004601cc2498011004e022414083af0fca011c25a408980e6008c02d80270252004415580b0804f006c249808d004e0a041d787e5096a12e423f8a3101de180c6ce402782c2368c013405b804601cc00d805b2032116415d809680b7016c0118073056e02244fb405b8022122401180730036016c13e802d0576049a02dc73510fe0582011c0cf0046016c09e80e10021016e0118011019e1c6400d81b500e6016c1558a1e80b7006c88b8011055626ac10889928047033c09e801100e6006c06787150e32040438c897d036a25ac16c82c1091a1b4c18080b90722478c05e8fab0046026c2e7805b042225a2080c7cd01de368c6ce8603145d03861558978819f0044246801b04fa405205fc2f70206004204bc08912e501ce008802d012e28e406782d108fe00b4008808d00e628cc3f38f150dc605bc2c78f091369025e016801100361b4c05f802d012e280438a8a3700220b64160801b036a26d4167813d130603bc05c839101c23e3406f809b023647842e7875d0536016c3c6810704690386008848d0da6006c180839123c602f4011c48d1a1a0fe40c88022812f00b400d80110da6025c05fc2991449025e016801b0022123439a80968167073c4c1409784fa260a044c2c9045102163c69165047244fa02dc27f233900a60d983010dae055c8e1401b805200b405f810d003500a600d802d0379006e00d896d0036016c0148011055602140468978810b11fc4be8979085e188202dc4af0f32004400d89810d1e25cc4b581ad040e25f2014c01b005a260a00dc01b0052021423f805a810b006c014808900220aac4e087351b46025c4e3405b80220aac17b877f138100a600d802d1395006e02d80b30052006c23f816100220aac4ea82d1002211fc0b081f30e3a27dc520814b02a9006e059805b005211fc0b08011003627644ea85fd010a0f444e8401b88fe058400882d10556287c2e981ed00361d144d5405b816611fc02d8011005a033e1558a2481670044059808d01e612bc08040b38166004406780e101e70aac51140e18da600443b880110d1e0b0a067c02923ce03bc3b48d9d108e) (q (ReplayFast.packedGroup 6 0x4fc2d887d3034e1ad413b406b81ca01aa022c02300a61c5c03d803f008a1c4c07080890af606ca03dc02300a602640a0871703b216fc06b807b020e0a4406e8449071a390c2ba40dd811215ec06e410781ca0562070c44902ad01ee06b8053004602640a0871700f600f4044857b01ba056414840dd898a062a06bc71300a500ee1e680888047014c38b80d700760324070807d02ea1c4c01184d7067a041c1c1402380a605d438080ad01ae00ec06480e100fa025438b82df0046060c2df80dd07e1008e19a82df0da61b940ec802302da1454399863b0bb905d6070844900a5038601d817501c1037640980dd00c60f9400e40e1833a02b404480d70076032404a80e107e21b940ec8f7d031503861ef870f1025037606e832d208100ee0298713018a046406b8335015a1b4c070803b07be1e12070c19d032e14cc06283850112014c24f80ad031a0efc237811901ae0fcc1f886e503b24304070419d898a014a0cbc0d7116e014c0628119066a1c5c05682df0da6217c2b983e50f0a41820c6c0c50232035c19a8053093e02b416f86d3077a0edc01d8479116e14bc1f2885e81af030c06b417580a61c4c38b80ad031a06c206bc0d700a602b404a80c7098a065c0d6833f07e6007206bc053015a0b7c0ba851d093e025436980c3018e065c0ce81ad067e003c00e80d70bb211e20cbc0530e261c5c0568089036e06340d94175818e014c38981750b7e025438b81b9035a0cfc00e80d7032d06e606181b7811206c40d941b58a5e15720bac6d3015a014c38b849f0b7e1c0437281748367131400841b19e5e15742b941ad818e41820bac58f004a0fe40d6846f023205d20d6c3df07f1067619e90490a5e00ea0cbc053093e163c01286d3015a11e437284c508c105d61d480dc816302ac058417182e237bc0e18dfc82e307040e28e7081c303846df8dbd06b63a9a0aac38b077202220a7c13f016a45a4023403b870e00ec044412f881a115c2054127892e196421a9104821b0c4c18b82c4811304345068089024e1c4c50541278112049c044812f029e283c3cd89e302aa28241068213137a47144d34155821a283438b8088829f043450687010111052e24c80ef086a0922086c089021a04be0a089f2821b04340974149892e0552086c089027e25d424e810d141e1b6c791814b22990436044812f027e1c2c4ba8a09083e1e8c78a87f9021904be0448a050d86049e09f8974821b0aac50140a785d6029a065c3b3021902ce24d876e81271c34046406b8c9a482a034c1a10af500a62ff80928003050442d80530052000403981490019018603580b2800304cc13f805300d2000417d813d01960ae47e880610e4219e435386af0fa6173c075406184fe0bec03480cb05723f440dc81bb00a600a409e80010e3a01840fd80c50356068c0fe85650cfe1f4c0ba40618a6a01840d2884f02ea215c83640cb80a61ffc0fc80c50356018635686130e4100a603482fb05ae06cc1ff857d018614d479f889900c200a47b740ad890e014a034c31900d101ae04b859913b101a618080cb0e6100063a580010282014c09e827904420b540978301204a02b409386f7029e3ee47e68c370fa6093c03481710e421abc356806a82e31bdc38e86130d1206ac26d8170829f1bdc180902500a619e420d84170e42184c03580c5007a07dc0dc8856824f088413c813d0002049c056c5350d0e45447e64001827a09e416a812f06021d2c000853503f60314298814e80030b54110874b04f2094430e90b700020c0427982af015a07da0a7c2210d0e40940d58264824f088413c915105aa049c110827922a204f418083cb1f9a051e072885680d70e24035412784420c04000904b04a242dc3fe863d09e50436241905e81c33aa475783551b81017e02980cf00be02d4023810d010d017e0938085027a023c05b8147155610c40708481059a129c04680c1043a017c2b781a9014e18a431587a10b1e003403b8e73012a110c02d86c103e2053c8c94147816a011a093c127016a10c40234127816a011c093813d032e19b40ce8555068a19d40a3419d812a0b6c05b83ef03ea05a40eb81cd05660a8a0cbc0530e49049e05a8047024e216c02d4127827a078409340a78596029c18741958c52120402f41918b7a152a0c5c18b1d523aac1b78eac8317062c75983651d75062e1b483631d69046e109800c816b17e40c880b50235048e13d837c816b062c0c88195024602d404387f910761d0434b882b0181048e1fb85f30956048c11f4195801a084c0c8c13d011d062e02980ce8313163c46c417392ee49d45084159844a0a3c326815882df39144058dc082b30b6c0db403b82b20d841e9803a82d7126c79b416781de27da0b0c4cb144505661b0815906ce0d3c6ea41599b9a0d6c761415781d6390c7b6838c81b30b7c2d681dc817727ec5178a1f0d2a055c0ac805301761b0c06c415982ae28bc4be82e924ea3c443b487a1108e434c5198701083e28c20abc13f008d055632c815185d629220a5c7a107b610fc61940938c123bfa006c00d12d604fc0494031888a00b2006c093001a05044d2400d801a26c40a889b5006226843cd89a3029626bc1068155133d052e4d88151136a368c4d58093087e052a0a8c09302ae26ac0a8870b135d055e0498d4d0e0234120a8c0930daa) (ReplayFast.packedGroup 6 0x2562858565004204dc023403b820e06e42628de48043142c7fd80010ad20084006803b042627d2010c609000202542b4803b0a1e142c41088b713ea055c0618021041a3e8407340018282000204ac569007602ac04a805301a902560a080948157142c7fd4095801e142c09b85690076143c2b38609012a084c106800d104222dc01180c31f422d9204ac9ff1796008c0dd8b1b098a04e403b80c71bc9024e19c852d1b720634747405d8bf20172047c50d0b61023678a808ba1f20032043c18d03723b92042ce550372392a03ac0751dce377c0c68ed080bb166c02e4077837206cc76b4039800e092c01c8dc880eb01d4763819d1b9d01d60dc81ce80e70b2c006406d898a3bca032cef31dc61b34729405f8906003a02dc0112192022a007c001011e014c06782cd001e0304796805b0f4202d402f80b7107a1f5402380bf183e03c40468705024a0b1c03b8653066604ba007c0010286003c00680950002053c18180b7070203f407b8059019201d407d8072801f003c02dc0010285003e000808f029e081402d40018002030402980cf001e00340e2806d00b6053c05e808500ee1e6c046870d01da1e6c04680871062011c2cc8064810f0bbc788812b014607fa032c2ef21f21b7c37180870c5211ec22884531f161d9c3ec8177017e0f6c89f81bb00ca037c1fc408580da016c0a780bd0002030407682fb00a6033c00781c5001a1c2404691091f62367441880bf0ba243e405c9085010d01b60368077001e0034103871d008d01b634a813d017a003c0068001012602aa007c13d000203040078077017a1e6c046806d21d2016a036c00103ca02f4060800f00ee014c06786cf00da021410e82d10c5607bc3c5883121fa1eac36f815303120d22036c00f000202f4049804701f20a1400780bd0002024c023807701821e6c04682ff041601cc057806d0ecd02be0608077008e082c039815d017a1e6c0468f8b091e4384063807d034901b603b81e50ebe4384036807d0239003e000813d017a0794007871d0f82011c02d8219015d003e000813d017a014c06786cf0182021410e82d1001e045c02d400f801e02be384808c801f053c05e82fb1eb90006029800f0002016a007c13d019e003c02380af01f3082c03940af827a033c0078047017a048404282d1015e02342e98d9d02d603bc0f68086815f033c090808505a20be413f8119001a04f40078047017a03e438480770c560434057883123623e4c3a28086815f0bcc06786cf1e221e5c40680ae821b048408c800d05ae1c240428077019e18ac36a82d1027a02f4179800f008e06bc1508123004a1b7c0868831106e089c788878f101a08dc05f8153116a0aac04a81d7004e01d42b141238b1e165c0ed809d010d048608c800d05f204f405e80cf001e09fc1108c5d02421c2403b862905e6011c3a586530d0a02fc07791e7086a1d943b388d71e2a1cf4229869f0c0e1b72090c047011a1c842e98d9d0d4e1d5208cc13d019e003c05540af817e1a148d640ab840e011a007c71d00ee003c0f4800c801f02ac386800e815702f4000805b05e61b3c38e807705f209fc386808d1b46126c05f80ab01d202bc04282d105560d243d588311e2220f40988120815f0b5c386808d0e3a01dc6d180bf04fe08842d186870cfe05941f7400f817a023438e80770002016c17c800f044209e46d18d99017e20c408c80af0692155c784411984f2088416b86290bee1acc127917f01c605a408c82b4815f025436e858f039a215c348400f80e6126c179808504ba18ac1a4821b0f5602fc41888371e2220f439e8c23221a194c2e8911d08ea003c057815f03761a92055c0770e1a02346d180bf093636748be85d10eca1da488e8f15108e003c3788653012a014c0558123028e168a055c0cf00ee02143d580ab0691024e03b80c10f36024a0f4c1e9010e04f405e80931b4607b615580be83d3000402d8053019e04f405e870d011a43e4276883083cb030407680bc83c70a9c837401b803614a20f0ce21037a385a0eecdf51c0206f46ff41d59da63ba40c68de0839f375c0ba8dde834b06941bb81d88393008c44e40218cd243a4010412f886a04ba08ec1bb0239071e0838dc2838b0b4c0064171840607a20a6c14d0272064c0b8408b89ee022c0b681071d26061c736408986f20222038c071011107061b58088837b0da404441bb887a02220dcc367011106de1b2808880df01bc04441b386e202220d8c433011106b61af8088834f0d74044419d86b602220cbc3590111064e1ab8088831b0d54044418b86a602220c1c351011105d61a7808882db0dbc044415f8a8e02220acc6130e85036624580d8804f183c0134157827e02d2056c0ad24c504860908254822f0bb40f140e7859a0c3c4df87a30902358a00bc01701cd045629588f882071c1c081410786c60222081c05f0e12050a07dc05b0412023a072c0fb24a103862fb867f0c3e449c1ca885680f3130400d407580f201d400e40dd80b2231206cc639197501ee08a81931146391a035d24700d6044c08b8dac80d738e471681151b550046008838d0111011672786031cb1008e0118099008a057c06c81d900f2014c05686e500d613141f8838d07ba0792035c023008a057c16f809903aa01ac02981410e2601e40ec85bf0e2e068c14582b30206)))) (q (q (ReplayFast.packedGroup 6 0x387c54e8e988097009c02f80430096184400880c520820fc2025c0270086004403180c5009608b405780230b9213a444f40af8b8a3dbc44d402780ba14cc2858615214200d406b85c5004e161404381ca815b010c010409982720764006402181320082055c615076100ae06290108037006c015801b0156372c0ba8dd28157006c0ce81b91d81027e30586091e01026604f816d0131027e04f8193020e3b0a04fc09f1d9502a67548eb5037a3aca04fc1831dc1026601081a7037a3afa04bc3db0129006600c80970372071a04bcdbd03663aaa027c0970132064c02740999d52060c75740979d623acc0ba8eaa804300847648ec1032e3b52010c0211dbe062c778402182ea06dc775400f8042003a01dc03b001d02567e0800e812706fc00740318062003a047c31b001d0226054800e810f16c400740858e02003a03dc8ab001d01e6627800e80ef1c5c0074075893a003a038c449001d01be222800e80db1c2c007406b8942003a032c71b001d0186383800e80bb12fc0074053890a003a027c1071d4d012e0e4817c808f04fc0074043898a003a020ce351c92044c76a4039887e003a01bc44b001d00d62bd80050ae500ae0d98193020e371a014c09f01d50086065882e800b00142628029000b00142b2802b0042142c2868035116e134c04c80c701d6173c0b740359d6e014c7fd80f2805715942b38129004200142868eb9006e00d401587030a1e00840038565008e0014285850d0ad2159c01c825314a2018404b82d703ae165c22782bf016100e6285856507da3fe407980c7116d00de2878005034500d601080050a163ada015c5650ace00d4262850d0a1600aa01ac50b0a1a15942b3802900571c8439482d922f100a600280210a1a15a47548eb30032060c03b8eae80333aa475981c11b8100160d080210a1e142c28685690ace06140038039008200640158075005214e43b687a91f3200d402181850ace15a401081a10a1e001c02080190056143403a80390a1600a429c876d0f523e6401a87751ec6063471b8005006d00d66e48e8f1d7e38cc02786e904b2024c1fe8cdf03aa186432f80348057010400c802103420fec0158dc91c660444723402b80820ccc00c84290042142c2b484d7008600ac06880648057008428781a10072001c27a81850055010e02080190a1e00840d080070a1614346ee8ddf1b56070c119800502b501062878021034200e4003850b0ad2159c26d84f5030a01040218ddd005714e43ba8f630055010e020801b03823a6477985390eda1ea418a8ef5077a387c0bd83d904b214ac7e18ef68083006c7648ecd1b923a3c29c81c30eda1ea418a8ecf077a385c1ec852b1da605e403d401b80363b246e481ad1d7d006e00d81c1031a3b7a00dcdd10306376200cc50f0042068401c80070a1615a42b384f5030a006401485390eea3d8c00d844f07fa00ac01485390eda3e646e48ebf00de024a00dc0190a1e00840038185034200e42b4850b005214e43b687a9000601046988dc91d1e3afc18a87530036385c24f83b707d101062878021000e06140d080390ad2142c01485390eea3d8c27a802b800a0cc2014c0791d99006e0438ece80330fb42858ff90ace15a4014800300360062014c4110979006e2878021000e142c15682bf004a075c0e1800c8033143c01081a10072001c285856909ea061400d8019078a04141cc804107f600ac7668dc90052391a020ce9d1d3e17fc3ab402b87f600ac7298dad00860212015c3330852037c29e802b01120e9408f402b8052388c77d83150a4e1dec7b28f611c06012c0208c588053070c3ab802b0052104c414401987660fa2002c019000a0a14286850b015a01c42b480210ace01ac2cb89ff027e0174286850b015a27fc28790b301be28d44c085b102c101762d8805c8033159c2b28005050a143428580ad0e550016007808f00e20684010850b0ad2159c0c2800500a60064035c1a11bba0704036401989ae136c02987010d12008c1cd83a30b36164c00c81d51c0a49f43f040198a1a142c02987010a3a143c2ff806b000e14ac26b84f5028a012c3b687a900321cbc30c8e5724de01d2035ce9f02b202e40f140058042142c2b484d7000a068403580799dc606346ee406b8fc249bc00b8e5301a23772002c00500f20684010856909ae02543f0926f002e131403540958ace001414580710746166c12c8569034200842878185000e012c3b687a9012a030c055818d0dd236e2055ce1d02f63a5204acda1031a37ea02ec39b00e604b46a6805c80f315942b3872a800b01c401085690ace055c13f81090282113c00281011c9d01c62b280710a1a159402385670b6202ea038c141008d0086285850d0aca15a40108095142a01c40238107073a05d4057803b00ee011a038c071004215942b48095142a14342b38079016a031c05540b58a1e142c3e788b7029a06ec59c40ab808e02ac05a407980421594262804680e300842b280470a1a01c403bc5b1065d01c62b485670aca1434285850f004202d4038804700f213140d9818500ee39ac70c875703ce3a4203cc5690ace1594286850b0042025450a80b5036601e406187ce80f315a429480210aca025450a80470006142c061914900f102d602384c51b9606c40dd85b117fd02be2628eec815706740d984c51d81) (ReplayFast.packedGroup 6 0xb6013800b008e00b43d087a31e223c543fc8172805b107c004402b8006066401540278012002c00089fb142a00b405d8027010a28c420f87a3011a43a401540278006000401680bb00de27ec00482e9004d00b6016800113f600dc00482e90206009a016c00113f6035c51882cd0012353450f402b800601bc19d87fb018a006a014c0090052000a004c00b008e000c0388009005625f44bb802d004607444c08c9b10761d0434b820d12e2077c4b6402d808e000c038800912fa046c015c047000225ca014c2f70061004610690e91391002e0058ffb000601c406c81911c86031c372834c801700a400180710016004200fc289003d009e001802d1465008682681d28007010c001401f806e000c03e8571035500760b38972801301dc000800912e5003e07182db03d62162004c021001200ac1758003003e05241878a8b0f420f6c41e800f0fee0bac46686ee801300ac004802105d60b3418787a31e2a05240018979001e0074063802f004e0d0c8088154805f0f6c071804901ca024c4bb819512e1009e2638059011a25da00ec3db00be009c31483f080130084015896f0c560b341758003024e25e418787a31e2a1eac8e78f9d004e11444bb858f018e014489f809b001234344b880cd08ee0072015c06d13050086032897e801f031403b806f00560084007402b808e007c06182eb061e1e8c78a80270c52021a013c01f1f3a1b842c78481076225da010c1351301007e03b81d0803b014c03a80e080370e1400d4019944626041bd8a38802f120450d4013859a28d2007c8910c2646d2005cffb1f560b740618020801300e40084007813e3bca001c00b000e000c00480c7018a37ac70c8e1f073e3eac50a8609004e38a2004c00b000e002470c8e1f0372369a004c0090006006c00580670802030c7d5800f004e007c3e7802a801f006c2948d69001e05bc20c805f0f09002e00580190012010400580070036031470e81831c2d002e00480070006041c0d9800b0036369429980890a51002e0c981070012001c00180c5005e3852004c00700220024005810702da031470d400b8012004400380c503c1002600880070ab6004400380c51c4e06dc70c40078026001c00480030016017c7af8027013e0072005c0c70015004e0058003002e004c00480c71f56009c04c402b8c12285200ec7cf1429005e05181b4800f028c00e81b5003a00247648003001600ac00980070066005c76f4033803a0104005401d8056002400580a31de2063c06380ae802f066c3f9400b814600740018011003614cc04480110006006c2998035019208b406b801700be002c80f809d11be008640d8078803b000c008803b0035003e00d85330d8e00d2004c0030012004400d8533001e00d200cc0030022006c299803500321b1c0b740198a660224937400f8d8e0062004c00f0012008401e8183003a00cc003403d8006012c754403b8a660132019c19f007e015c7fa8e370226393200ec00f004200ac0f3818300aa061c06380330a3214cc0bf801d1bf500ce004805d0043002400780210076018c08980a92192001c01e81bd006605e4728403d80563b2c41f80c70ef6042c0ee4033801e008403180a92192001c015805b03ce01540de8ef90a56031c0bf81dd003b1dec7b08de88013003c015803d009e0084031807f030a00240bc80d3003a020401981bd022a3be2019c03d0042018c069801d010201fc0c2802b1d96148447c4009801e013c010806300560024765883f01521dec06390c91ec2077429f8006801300f4007804f0042018c03f81850056079c0de8e510152031c86481dd000e020c01980091bd1003e007804f8082000c027804b8d8e01a2020c003005d003e020803d02da041c01580211a7634e4031807f030a031c6fc8083014a003c76c404182da041c015804b0042010403181791d5a3b6c063805b0a563d946fc404b8326041c001802b01460174299852f0a6207ec76281e70c06012a02ec003009b4284075402b800600ac026805d020e05b40c98e93005e3a3202ec003009a3a3c0de81831d3600bc74a404d809a3a3c0e08db8809b041c0d98db6807738cc0de8e3a80573a6474881b71d42000c0158e91037236ec017c53301120cba015ce911d3205d474b40038006031c01d802a800700bc001804d015500ae001802b0035013612e806d01863fec03c885b00ee0132017c02f000500ee00180ab001500be005801a8007008400880630076031c0178003004e003c30b403b802200a60638faa803f3b5c01d8ef2802b25fc0598a34801714cc014800b010e025c01386130a1a000c1ed807500be0d1c115801f0c7a187421085b301a600bc8c8810e801700a429987e1065e14a402e806500da00540058c4b0c2602841e2904108c2025428684cd002e189c1f7402980be14cc01a80890fc20cbc294801500160324050802721421b1c1f880292082134c25d8b5081134284043404b836202245b54027804e02b4285861500ba3dec2e480230b89009e0138063016a012c2c7802500ba017c021800307b6025c1d680b102c646da013c0270086004205ac0270086004402586e500ba017c021858f0006018c116882f113a019413680250162031482040b188f20eb404a839901b5012e01380430096135c0088063010e08b2057c1dd1de2)) (q (ReplayFast.packedGroup 4 0x1e02008c0070002001403680091a9a368c43b400780020014032806d0012011c0038a37144203bc03b8014800f000c038800900020ba4002806500da01d403b83db00260c3c3d08c33146d0006002806500da00240008a0113fa368c01489f6800b002c000801113ea009c00480470006001450082f7006227dc00e85911b463ec46ce82190eca27f44f085d113763c5406b8301017227fc7a8808a800b00ac013800b000200444fa8005139e02144ff91b110623c4403089fd001227dc0a591e70ca606044dd4005800601c4008800100c227f401589f7086a011c00e8027001200144f0810901ea1bdc022400580560044000806113fa002c4fb843513ea009c04289ff0b2e009403586d500060c14110801905b63c844348d7d1376017c00288a70b8a144c01083df01fe07ac06e4005860a01ac00880270002001c7f3820b02e200144c6401980020044013800d040e04cc4dd4011804e002400582e900220064081802d005e286c00b82150b2e06a44ce801f13bd00be0148018805b004400c88850206008e0148a38803300440308009005e49d43b48847004e084c0068023005a011c00c8091041a17448e189c8805f00b400880d71445004601380110002084c00680230e4500460138009005602140178a231a9a0044039402f8056) (q (ReplayFast.packedGroup 3 0x2c8a687a11e220044006849b02a245f432980e9011e001c0538a10800f00445114003801e00440098007000601c400080091446277403a83db0d39001e004849b0002002c0038047059a107c05981510f421e8c07486531e223c540478173239e2752009c0010016001c002806d0012004c00b83bb13bd004e002806d1471003e0098001000a01b4004800f083e008a007c01307b601d400280030002002c038806d00121e843d18c331e2a28e450d88050902163c782862900f6038c00780c700b20d0c00d4013800a000c43a800100da00240088a230276289420f849b02a247043d086530ba23c443138ced0146) (ReplayFast.packedGroup 1 0x1403b8003001a00040398009000a01b48a687a3000e28e478a800500da002c87c8a1a800f0024000800300e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33562 : (runProg 6 (evenMask 217) (s33562,get4 s33562 0) p33562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h64 h72 h76 h78 h80 h83 h88 h98 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1200 u83 83),(R (R Z5147 u14 14) u78 78),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2198,Z5861,Z2198,Z2198⟩,⟨(R u24 Z2847 24),(R Z7010 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z194,(R (R Z4165 u14 14) u78 78),Z194,Z194⟩,⟨Z1446,Z5283,Z1446,Z1446⟩,⟨(R u45 Z2337 45),Z6096,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,Z7547,Z3042,Z3042⟩⟩,⟨⟨Z557,Z4330,Z557,Z557⟩,⟨(R u93 Z1590 93),Z5414,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z6426 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3293 128),Z7818,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z960,(R (R Z5071 u14 14) u78 78),Z960,Z960⟩,⟨Z1864,Z5595,Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z6638,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3857,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,(R Z5980 u83 83),Z2238,Z2238⟩,⟨(R u113 Z2933 113),(R Z7146 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4186 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1477 29),Z5315,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z6154,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7612 u83 83),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4399,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6514 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R u128 Z3311 128)⟩,⟨⟨Z1035,(R (R Z5089 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1940,Z5663,Z1940,Z1940⟩,⟨Z2754,(R Z6723 u104 104),Z2754,Z2754⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1343,Z5196,Z1343,Z1343⟩,⟨(R u106 Z2270 106),Z6016,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2985,(R Z7309 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z380 72),Z4220,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1497 93),Z5342,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2474 80),Z6274,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3093,(R Z7734 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4542,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1799,Z5518,Z1799,Z1799⟩,⟨Z2645,(R Z6554 u98 98),Z2645,Z2645⟩,Z3339⟩,⟨⟨(R u24 Z1107 24),(R (R Z5109 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5713,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2779,(R (R Z6831 u28 28) u104 104),Z2779,Z2779⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4136 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1382 u28 28),Z5232,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2315 109),(R Z6062 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,(R (R Z7493 u83 83) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z473 12),Z4276,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R Z1552 u78 78),Z5377,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),Z6380,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R Z7770 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z922,Z4683,Z922,Z922⟩,⟨Z1828,Z5554,Z1828,Z1828⟩,⟨Z2665,Z6592,Z2665,Z2665⟩,Z3439⟩,⟨⟨Z1148,(R (R Z5127 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z5776,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,(R Z6861 u104 104),Z2820,Z2820⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1206 24),(R (R Z5153 u14 14) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2212,Z5870,Z2212,Z2212⟩,⟨(R u24 Z2856 24),Z7029,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4170 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1454,Z5300,Z1454,Z1454⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6120 u83 83),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3046,(R (R Z7581 u28 28) u83 83),Z3046,Z3046⟩⟩,⟨⟨(R Z561 u76 76),Z4354,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),Z5422,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z6434 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 Z3297 128),Z7846,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z992,(R (R Z5075 u14 14) u78 78),Z992,Z992⟩,⟨(R Z1868 u98 98),Z5620,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2719 113),Z6656,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R Z5992 u98 98),Z2242,Z2242⟩,⟨Z2946,Z7153,Z2946,Z2946⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4194,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1485 93),Z5321,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6182 u83 83),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3080,(R (R (R Z7689 u28 28) u98 98) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z724,Z4410,Z724,Z724⟩,⟨(R Z1733 u42 42),Z5477,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2589 49),(R Z6524 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R u128 Z3315 128)⟩,⟨⟨(R Z1039 u83 83),(R (R Z5093 u14 14) u78 78),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5676,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2764,Z6742,Z2764,Z2764⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1349,Z5207,Z1349,Z1349⟩,⟨(R u106 Z2279 106),Z6024,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2989 106),(R Z7356 u98 98),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4240,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1501 29),Z5358,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R Z6352 u83 83),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3097 128),(R (R Z7741 u98 98) u104 104),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1810 103),Z5527,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2649,(R Z6562 u98 98),Z2649,Z2649⟩,Z3353⟩,⟨⟨Z1120,(R (R Z5113 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u103 Z2029 103),Z5721,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2783,(R (R Z6840 u98 98) u104 104),Z2783,Z2783⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4142 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,Z5248,Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R Z6070 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3023,(R (R Z7523 u98 98) u104 104),Z3023,Z3023⟩⟩,⟨⟨Z512,Z4298,Z512,Z512⟩,⟨(R u29 Z1556 29),Z5381,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,(R Z7774 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z927,(R (R Z5057 u14 14) u78 78),Z927,Z927⟩,⟨Z1832,Z5572,Z1832,Z1832⟩,⟨Z2670,(R Z6604 u104 104),Z2670,Z2670⟩,Z3465⟩,⟨⟨(R u24 Z1155 24),(R (R Z5133 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 Z2166 106),Z5786,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2827 103),Z6876,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1214 24),(R (R Z5159 u14 14) u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2220,Z5956,Z2220,Z2220⟩,⟨(R u128 Z2868 128),(R Z7101 u83 83),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z247,(R (R Z4175 u14 14) u78 78),Z247,Z247⟩,⟨(R Z1465 u76 76),Z5307,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2383 45),Z6134,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3050,(R (R Z7590 u83 83) u98 98),Z3050,Z3050⟩⟩,⟨⟨(R u12 Z567 12),Z4366,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u128 Z1639 128),Z5450,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2553 113),(R Z6442 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u128 Z3301 128)⟩,⟨⟨Z999,(R (R Z5079 u14 14) u78 78),Z999,Z999⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5643,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2736,Z6664,Z2736,Z2736⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1317,(R (R Z5188 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2250,(R Z6000 u104 104),Z2250,Z2250⟩,⟨(R Z2972 u42 42),(R (R Z7240 u28 28) u104 104),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u72 Z332 72),Z4206,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1489 93),Z5329,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),(R Z6204 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3085 128),(R Z7698 u28 28),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4470,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1737 u42 42),Z5495,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2603 113),(R (R Z6538 u98 98) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3319⟩,⟨⟨(R u29 Z1044 29),(R (R Z5099 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5697,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2771,(R Z6795 u28 28),Z2771,Z2771⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4126 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1356,Z5219,Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z6036,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,(R Z7371 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z421 1),Z4250,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1507 29),Z5364,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R Z6364 u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7745 u98 98) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4600,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z5533,Z1820,Z1820⟩,⟨Z2653,Z6574,Z2653,Z2653⟩,Z3373⟩,⟨⟨Z1140,(R (R Z5117 u14 14) u78 78),Z1140,Z1140⟩,⟨Z2047,Z5740,Z2047,Z2047⟩,⟨Z2787,(R Z6848 u104 104),Z2787,Z2787⟩,Z3691⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4147 u14 14) u78 78),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1409,Z5262,Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z7534,Z3031,Z3031⟩⟩,⟨⟨(R u12 Z522 12),Z4308,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1566 29),Z5388,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R (R Z6410 u83 83) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3234 u64 64),(R Z7797 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z932,(R (R Z5061 u14 14) u78 78),Z932,Z932⟩,⟨Z1836,Z5577,Z1836,Z1836⟩,⟨Z2674,(R Z6612 u104 104),Z2674,Z2674⟩,Z3491⟩,⟨⟨Z1161,(R (R Z5137 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5809,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2831,(R Z6951 u104 104),Z2831,Z2831⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z5163 u14 14) u78 78),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨(R u49 Z2895 49),(R Z7130 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4180 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1472 29),Z5311,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2395 45),Z6142,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3055,(R (R Z7605 u83 83) u104 104),Z3055,Z3055⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4382,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5454,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2575,(R Z6500 u28 28),Z2575,Z2575⟩,(R u128 Z3305 128)⟩,⟨⟨(R u24 Z1008 24),(R (R Z5085 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5647,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,Z6678,Z2749,Z2749⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1330 u28 28),(R (R Z5192 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u12 Z2260 12),Z6008,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2978 106),(R Z7265 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4214,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1493 93),Z5335,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6252 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3089 128),(R (R Z7709 u28 28) u104 104),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4502,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1791 u39 39),Z5503,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6546 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3328⟩,⟨⟨(R u93 Z1082 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2020 103),Z5704,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2775,(R (R Z6810 u83 83) u104 104),Z2775,Z2775⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4131 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,Z5225,Z1360,Z1360⟩,⟨(R u45 Z2305 45),(R Z6050 u83 83),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3005,Z7379,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),Z4260,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1530 93),Z5371,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z6372 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7755 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z907,Z4616,Z907,Z907⟩,⟨Z1824,Z5541,Z1824,Z1824⟩,⟨Z2661,Z6582,Z2661,Z2661⟩,Z3385⟩,⟨⟨(R Z1144 u88 88),(R (R Z5123 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2107 u42 42),Z5749,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2810 u39 39),(R Z6856 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3719⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4152 u14 14) u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1440,Z5276,Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z6086,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3035,(R Z7542 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z551,Z4316,Z551,Z551⟩,⟨(R u93 Z1580 93),Z5407,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z6418 u83 83) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3244 128),(R Z7806 u104 104),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z944,(R (R Z5067 u14 14) u78 78),Z944,Z944⟩,⟨Z1843,Z5585,Z1843,Z1843⟩,⟨Z2678,(R Z6624 u104 104),Z2678,Z2678⟩,Z3498⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R (R Z5143 u14 14) u78 78),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5814,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2840,(R Z6995 u98 98),Z2840,Z2840⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1202 24),(R (R Z5148 u14 14) u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2209,Z5863,Z2209,Z2209⟩,⟨(R u24 Z2850 24),(R Z7011 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4166 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1448,Z5284,Z1448,Z1448⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6106,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3043,Z7559,Z3043,Z3043⟩⟩,⟨⟨Z558,Z4334,Z558,Z558⟩,⟨(R u93 Z1591 93),Z5416,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6428 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3294 128),Z7825,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z962,(R (R Z5072 u14 14) u78 78),Z962,Z962⟩,⟨(R (R Z1865 u98 98) u104 104),Z5604,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,(R Z5986 u28 28),Z2239,Z2239⟩,⟨(R u113 Z2934 113),(R Z7147 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,(R (R Z4187 u14 14) u78 78),Z300,Z300⟩,⟨(R u29 Z1478 29),Z5316,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6156,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7614 u83 83),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5469,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6516 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R u128 Z3312 128)⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R (R Z5090 u14 14) u78 78),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1943,Z5669,Z1943,Z1943⟩,⟨Z2757,(R Z6735 u83 83),Z2757,Z2757⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1344,Z5203,Z1344,Z1344⟩,⟨(R u106 Z2271 106),Z6018,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z2986 106),(R Z7312 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4229,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1498 93),Z5352,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6278,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3094,(R Z7735 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4550,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,⟨Z2646,(R Z6556 u98 98),Z2646,Z2646⟩,Z3341⟩,⟨⟨(R u24 Z1108 24),(R (R Z5110 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5714,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2780,(R Z6832 u28 28),Z2780,Z2780⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4137 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1383 u28 28),Z5234,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2316 109),(R Z6064 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,(R Z7494 u83 83),Z3012,Z3012⟩⟩,⟨⟨(R u106 Z495 106),Z4277,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1553,Z5378,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),(R Z7771 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z923,Z4684,Z923,Z923⟩,⟨Z1829,Z5555,Z1829,Z1829⟩,⟨Z2666,Z6594,Z2666,Z2666⟩,Z3460⟩,⟨⟨(R u24 Z1149 24),(R (R Z5128 u14 14) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2122 109),Z5780,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2821 103),Z6863,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1208 24),(R (R Z5154 u14 14) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2213,Z5871,Z2213,Z2213⟩,⟨(R u24 Z2859 24),(R Z7087 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4171 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1462 u76 76),Z5301,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6128 u28 28),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3047,(R (R Z7582 u28 28) u83 83),Z3047,Z3047⟩⟩,⟨⟨(R Z562 u76 76),Z4356,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),Z5427,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R Z6436 u83 83),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u128 Z3298 128)⟩,⟨⟨Z993,(R (R Z5076 u14 14) u78 78),Z993,Z993⟩,⟨(R Z1869 u104 104),Z5621,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2720 113),Z6658,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2247,Z5994,Z2247,Z2247⟩,⟨Z2959,Z7165,Z2959,Z2959⟩⟩,⟨⟨(R u72 Z328 72),Z4196,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1486 93),Z5323,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6192 u28 28),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3082,(R (R Z7690 u28 28) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R Z745 u16 16),Z4416,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1734 u42 42),Z5478,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2590 49),(R Z6528 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R u128 Z3316 128)⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R Z5096 u14 14) u78 78),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5677,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2768,(R Z6756 u104 104),Z2768,Z2768⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4122 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,Z5210,Z1353,Z1353⟩,⟨(R u106 Z2280 106),Z6030,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2990,(R Z7358 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨(R u29 Z1502 29),Z5360,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R Z6358 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3098,(R (R Z7742 u98 98) u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4578,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,Z5528,Z1815,Z1815⟩,⟨Z2650,(R Z6564 u98 98),Z2650,Z2650⟩,Z3357⟩,⟨⟨Z1128,(R (R Z5114 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2041,Z5722,Z2041,Z2041⟩,⟨Z2784,(R Z6841 u98 98),Z2784,Z2784⟩,Z3677⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z4143 u14 14) u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1402,Z5253,Z1402,Z1402⟩,⟨(R u109 Z2320 109),(R Z6072 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3026,(R Z7524 u98 98),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z513 12),Z4300,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1557 29),Z5384,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6394,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,Z7776,Z3211,Z3211⟩⟩,⟨⟨Z929,(R (R Z5058 u14 14) u78 78),Z929,Z929⟩,⟨Z1833,Z5573,Z1833,Z1833⟩,⟨Z2671,(R Z6606 u104 104),Z2671,Z2671⟩,Z3467⟩,⟨⟨(R u24 Z1156 24),(R (R Z5134 u14 14) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u106 Z2174 106),Z5787,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2828,Z6894,Z2828,Z2828⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1216 24),(R (R Z5160 u14 14) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2223,Z5958,Z2223,Z2223⟩,⟨(R u128 Z2871 128),(R (R Z7120 u28 28) u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4176 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1468 29),Z5308,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z6136,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3051,(R (R Z7591 u83 83) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z569 12),Z4374,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5451,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2555 113),(R Z6444 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u128 Z3302 128)⟩,⟨⟨(R u24 Z1001 24),(R (R Z5082 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1905 109),Z5644,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2737,Z6668,Z2737,Z2737⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1327,(R (R Z5189 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u12 Z2251 12),Z6002,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2973,(R (R Z7249 u98 98) u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4208,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1490 93),Z5330,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),Z6214,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3086,(R (R Z7705 u28 28) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z750,Z4474,Z750,Z750⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z6540 u98 98) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3325⟩,⟨⟨(R u93 Z1070 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),Z5698,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2772,(R Z6798 u104 104),Z2772,Z2772⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4127 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1357,Z5220,Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z6038,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,(R Z7372 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1509 29),Z5367,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7746 u98 98) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,Z4607,Z883,Z883⟩,⟨Z1821,Z5536,Z1821,Z1821⟩,⟨Z2654,Z6576,Z2654,Z2654⟩,Z3375⟩,⟨⟨Z1141,(R (R Z5118 u14 14) u78 78),Z1141,Z1141⟩,⟨(R (R Z2053 u8 8) u39 39),Z5742,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,Z6849,Z2796,Z2796⟩,Z3706⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4148 u14 14) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1410 u83 83),Z5268,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,(R Z7539 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z524,Z4310,Z524,Z524⟩,⟨(R u29 Z1567 29),Z5389,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R Z6412 u83 83) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3235 u64 64),(R Z7798 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z933,(R (R Z5062 u14 14) u78 78),Z933,Z933⟩,⟨Z1837,Z5578,Z1837,Z1837⟩,⟨Z2675,(R Z6614 u104 104),Z2675,Z2675⟩,Z3493⟩,⟨⟨Z1164,(R (R Z5138 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5811,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u103 Z2832 103),Z6952,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R (R Z5164 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨(R u49 Z2907 49),(R Z7131 u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4182 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1473 29),Z5312,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),Z6146,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3060,(R (R Z7606 u83 83) u104 104),Z3060,Z3060⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4384,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6504 u28 28) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u128 Z3307 128)⟩,⟨⟨Z1029,(R (R Z5086 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1924,Z5653,Z1924,Z1924⟩,⟨Z2750,Z6680,Z2750,Z2750⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1335,Z5193,Z1335,Z1335⟩,⟨(R u12 Z2261 12),Z6010,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2979,(R Z7266 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z344 103),Z4215,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1494 93),Z5339,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6254 u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 Z3090 128),(R Z7712 u28 28),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z776,Z4514,Z776,Z776⟩,⟨(R u103 Z1796 103),Z5505,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2626 u83 83),(R Z6548 u98 98),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3331⟩,⟨⟨(R u93 Z1083 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2021 103),Z5705,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2776,(R Z6811 u83 83),Z2776,Z2776⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4132 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1376,Z5226,Z1376,Z1376⟩,⟨(R u45 Z2312 45),(R Z6052 u83 83),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3006,Z7381,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),Z4262,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),Z5372,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6374,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R Z7757 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z908,Z4619,Z908,Z908⟩,⟨Z1825,Z5542,Z1825,Z1825⟩,⟨Z2662,Z6584,Z2662,Z2662⟩,Z3390⟩,⟨⟨(R Z1145 u88 88),(R (R Z5124 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5757,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2816 103),(R Z6857 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3722⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4154 u14 14) u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1441,Z5279,Z1441,Z1441⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨Z3037,(R Z7543 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z554,Z4318,Z554,Z554⟩,⟨(R u93 Z1581 93),Z5408,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z6420 u83 83) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3263,(R Z7808 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z957,(R (R Z5068 u14 14) u78 78),Z957,Z957⟩,⟨Z1852,Z5587,Z1852,Z1852⟩,⟨Z2679,Z6632,Z2679,Z2679⟩,Z3500⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R (R Z5144 u14 14) u78 78),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5815,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2841,(R Z7001 u104 104),Z2841,Z2841⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1203 24),(R (R Z5151 u14 14) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨Z2852,(R Z7014 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4167 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1450,Z5298,Z1450,Z1450⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,(R (R (R Z7578 u28 28) u83 83) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R Z559 u76 76),Z4336,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),Z5420,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z6430 u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3295 128),Z7835,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z989,(R (R Z5073 u14 14) u78 78),Z989,Z989⟩,⟨(R (R Z1866 u98 98) u104 104),Z5605,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2713 113),Z6644,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u93 Z1287 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,(R Z5988 u28 28),Z2240,Z2240⟩,⟨(R u113 Z2939 113),(R Z7148 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4188 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1483 29),Z5317,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),Z6178,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7625 u83 83),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4406,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5475,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6518 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R u128 Z3313 128)⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R (R Z5091 u14 14) u78 78),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1945,Z5671,Z1945,Z1945⟩,⟨Z2762,(R Z6738 u98 98),Z2762,Z2762⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1347,Z5205,Z1347,Z1347⟩,⟨Z2273,Z6020,Z2273,Z2273⟩,⟨Z2987,(R (R Z7345 u28 28) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4231,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1499 93),Z5353,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6288,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3095 128),(R Z7737 u98 98),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1808 103),Z5522,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,(R Z6558 u98 98),Z2647,Z2647⟩,Z3351⟩,⟨⟨(R u24 Z1111 24),(R (R Z5111 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5715,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2781,(R Z6833 u28 28),Z2781,Z2781⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4138 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1384 u28 28),Z5242,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3016,(R (R Z7514 u28 28) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u106 Z505 106),Z4280,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1554 29),Z5379,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3195 128),(R Z7772 u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z924,Z4690,Z924,Z924⟩,⟨Z1830,Z5557,Z1830,Z1830⟩,⟨Z2667,Z6596,Z2667,Z2667⟩,Z3462⟩,⟨⟨(R u24 Z1151 24),(R (R Z5129 u14 14) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2128 109),Z5783,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,Z6864,Z2822,Z2822⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1210 24),(R (R Z5155 u14 14) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2214,Z5872,Z2214,Z2214⟩,⟨(R Z2861 u64 64),(R (R Z7099 u83 83) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4172 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1463 u76 76),Z5302,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2363 109),(R Z6130 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3048,(R (R Z7588 u83 83) u98 98),Z3048,Z3048⟩⟩,⟨⟨(R Z563 u76 76),Z4358,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z6438 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u24 Z995 24),(R (R Z5077 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5622,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2731,Z6660,Z2731,Z2731⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1304,(R (R Z5186 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2248,Z5996,Z2248,Z2248⟩,⟨(R Z2969 u42 42),(R Z7180 u104 104),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u72 Z329 72),Z4198,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1487 93),Z5326,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R Z6194 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3083 128),(R (R Z7691 u28 28) u98 98),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4418,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1735,Z5480,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z6534 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3317⟩,⟨⟨(R Z1041 u88 88),(R (R Z5097 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1974 u104 104),Z5693,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2769,(R Z6771 u104 104),Z2769,Z2769⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4123 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1354,Z5213,Z1354,Z1354⟩,⟨(R u106 Z2282 106),Z6032,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2991 106),(R Z7362 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4244,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),Z5362,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R Z6360 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3102,(R (R Z7743 u98 98) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5529,Z1818,Z1818⟩,⟨Z2651,(R Z6570 u104 104),Z2651,Z2651⟩,Z3359⟩,⟨⟨Z1131,(R (R Z5115 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2042,Z5723,Z2042,Z2042⟩,⟨Z2785,(R Z6842 u98 98),Z2785,Z2785⟩,Z3689⟩⟩,⟨⟨⟨Z141,(R (R Z4144 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1407 u83 83),Z5254,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2321 109),Z6074,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3028,(R Z7525 u98 98),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z518 12),Z4304,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1564 29),Z5386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z6406 u28 28) u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3232 u64 64),Z7777,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z930,(R (R Z5059 u14 14) u78 78),Z930,Z930⟩,⟨Z1834,Z5574,Z1834,Z1834⟩,⟨Z2672,(R Z6608 u104 104),Z2672,Z2672⟩,Z3488⟩,⟨⟨(R u24 Z1158 24),(R (R Z5135 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 Z2175 106),Z5804,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2829 103),(R Z6921 u28 28),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1219 24),(R (R Z5161 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2224,Z5960,Z2224,Z2224⟩,⟨(R u128 Z2877 128),(R Z7128 u98 98),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4178 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1469 29),Z5309,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R Z6138 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3052,(R (R Z7597 u83 83) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z574 12),Z4378,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u80 Z1644 80),Z5452,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),(R (R Z6494 u28 28) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u24 Z1002 24),(R (R Z5083 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6674,Z2742,Z2742⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1328 u28 28),(R (R Z5190 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2252 12),Z6004,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u106 Z2975 106),(R Z7251 u98 98),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z334 72),Z4210,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1491 93),Z5331,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6218,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3087,(R (R Z7706 u28 28) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z755 80),Z4490,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1788 u39 39),Z5499,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6542 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3326⟩,⟨⟨(R u93 Z1076 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),Z5701,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2773,(R (R Z6807 u28 28) u83 83),Z2773,Z2773⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4128 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z5221,Z1358,Z1358⟩,⟨(R u45 Z2300 45),Z6046,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3000,(R Z7373 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),Z5368,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7748 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z894,Z4608,Z894,Z894⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨Z2659,Z6578,Z2659,Z2659⟩,Z3382⟩,⟨⟨(R Z1142 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5743,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2802,Z6850,Z2802,Z2802⟩,Z3716⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4150 u14 14) u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1411 u83 83),Z5273,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3033,(R Z7540 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z531,Z4312,Z531,Z531⟩,⟨(R u29 Z1568 29),Z5404,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z6414 u83 83),Z2522,Z2522⟩,⟨Z3237,(R Z7799 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z934,(R (R Z5063 u14 14) u78 78),Z934,Z934⟩,⟨Z1838,Z5580,Z1838,Z1838⟩,⟨Z2676,(R Z6616 u104 104),Z2676,Z2676⟩,Z3495⟩,⟨⟨Z1167,(R (R Z5139 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u106 Z2185 106),Z5812,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u103 Z2833 103),(R (R Z6993 u98 98) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z5976,Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R Z7137 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4183 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1475 29),Z5313,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),Z6148,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3066,(R (R Z7607 u83 83) u104 104),Z3066,Z3066⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4388,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6508 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R u128 Z3308 128)⟩,⟨⟨Z1030,(R (R Z5087 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1936,Z5657,Z1936,Z1936⟩,⟨Z2751,Z6682,Z2751,Z2751⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,Z5194,Z1341,Z1341⟩,⟨(R u12 Z2262 12),Z6012,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u106 Z2982 106),(R Z7267 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u103 Z345 103),Z4216,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1495 93),Z5340,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2468 80),Z6258,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3091 128),(R Z7725 u28 28),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4530,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u103 Z1797 103),Z5508,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R Z6550 u98 98),Z2628,Z2628⟩,Z3333⟩,⟨⟨Z1091,(R (R Z5105 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u103 Z2022 103),Z5707,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2777,(R (R Z6829 u28 28) u98 98),Z2777,Z2777⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4134 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z6058 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3007,Z7390,Z3007,Z3007⟩⟩,⟨⟨Z455,Z4266,Z455,Z455⟩,⟨(R u93 Z1533 93),Z5373,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6376,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3179 u64 64),(R Z7761 u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z920,Z4678,Z920,Z920⟩,⟨Z1826,Z5548,Z1826,Z1826⟩,⟨Z2663,Z6586,Z2663,Z2663⟩,Z3433⟩,⟨⟨Z1146,(R (R Z5125 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5758,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2817,(R Z6858 u104 104),Z2817,Z2817⟩,Z3724⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4155 u14 14) u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1443,Z5281,Z1443,Z1443⟩,⟨(R u45 Z2331 45),Z6090,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,(R Z7544 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z555,Z4322,Z555,Z555⟩,⟨(R u93 Z1582 93),Z5411,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R Z6422 u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3291 128),(R Z7810 u104 104),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z958,(R (R Z5069 u14 14) u78 78),Z958,Z958⟩,⟨Z1853,Z5593,Z1853,Z1853⟩,⟨Z2680,Z6634,Z2680,Z2680⟩,Z3501⟩,⟨⟨(R Z1198 u88 88),(R (R Z5145 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨Z2843,Z7004,Z2843,Z2843⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3816,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 Z1205 24),(R (R Z5152 u14 14) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2211,Z5865,Z2211,Z2211⟩,⟨(R u24 Z2853 24),Z7017,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4168 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1452,Z5299,Z1452,Z1452⟩,⟨(R u109 Z2358 109),(R Z6118 u83 83),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3045,(R (R (R Z7580 u28 28) u83 83) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z560 u76 76),Z4346,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),Z5421,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z6432 u83 83),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3296 128),Z7844,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5074 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5613,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2714 113),Z6654,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,(R Z5990 u98 98),Z2241,Z2241⟩,⟨Z2942,Z7152,Z2942,Z2942⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4192,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1484 93),Z5318,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3079 128),(R (R Z7688 u28 28) u98 98),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4408,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6520 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R u128 Z3314 128)⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R Z5092 u14 14) u78 78),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1948,Z5674,Z1948,Z1948⟩,⟨Z2763,Z6741,Z2763,Z2763⟩,Z3618⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3885,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1348,Z5206,Z1348,Z1348⟩,⟨Z2276,Z6022,Z2276,Z2276⟩,⟨(R u106 Z2988 106),(R (R Z7354 u98 98) u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4239,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6350 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3096 128),(R Z7738 u98 98),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4567,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1809 103),Z5523,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2648,(R Z6560 u98 98),Z2648,Z2648⟩,Z3352⟩,⟨⟨Z1114,(R (R Z5112 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R u103 Z2028 103) u104 104),Z5716,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2782,(R Z6839 u98 98),Z2782,Z2782⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4139 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1385 u28 28),Z5246,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,(R Z7516 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4294,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1555 29),Z5380,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3196 128),(R Z7773 u104 104),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z926,Z4716,Z926,Z926⟩,⟨Z1831,Z5558,Z1831,Z1831⟩,⟨Z2669,(R Z6602 u104 104),Z2669,Z2669⟩,Z3463⟩,⟨⟨(R u24 Z1154 24),(R (R Z5132 u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 Z2165 106),Z5785,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2823 103),Z6867,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1212 24),(R (R Z5156 u14 14) u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨Z2867,(R Z7100 u83 83),Z2867,Z2867⟩⟩,⟨⟨Z244,(R (R Z4174 u14 14) u78 78),Z244,Z244⟩,⟨(R Z1464 u76 76),Z5303,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2382,(R Z6132 u98 98),Z2382,Z2382⟩,⟨Z3049,(R (R (R Z7589 u83 83) u98 98) u104 104),Z3049,Z3049⟩⟩,⟨⟨Z564,Z4364,Z564,Z564⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5440,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6440 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u24 Z996 24),(R (R Z5078 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨Z2734,Z6662,Z2734,Z2734⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,(R (R Z5187 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u12 Z2249 12),(R Z5998 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2970 u42 42),(R Z7207 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4200,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1488 93),Z5328,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R Z6202 u104 104),Z2435,Z2435⟩,⟨(R u128 Z3084 128),(R (R Z7697 u28 28) u104 104),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4420,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1736 u42 42),Z5494,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2602 113),(R Z6536 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3318⟩,⟨⟨Z1042,(R (R Z5098 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1975 u98 98),Z5696,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2770,Z6772,Z2770,Z2770⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4124 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨(R Z2293 u76 76),Z6034,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2992 106),(R Z7370 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4248,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1505 29),Z5363,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R Z6362 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7744 u98 98) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4599,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨Z2652,(R Z6572 u104 104),Z2652,Z2652⟩,Z3372⟩,⟨⟨Z1139,(R (R Z5116 u14 14) u78 78),Z1139,Z1139⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨Z2786,(R Z6845 u98 98),Z2786,Z2786⟩,Z3690⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4146 u14 14) u78 78),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1408 u83 83),Z5256,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2322 109),Z6076,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3029,(R Z7531 u104 104),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z519 12),Z4306,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1565 29),Z5387,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R Z6408 u28 28) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3233 u64 64),Z7789,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z931,(R (R Z5060 u14 14) u78 78),Z931,Z931⟩,⟨Z1835,Z5575,Z1835,Z1835⟩,⟨Z2673,(R Z6610 u104 104),Z2673,Z2673⟩,Z3489⟩,⟨⟨Z1160,(R (R Z5136 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u106 Z2178 106),Z5807,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u103 Z2830 103),Z6950,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5162 u14 14) u78 78),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2225,Z5966,Z2225,Z2225⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7129 u98 98) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4179 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1471 29),Z5310,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2394 45),(R Z6140 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,(R Z7598 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z580 12),Z4380,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5453,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R Z2574 u98 98),(R (R Z6496 u28 28) u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩,(R u128 Z3304 128)⟩,⟨⟨Z1005,(R (R Z5084 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5646,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,Z6676,Z2748,Z2748⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1329 u28 28),(R (R Z5191 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2259,Z6006,Z2259,Z2259⟩,⟨Z2976,(R Z7257 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4212,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1492 93),Z5334,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6242 u83 83),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3088,(R (R Z7707 u28 28) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u80 Z756 80),Z4491,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1789,Z5501,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z6544 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3327⟩,⟨⟨(R u93 Z1077 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),Z5702,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2774,(R (R Z6808 u83 83) u98 98),Z2774,Z2774⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4130 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1359,Z5223,Z1359,Z1359⟩,⟨(R u45 Z2302 45),Z6048,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3004,(R Z7374 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z441 65),Z4258,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1528 93),Z5370,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6370 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7749 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z906,Z4615,Z906,Z906⟩,⟨Z1823,Z5540,Z1823,Z1823⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,Z3384⟩,⟨⟨(R Z1143 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,Z5747,Z2083,Z2083⟩,⟨Z2809,Z6853,Z2809,Z2809⟩,Z3718⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4151 u14 14) u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1412 u83 83),Z5274,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3034,(R Z7541 u104 104),Z3034,Z3034⟩⟩,⟨⟨Z550,Z4314,Z550,Z550⟩,⟨(R u29 Z1569 29),Z5405,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R Z6416 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3242 128),(R Z7801 u104 104),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z941,(R (R Z5064 u14 14) u78 78),Z941,Z941⟩,⟨Z1839,Z5583,Z1839,Z1839⟩,⟨Z2677,(R Z6620 u104 104),Z2677,Z2677⟩,Z3496⟩,⟨⟨(R (R Z1195 u83 83) u88 88),(R (R Z5142 u14 14) u78 78),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5813,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2835,(R Z6994 u98 98),Z2835,Z2835⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3856,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1278,(R (R Z5179 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2237,(R Z5978 u83 83),Z2237,Z2237⟩,⟨(R u113 Z2927 113),(R Z7145 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,(R (R Z4184 u14 14) u78 78),Z292,Z292⟩,⟨(R u29 Z1476 29),Z5314,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6150,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3073 u64 64),(R (R Z7608 u83 83) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4398,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6512 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R u128 Z3309 128)⟩,⟨⟨Z1031,(R (R Z5088 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1937,Z5659,Z1937,Z1937⟩,⟨Z2752,Z6696,Z2752,Z2752⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1342,Z5195,Z1342,Z1342⟩,⟨(R u106 Z2269 106),Z6014,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2984 106),Z7285,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u103 Z346 103),Z4219,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1496 93),Z5341,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6262 u104 104),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3092,(R (R Z7733 u98 98) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4538,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u103 Z1798 103),Z5510,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2633,(R Z6552 u98 98),Z2633,Z2633⟩,Z3335⟩,⟨⟨Z1095,(R (R Z5106 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R u103 Z2024 103) u104 104),Z5708,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2778,(R Z6830 u28 28),Z2778,Z2778⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4135 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1381 u28 28),Z5231,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6060 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,(R (R Z7490 u28 28) u83 83),Z3009,Z3009⟩⟩,⟨⟨Z459,Z4272,Z459,Z459⟩,⟨(R u93 Z1535 93),Z5376,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6378,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),(R Z7769 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z921,Z4679,Z921,Z921⟩,⟨Z1827,Z5550,Z1827,Z1827⟩,⟨Z2664,Z6588,Z2664,Z2664⟩,Z3434⟩,⟨⟨(R Z1147 u88 88),(R (R Z5126 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5774,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2819 103),(R Z6860 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3733⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4156 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1444,Z5282,Z1444,Z1444⟩,⟨(R u45 Z2332 45),Z6092,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3041,Z7546,Z3041,Z3041⟩⟩,⟨⟨Z556,Z4326,Z556,Z556⟩,⟨(R u93 Z1583 93),Z5412,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),(R Z6424 u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3292 128),(R Z7813 u104 104),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z959,(R (R Z5070 u14 14) u78 78),Z959,Z959⟩,⟨Z1854,Z5594,Z1854,Z1854⟩,⟨Z2681,Z6636,Z2681,Z2681⟩,Z3505⟩,⟨⟨(R (R Z1199 u83 83) u88 88),(R (R Z5146 u14 14) u78 78),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2197,Z5857,Z2197,Z2197⟩,⟨(R u24 Z2844 24),(R Z7009 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33562 ok33562)
