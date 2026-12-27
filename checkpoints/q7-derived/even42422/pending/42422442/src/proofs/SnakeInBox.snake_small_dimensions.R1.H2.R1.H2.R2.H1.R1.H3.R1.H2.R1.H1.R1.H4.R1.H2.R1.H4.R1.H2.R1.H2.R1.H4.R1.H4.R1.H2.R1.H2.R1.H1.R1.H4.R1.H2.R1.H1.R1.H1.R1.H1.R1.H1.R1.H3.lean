import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 7084369458605781860368) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 1130531059214909452) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 17181016076) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926082057) (lf 878307490923020316) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664260774) (lf 918820090991181852) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449665551) (lf 262171) (lf 7449665551) (lf 7449665551)) (node (lf 13724904574675183108148) (lf 828744798566613014) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1140973581) (lf 13087244328) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 1130531062973005892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067201) (lf 91270471270436) (lf 17249067201) (lf 17249067201))) (node (node (lf 100615582834823) (lf 1008918479804039244) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685058205) (lf 963875879145439276) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 747672307484590088) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 135253084520516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 10200907800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 891797947900542990) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 8781388847497343172622) (lf 15906726091) (lf 15906726091))) (node (node (lf 900799099506311300) (lf 1335336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020234769) (lf 12214255656) (lf 3020234769) (lf 3020234769)) (node (lf 6510223437) (lf 16845668388) (lf 6510223437) (lf 6510223437)) (node (lf 17114783927) (lf 130851950936086) (lf 17114783927) (lf 17114783927))) (node (node (lf 79724123619464) (lf 13087244332) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558553) (lf 139652339056726) (lf 35737953558553) (lf 35737953558553)) (node (lf 778315) (lf 1071965573368102982) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301641) (lf 139646433460291) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568160) (lf 954862085371232308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827427) (lf 1153011673687425032) (lf 827427) (lf 827427)) (node (lf 3490125) (lf 9003056051943247773766) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 1144021517400522768) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 7084360455804573614104) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 828747553519894548) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906668748) (lf 82473304375316) (lf 15906668748) (lf 15906668748))) (node (node (lf 42334217707533) (lf 13423370312) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 14362001452) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 936839992360697894) (lf 14430150867) (lf 14430150867)) (node (lf 17248886969) (lf 1062940778772611104) (lf 17248886969) (lf 17248886969))) (node (node (lf 46732801155093) (lf 100063880175670) (lf 46732801155093) (lf 46732801155093)) (node (lf 864792845495992472) (lf 864786790262095912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 15570108443) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 108862791794726) (lf 3277079) (lf 3277079))) (node (node (lf 101165338624136) (lf 7822122127965194256400) (lf 101165338624136) (lf 101165338624136)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 129751499767816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440987) (lf 135255500439656) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4765048839) (lf 1008913529116033048) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981793255562) (lf 109961632350236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306960629957) (lf 891797948437413910) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 107762072190996) (lf 7449976937) (lf 7449976937))) (node (node (lf 918820095354028164) (lf 17047249022) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 936849887965347896) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675347516) (lf 1062963868517138464) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117108525670533) (lf 1144021520621748288) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 1008911876090232872) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1108013062084804712) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 130854232637496) (lf 3260711) (lf 3260711))) (node (node (lf 18143888220177) (lf 783705503087001616) (lf 18143888220177) (lf 18143888220177)) (node (lf 8412670170696942895236) (lf 1130534357481406472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1071933684510359564) (lf 15906676901) (lf 15906676901)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 864770301614358544) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 1098963530625744908) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1153051256375050252) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869319544422404) (lf 918841536836894748) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959233624260750) (lf 7527082315773431414812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 138004279394336) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 7305649325995941199894) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957263) (lf 98966985670700) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 117661166649416) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130534361507938372) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 1153012775078117412) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145159) (lf 1144026468625399884) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523358271) (lf 918844280247222316) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457250336) (lf 936823494652723208) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342661) (lf 8781713136357328388164) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 89619861700624) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 105563317338136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 10403037198) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 1335340) (lf 1006739467) (lf 1006739467)) (node (lf 368657) (lf 14227767336) (lf 368657) (lf 368657)) (node (lf 53331750363153) (lf 1130533259848810532) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310421719) (lf 1153051257046138902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114358941221000) (lf 918829992434565166) (lf 114358941221000) (lf 114358941221000)) (node (lf 11511025036863824265240) (lf 95660598984744) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 1130538759688732742) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 17181212708) (lf 3326217) (lf 3326217))) (node (node (lf 31338296188937) (lf 684626310882066448) (lf 31338296188937) (lf 31338296188937)) (node (lf 140750441922748) (lf 7896161332227578953792) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (node (lf 3539279) (lf 1153052359779008582) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 864774699660869656) (lf 2751766537) (lf 2751766537)) (node (lf 100344237589254090412032012) (lf 1130512368053829652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1040495) (lf 9932374036) (lf 1040495) (lf 1040495))) (node (node (lf 81000834017453136398098436) (lf 14227767363) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 1130531060959739942) (lf 16309182611) (lf 16309182611)) (node (lf 135256306679992) (lf 1044936275599491104) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 99516071190675) (lf 918839882200670272) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 1144009971319816232) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 16846258284) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 129753513033766) (lf 3490077) (lf 3490077))) (node (node (lf 1269907) (lf 95667175669776) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 891797947497889800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 17180983304) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 135255768875116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 123155772080156) (lf 7315234829) (lf 7315234829)) (node (lf 8117504253868195217548) (lf 16845553686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909417) (lf 114359142055956) (lf 909417) (lf 909417))) (node (node (lf 9961448974183116652550) (lf 107214061027368) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 1130531062167699512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 15972810784) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957885309074) (lf 954873077803057219) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548349) (lf 963880277192015912) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 630578716770140168) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 8781695115361749106744) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777233) (lf 79173159026704) (lf 53328528777233) (lf 53328528777233)) (node (lf 6912811079) (lf 698140415009931276) (lf 6912811079) (lf 6912811079)) (node (lf 9003074085041038983332) (lf 8707610877302113878028) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 98967120789636) (lf 702645107438092312) (lf 98967120789636) (lf 98967120789636)) (node (lf 12101424440460528091144) (lf 698140415144149006) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 891790796242812942) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499207) (lf 963877533110681628) (lf 110510650499207) (lf 110510650499207)) (node (lf 385069) (lf 7527172387765978988572) (lf 385069) (lf 385069)) (node (lf 5436448785) (lf 747687708499165220) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 101165136543766) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5435957261) (lf 105557613084716) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 1130517868967493702) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 8707691955289546227748) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 1008922877850550356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575599) (lf 7896026214343152943150) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 1071931485487104008) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293511) (lf 114362497499206) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 1062934733740933134) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389500973) (lf 135249460641806) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 12080144436) (lf 13624254603) (lf 13624254603)) (node (lf 532497) (lf 17046683688) (lf 532497) (lf 532497)) (node (lf 123709085556881) (lf 1130538757407031332) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896681) (lf 11006148640) (lf 16577896681) (lf 16577896681))) (node (node (lf 14161191059) (lf 954862087988478004) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 109955994976296) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 16846028880) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 8781713118765142343716) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 7822104113566684741648) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 954875279510765644) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3473749) (lf 134154378182736) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1543577607) (lf 810737553325326360) (lf 1543577607) (lf 1543577607)) (node (lf 57727112224777) (lf 918817895189413912) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 1044920335634071572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 90169885884436) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1098969578946330662) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024123) (lf 1062957271447273504) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283283) (lf 954870336271843392) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 954862082686615592) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 16846323828) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 9003074048749571244070) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 109960827043856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 10402988040) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1153051256106614792) (lf 7852564517) (lf 7852564517)) (node (lf 3473761) (lf 17181884534) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 107212853018652) (lf 11208417415) (lf 11208417415)) (node (lf 4228243495) (lf 783712100156768284) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 1130537656955863062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893009) (lf 130851816718356) (lf 893009) (lf 893009))) (node (node (lf 79174434898054) (lf 109962102112296) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 891820488761327684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 115457101795695841518534718) (lf 1071984262045827104) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 109964250021960) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1144009971319816236) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 666607513789169672) (lf 8523604055) (lf 8523604055)) (node (lf 3277113) (lf 9002902928456405270596) (lf 3277113) (lf 3277113))) (node (node (lf 53330676293657) (lf 954842291477250064) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035945575462789314) (lf 747682759690207244) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 8707745985290935238668) (lf 7047274535) (lf 7047274535)) (lf 3162487)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 7379400274593406222360) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 1130494775464869902) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 1071934784021987342) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187370117) (lf 85770229014556) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362461201) (lf 954848891231698972) (lf 4362461201) (lf 4362461201)) (node (lf 794705) (lf 882795697320525860) (lf 794705) (lf 794705)) (node (lf 16577880279) (lf 114359276273686) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724190736521) (lf 116561319460908) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 123159530176596) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1044943975603830854) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 108862657576996) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 1008923977362178134) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325167) (lf 7822284277342989189172) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668560) (lf 90169080578056) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375437) (lf 134153707094086) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 954870333050617872) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 810731499300388888) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 1130538755930636302) (lf 13758980235) (lf 13758980235)) (node (lf 15906717924) (lf 1153051256509267982) (lf 15906717924) (lf 15906717924))) (node (node (lf 24740957888523) (lf 12886237248) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308936883) (lf 12885426220) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734800) (lf 882796796832153638) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577798329) (lf 1098968476816801824) (lf 16577798329) (lf 16577798329))) (node (node (lf 15944596496403) (lf 98966986260532) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288703129) (lf 123151745122344) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 1130533262801600592) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 8560118003799113007142) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 6641530507245635469328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1614019) (lf 2056219) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315)) (node (lf 3473751) (lf 8781695128555888640080) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2617368583) (lf 918823944382414872) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 95667980976156) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510062301381) (lf 1130538756333289492) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 8560036929110215540756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 702640716170477700) (lf 1015875) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916265447573) (lf 11677958190) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544200348022960848916) (lf 140748629696550) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 1071965570347876384) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190661) (lf 105561438314560) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 100063880069160) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 2097403) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 8560226100085774745656) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 123154966773776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1130531058946473992) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 81373255860236) (lf 15638241477) (lf 15638241477)) (node (lf 3162467) (lf 1153052362329145452) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40133852209159) (lf 810737553593761820) (lf 40133852209159) (lf 40133852209159)) (node (lf 61026049777679) (lf 918820090991149084) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747471) (lf 107762541953056) (lf 7449747471) (lf 7449747471)) (node (lf 9224480056519836713138) (lf 9003074038853966594068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 117660831105064) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424633159703) (lf 109964048269376) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 13153894427) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099733975230) (lf 140753461166112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256632912558071889926) (lf 954875284275494988) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8389107757) (lf 864791188308672556) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 9002677715489687502856) (lf 17114587351) (lf 17114587351)) (node (lf 3375425) (lf 127556503011396) (lf 3375425) (lf 3375425))) (node (node (lf 10625756967207516176400) (lf 7379481334988652527632) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1035945575395639430) (lf 936833944040112140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 8560226075896518934540) (lf 7986798631) (lf 7986798631)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 7527136352371890192400) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 1062934733606715404) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 8707908114877520871436) (lf 15638257831) (lf 15638257831))) (node (node (lf 79790579942186610048679940) (lf 900805692213452828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071952929991475342) (lf 7084333436405832597532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879407054918) (lf 1269792) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662549) (lf 936831191234117654) (lf 16443662549) (lf 16443662549))) (node (node (lf 18143082831881) (lf 139651063988264) (lf 18143082831881) (lf 18143082831881)) (node (lf 135802102669479) (lf 12885917760) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1062957274601717828) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358772929) (lf 8560036937906308562980) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118207768879239) (lf 112158508154947) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564735) (lf 1008911876090232876) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 828737101985218568) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195205) (lf 17181474884) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 95667712540696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 1130512367651176462) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 101164599672846) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 548904) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 368681) (lf 12885426216) (lf 368681) (lf 368681)) (node (lf 53331750395921) (lf 1044925283906158628) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 135249997512726) (lf 16577781975) (lf 16577781975))) (node (node (lf 936828446616682632) (lf 139648916504620) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772715033) (lf 15033401440) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 1130534361642156102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 129753378816036) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 139651063988348) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197728441) (lf 7379562420672666271798) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 6789149491433807593480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359055) (lf 1153049061244076102) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074117765) (lf 734172511369134104) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 7379508360984463310872) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 1130504671472320532) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 738671705165398036) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 13691543628) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 15033172012) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 11141341222) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134952) (lf 1071947978161569824) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 46731190509573) (lf 1144021519950659638) (lf 46731190509573) (lf 46731190509573)) (node (lf 516157) (lf 900815587817930792) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 15570526312) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 114360350015526) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 9371648630159615164432) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 747682759421771784) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 17181769832) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 89620399226904) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 112160655638556) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1130512368188047382) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 8560172037099036901396) (lf 7449976913) (lf 7449976913))) (node (node (lf 918820095555379332) (lf 10939105320) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 12349300792) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675216444) (lf 1071971067906097184) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 117110136348821) (lf 918844280247222307) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 1144019866924613672) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1130534364192292972) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 134152767569976) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 810727101253877776) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172895966150788) (lf 140747891343368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7305649320498383061004) (lf 16443547845) (lf 16443547845)) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 918813497142902800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 1107970729880502284) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1153052355886694412) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869320014209030) (lf 954852741669879836) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154485289) (lf 810733703155580956) (lf 3154485289) (lf 3154485289)) (node (lf 5436448841) (lf 138004547862560) (lf 5436448841) (lf 5436448841)) (node (lf 16443416757) (lf 90170020102166) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143082815497) (lf 107214463729708) (lf 18143082815497) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 13422788680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1098986071620747332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3187075) (lf 7305739405685070168100) (lf 3187075) (lf 3187075))) (node (node (lf 819738705199775878) (lf 963886874261880899) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341879) (lf 954875276826345516) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323032608) (lf 9127067656) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162439) (lf 9003074065242245660740) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 79169333854224) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 109961363914776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560226109437932765320) (lf 16845488142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501035) (lf 127552879132686) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033271307) (lf 548908) (lf 5033271307) (lf 5033271307)) (node (lf 4362412049) (lf 14362001448) (lf 4362412049) (lf 4362412049)) (node (lf 6510223377) (lf 1071946881670430756) (lf 6510223377) (lf 6510223377)) (node (lf 140204310192311) (lf 1153052356557783062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675923) (lf 864790095440904244) (lf 1543675923) (lf 1543675923)) (node (lf 11511056563710483300376) (lf 98959536521256) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056413) (lf 140754334302278) (lf 2056413) (lf 2056413)) (node (lf 3490059) (lf 8707908128071660404772) (lf 3490059) (lf 3490059))) (node (node (lf 10330320810210796666888) (lf 684626311150501904) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 140750441922744) (lf 954868682440998976) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 8707610875103090622472) (lf 1876163) (lf 1876163)) (node (lf 3375445) (lf 127557308317776) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 89620398538776) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 7822320290746845429784) (lf 7046766629) (lf 7046766629)) (node (lf 100344827885064449117683724) (lf 936833944576983060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 1071938082556870676) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321394720907) (lf 14228676692) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1062940781927301158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999036600) (lf 936856480001851424) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 117108257235091) (lf 918841539252813888) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548467) (lf 819754091852234792) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 15973179502) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 135251071254566) (lf 3522845) (lf 3522845))) (node (node (lf 1269899) (lf 98965710602256) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 1130512367248523272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8707908112678497615880) (lf 7315693637) (lf 7315693637)) (node (lf 3375457) (lf 17181802604) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 10469998620) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1044920335768289302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909393) (lf 8560226080294565445652) (lf 909393) (lf 909393))) (node (node (lf 96216999387275) (lf 98966985670696) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 1071957876786708536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544902529118) (lf 16375513120) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7822230218758660702340) (lf 1008916280780783688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575925) (lf 109959484866600) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 8707493781512778776584) (lf 794719) (lf 794719)) (node (lf 3506487) (lf 8781713129760258621496) (lf 3506487) (lf 3506487))) (node (node (lf 53330676293661) (lf 783705503087034384) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912925767) (lf 85221546655756) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 125356406513826) (lf 702645107706527768) (lf 125356406513826) (lf 125356406513826)) (node (lf 114912455614661) (lf 85221680873486) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 936826793187606542) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187370119) (lf 1008895937198424092) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362461225) (lf 7822320292945868685340) (lf 4362461225) (lf 4362461225)) (node (lf 6510223433) (lf 1130494776941264932) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390102) (lf 107762206408726) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 2214731785) (lf 109955995164716) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 13691224140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 13288128539) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443))) (node (node (lf 963870386017198214) (lf 116556554731587) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114341567) (lf 9371810776238875213870) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 1098953083653980168) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342663) (lf 127556637229126) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 2483200005) (lf 2483200005)) (node (lf 2751782949) (lf 123155503644696) (lf 2751782949) (lf 2751782949)) (node (lf 630859) (lf 1130533258372415502) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 17181032462) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 11677319212) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 140748495478820) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896633) (lf 1044925280483049504) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161207443) (lf 963877534721294388) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 112155286667304) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 1044949473161969744) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 9003074047650059616292) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 85771570872336) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 1144026463994871884) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 8707691939896383438856) (lf 1892547) (lf 1892547)) (node (lf 3359063) (lf 135253889826896) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 864780748853870616) (lf 2617319431) (lf 2617319431)) (node (lf 3825541129) (lf 9371864807339775852568) (lf 3825541129) (lf 3825541129)) (node (lf 114912724082885) (lf 1130531059751780372) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 9002749779680795328532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112709673787525) (lf 15033172035) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025196665124454420) (lf 116559910174766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135158293) (lf 1130537658029604902) (lf 64327135158293) (lf 64327135158293)) (node (lf 1040507) (lf 936857579513495584) (lf 1040507) (lf 1040507))) (node (node (lf 86321931657349) (lf 963877535526600768) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 864791188308672552) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 16510050422) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 112159850332176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 9127813128) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1153052355618258952) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 8781713156148537688168) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 89620667007004) (lf 13355901063) (lf 13355901063)) (node (lf 3154436111) (lf 810733698323644444) (lf 3154436111) (lf 3154436111)) (node (lf 6376005703) (lf 1130538756467507222) (lf 6376005703) (lf 6376005703)) (node (lf 860241) (lf 135249863294996) (lf 860241) (lf 860241))) (node (node (lf 783705509597364358) (lf 112161125400616) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508519) (lf 123157516910646) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 1130512371275055172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358953199) (lf 1071986461069115424) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 30238247673875) (lf 1144024264971190339) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094074909) (lf 918833285130780716) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 6789068426640514777096) (lf 1040479) (lf 1040479)) (node (lf 3506491) (lf 114362363281476) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293649) (lf 79173159059472) (lf 53330676293649) (lf 53330676293649)) (node (lf 963880284776317062) (lf 882790748511567884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 108861046964236) (lf 7449927751) (lf 7449927751)) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 117660831105059) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 7526974227183351070744) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 828747553117241358) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 140747018076174) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110511187435657) (lf 107212853706780) (lf 110511187435657) (lf 110511187435657)) (node (lf 532527) (lf 1144000075715805212) (lf 532527) (lf 532527)) (node (lf 6510223377) (lf 891802896575283236) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 8560226081394077073430) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059469) (lf 123156241842220) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772813353) (lf 14228095060) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 1130531063107223622) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 8560181053094384680996) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 117660831416406) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 8560027915313891016712) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391821) (lf 135253218738246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 1008913528579162128) (lf 10000343173) (lf 10000343173)) (node (lf 3825541159) (lf 864774695634141208) (lf 3825541159) (lf 3825541159)) (node (lf 1053954476615417994) (lf 738675560972320788) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833233612) (lf 1153052356020912142) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 42333143932939) (lf 12885450816) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282388627) (lf 13422362668) (lf 12282388627) (lf 12282388627)) (node (lf 123159329702032) (lf 1130511269750145062) (lf 123159329702032) (lf 123159329702032)) (node (lf 17248985321) (lf 140748494503968) (lf 17248985321) (lf 17248985321))) (node (node (lf 46731190509587) (lf 963877534855512118) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 8321859624) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1071971070926241872) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 8707691956389057855526) (lf 3244303) (lf 3244303))) (node (node (lf 84122707067016) (lf 6715317483540607893520) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 130852286586990) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 114358336749576) (lf 1925283) (lf 1925283)) (node (lf 3490135) (lf 8781713142954398154832) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764852231) (lf 918817891968114712) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 98966515908636) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 738675561106538518) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 9002758786880050085908) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7526974222789667537028) (lf 1597564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973625493) (lf 139649654702126) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 882806692436803640) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056435) (lf 140750776483872) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235077) (lf 107215269625920) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 900825483422728232) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1062977065811017832) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 8781587028970692018232) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873428) (lf 9664692240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670172896167502018) (lf 1062934733338279944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 738667307118886924) (lf 15638241445) (lf 15638241445)) (lf 3195235))) (node (node (node (lf 40133852209157) (lf 878300893853155356) (lf 40133852209157) (lf 40133852209157)) (node (lf 131403384971431) (lf 954848888546983964) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698375) (lf 108862053597216) (lf 7449698375) (lf 7449698375)) (node (lf 2007157) (lf 1153051256911921172) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 123156241842216) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 112163071557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 13154607172) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099197104318) (lf 140753863868448) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84023517546404981246148614) (lf 963882483530252364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107741) (lf 900825483422728236) (lf 8389107741) (lf 8389107741)) (node (lf 139653010940118) (lf 6789077433839769534472) (lf 139653010940118) (lf 139653010940118)) (node (lf 3408193) (lf 129755526299716) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 9371729694952907980816) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 10403020812) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 8707800028486463782924) (lf 6912794663) (lf 6912794663)) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 7822284257551779889168) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 1130533258238197772) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1153049057351761932) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760533807327459983364) (lf 900827138327379996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071961176664260750) (lf 7084360458003596869660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879407054862) (lf 2056224) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662517) (lf 10066591766) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973577) (lf 95668450738220) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 139650862661696) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1130533261996294212) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 8707610890496253411364) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782161559) (lf 112163273277516) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592311) (lf 105561438289964) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348640) (lf 882780298318970888) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227973) (lf 8707908145663846449220) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 13087408144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 98966247473176) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035209) (lf 936833944174329870) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 107761669537806) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803498022609030) (lf 1597480) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4362444817) (lf 13422362664) (lf 4362444817) (lf 4362444817)) (node (lf 5436448785) (lf 1130531060825522212) (lf 5436448785) (lf 5436448785)) (node (lf 16577781943) (lf 17181098006) (lf 16577781943) (lf 16577781943))) (node (node (lf 114358941237388) (lf 139651063988268) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737953542169) (lf 139653010145376) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 1098987171132375110) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 130852890460196) (lf 3227913) (lf 3227913))) (node (node (lf 31338296188949) (lf 5756068777307456864272) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115624304824) (lf 7527136373262611120182) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581)) (node (lf 3408207) (lf 8781713137456840015942) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7527082313574408159256) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (node (lf 909419) (lf 828743699054985236) (lf 909419) (lf 909419))) (node (node (lf 80999653353768227677749252) (lf 13690830915) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 1015852) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 16845684774) (lf 16309215443) (lf 16309215443)) (node (lf 1153056760913526968) (lf 936849882931986464) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 46732801187861) (lf 900825489529700416) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 918829986595848232) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 16846225512) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 8560226090190170095654) (lf 3391773) (lf 3391773))) (node (node (lf 237595) (lf 9664004112) (lf 237595) (lf 237595)) (node (lf 97926090784102505085681668) (lf 828747552714588168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 134149546344456) (lf 7852597349) (lf 7852597349)) (node (lf 3490139) (lf 130857722298476) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 107212585271320) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 116558702215196) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 10066550806) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 108861583835156) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 13086588968) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 117659824472116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 16845832248) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050138345532) (lf 15570108448) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6641530511650192507012) (lf 918844288233209928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056347) (lf 918844280247222312) (lf 2056347) (lf 2056347)) (node (lf 1008927826794610844) (lf 1099009161364930670) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326247) (lf 135252279214136) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777241) (lf 864770297587630096) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 698136016963354636) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 90169349013516) (lf 16443547813) (lf 16443547813)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1143993478646038544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 140747891376140) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 82472901722126) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869320014209028) (lf 954848888547205148) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4362461229) (lf 7822284264148849655836) (lf 4362461229) (lf 4362461229)) (node (lf 6510223437) (lf 130852286480416) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 91269531746326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1140957193) (lf 100066497314860) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 140750642962500) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 101166076067876) (lf 3195139) (lf 3195139))) (node (node (lf 963853893275631750) (lf 963886881576763476) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 1144026463994478636) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 1044909887320227848) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 1153051260133146692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 107212047745040) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 112160387203096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 1044920335231418382) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501029) (lf 129751902421006) (lf 8389501029) (lf 8389501029))) (node (node (lf 80396297311661228071944203) (lf 1597484) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 532521) (lf 15033172008) (lf 532521) (lf 532521)) (node (lf 123709085556937) (lf 1130537657895387172) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372058511608756486326) (lf 747687700647411744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10134659219) (lf 900818892459933748) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 100059182366760) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 13959299099) (lf 1810587) (lf 1810587)) (node (lf 3522827) (lf 8781695104366632828964) (lf 3522827) (lf 3522827))) (node (node (lf 10330428900450345598984) (lf 6641512492847125954576) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 140750441906360) (lf 1008911877969543232) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876131) (lf 9002758780282980319240) (lf 1876131) (lf 1876131)) (node (lf 3391829) (lf 129756331606096) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 89620398571544) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 7822338305145354944536) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 10403086356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909359) (lf 1098959680723746836) (lf 909359) (lf 909359))) (node (node (lf 112709673787531) (lf 14362001475) (lf 112709673787531) (lf 112709673787531)) (node (lf 93089501971846011145191444) (lf 105564793733166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1071947981182058534) (lf 1744981) (lf 1744981)) (node (lf 140753864818872) (lf 13153894432) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 99516339626131) (lf 954868685058244672) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 864790088797028392) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 16846274670) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 17181229094) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 936833943771676680) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 8781713103371979554824) (lf 7315693605) (lf 7315693605)) (node (lf 3408225) (lf 17181818990) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 139648446742556) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 1130531059885998102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 127553281785876) (lf 7315726417) (lf 7315726417))) (node (node (lf 96216999387271) (lf 107214463729704) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 1130537659237564472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544902398014) (lf 16509747232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7822230220957683957892) (lf 109962102538312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 1144024264971190312) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 639585916024897544) (lf 8523620447) (lf 8523620447)) (node (lf 3178809) (lf 108864805060676) (lf 3178809) (lf 3178809))) (node (node (lf 35736342700049) (lf 864770297587662864) (lf 35736342700049) (lf 35736342700049)) (node (lf 5839052807) (lf 738675560435449868) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 107761535320076) (lf 7986815079) (lf 7986815079)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 6420169582758764707864) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147973) (lf 738675560569667598) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 9529720846) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122371432581) (lf 1008913529384468508) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154452497) (lf 7822338307344378200092) (lf 3154452497) (lf 3154452497)) (node (lf 663625) (lf 828752501791981604) (lf 663625) (lf 663625)) (node (lf 13798700558169410289718) (lf 8707745990788493377558) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5435957257) (lf 112161125400620) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 139651667968076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 13288824902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 116561319788628) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 9371909855430677545006) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 6125057697579801018376) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408201) (lf 129755660517446) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630683653) (lf 878307490117713936) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 10201563160) (lf 31338833174565) (lf 31338833174565)) (node (lf 614411) (lf 1071941932995690510) (lf 614411) (lf 614411)) (node (lf 68726792233005) (lf 1153049057485979662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 12080021548) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 828753601303609382) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249001705) (lf 1062939679260966944) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 1008905279020490804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 116553870049320) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130531063778312272) (lf 1826971) (lf 1826971)) (node (lf 3260685) (lf 1153051257985663012) (lf 3260685) (lf 3260685))) (node (node (lf 101715094462601) (lf 702640709391581200) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 85221547401228) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 107761266884616) (lf 1892515) (lf 1892515)) (node (lf 3408215) (lf 17181573200) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 900809545872900120) (lf 4764803079) (lf 4764803079)) (node (lf 7046897705) (lf 10469310492) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1071941933398343700) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 1153011674492731412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973740181) (lf 117659421818926) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1107976778201088038) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007731) (lf 13288128544) (lf 1007731) (lf 1007731))) (node (node (lf 99516339658901) (lf 1008913531800387648) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564843) (lf 900819985864507432) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 16846340214) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 108863999754296) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663780156267462668) (lf 116557896908816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 16845438984) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 639588115048153100) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 1153051262549065832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 107212853051420) (lf 13356032135) (lf 13356032135)) (node (lf 7449468967) (lf 819740897712603164) (lf 7449468967) (lf 7449468967)) (node (lf 7449747527) (lf 90170355646496) (lf 7449747527) (lf 7449747527)) (node (lf 1657385143260479568) (lf 17181081620) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95667176464522) (lf 116559171977256) (lf 95667176464522) (lf 95667176464522)) (node (lf 65424767508503) (lf 12214829110) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 936856485035114564) (lf 1761367) (lf 1761367)) (node (lf 141304358953151) (lf 1099008059235991584) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 47832447000599) (lf 1144024269602144328) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107765) (lf 954862082686615596) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 81372987424776) (lf 15101321431) (lf 15101321431)) (node (lf 3522875) (lf 8560226106682844512324) (lf 3522875) (lf 3522875))) (node (node (lf 10625612834976674545680) (lf 1143993478645383184) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1035937878814244998) (lf 891797947766325260) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 8707754992490189996044) (lf 7449927719) (lf 7449927719)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 139651063988259) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 702645113075236888) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 882790748645785614) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 90169483231246) (lf 7315742795) (lf 7315742795))) (node (node (lf 684626317392527492) (lf 1144000075715338268) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 385041) (lf 360488) (lf 385041) (lf 385041)) (node (lf 663569) (lf 1130512369127571492) (lf 663569) (lf 663569)) (node (lf 17114783975) (lf 127553416003606) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697059465) (lf 123158389325868) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813337) (lf 139652204838996) (lf 31339772813337) (lf 31339772813337)) (node (lf 761883) (lf 1062958374113345606) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 8707755005684329529380) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 1144031966183538774) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575905) (lf 7822320306140008218676) (lf 4362575905) (lf 4362575905)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877)) (node (lf 3440973) (lf 17181491270) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 107212048400400) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 918817891967926296) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 1130493676355878932) (lf 1679437) (lf 1679437)) (node (lf 15906717900) (lf 6124994653782087483412) (lf 15906717900) (lf 15906717900))) (node (node (lf 24740957921293) (lf 13087801408) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308920467) (lf 13690830892) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 891803996086911014) (lf 1728595) (lf 1728595)) (node (lf 17248985273) (lf 11140382752) (lf 17248985273) (lf 17248985273))) (node (node (lf 29139004497941) (lf 1008913531129298998) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 139646432804904) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1130534362313244752) (lf 2056395) (lf 2056395)) (node (lf 3260687) (lf 107763280150566) (lf 3260687) (lf 3260687))) (node (node (lf 101165338640532) (lf 7084252365015470014480) (lf 101165338640532) (lf 101165338640532)) (node (lf 1663171) (lf 698134917183275016) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851)) (node (lf 3359067) (lf 129757942218856) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617434119) (lf 918841536568459288) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 100066027552796) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 747682760361295894) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663150) (lf 7674674278363839266836) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 918813498284261508) (lf 17046986878) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025317) (lf 105565196386356) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 891813891691561016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 13959299104) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 1144019869408149568) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466523) (lf 918839882200645672) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130533264412213352) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 127555697705016) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873420) (lf 139647641436176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7822338331541218279556) (lf 1130533257969762312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 882782497342226444) (lf 16443613413) (lf 16443613413)) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 878301993364799516) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 810733698323677212) (lf 131403384938639) (lf 131403384938639)) (node (lf 5033746447) (lf 138001997414432) (lf 5033746447) (lf 5033746447)) (node (lf 68727329415253) (lf 1153052356423565332) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9346855575561) (lf 123158389325864) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 116561118134336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672326) (lf 16845930564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9408965512754617893054) (lf 6789149506826970382372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615582834835) (lf 1008918477656555596) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559221) (lf 918839882200645676) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 82472499068936) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 130855037943876) (lf 3506497) (lf 3506497))) (node (node (lf 319523) (lf 7084360451406527102992) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 16845471756) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463)) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8265006115321614434320) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1071941932861472780) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 8781713105571002810380) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 918820090991370268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664227982) (lf 7379508363183486566428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879407022094) (lf 127553751547936) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443547861) (lf 1071939182068498454) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214731791) (lf 107214061027372) (lf 2214731791) (lf 2214731791)) (node (lf 135801968418967) (lf 112163608428616) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1071964473856475204) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304291655872) (lf 9002758795676143108132) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 118209782145171) (lf 1144026463994478659) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 1144019866924613676) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600452128) (lf 891787497707929608) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293509) (lf 1153049061109858372) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 89619861667856) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 100065759117336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 1130517865209397262) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 108861181181966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900803498022609028) (lf 360483) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 532525) (lf 13690830888) (lf 532525) (lf 532525)) (node (lf 6510223433) (lf 1062939682415673380) (lf 6510223433) (lf 6510223433)) (node (lf 16577650871) (lf 8707908120375079010326) (lf 16577650871) (lf 16577650871))) (node (node (lf 114358941237384) (lf 900815593925050414) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638497305) (lf 17046683772) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 1107994370387132486) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 135250937036836) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 83572547584016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 7822284278442500816950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 3457359) (lf 1153051260267364422) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (node (lf 3825541157) (lf 7822284261949826400280) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 891797948303196180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 936830091722489876) (lf 909415) (lf 909415))) (node (node (lf 81000834017446539126980612) (lf 13691805772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 17046683692) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1044926383417786406) (lf 14430134419) (lf 14430134419)) (node (lf 140753999134904) (lf 12348489760) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 86321931657363) (lf 918839888039215168) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558540946620442) (lf 95665833492520) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 15838961772) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925))) (node (node (lf 1286299) (lf 9664036880) (lf 1286299) (lf 1286299)) (node (lf 97926681079912863791333380) (lf 882790748243132424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 135249057988616) (lf 7047258181) (lf 7047258181)) (node (lf 3539291) (lf 134156257230956) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 1143997876692082712) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 117658213859356) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132676) (lf 10403102742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 8707754996888236507156) (lf 7449944145) (lf 7449944145))) (node (node (lf 3154255887) (lf 95668450738216) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759956) (lf 12080611380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1044936279022436408) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852565098911132447113276) (lf 15838576672) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822122132367603810436) (lf 954873083104755784) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150015983770) (lf 954873077803057192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1108016360619688046) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 17181376568) (lf 3424565) (lf 3424565))) (node (node (lf 35736342732817) (lf 918813493921382416) (lf 35736342732817) (lf 35736342732817)) (node (lf 5839069255) (lf 698139315498287116) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 85772107743256) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 698139315632504846) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 747675606019473422) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432583) (lf 954870333855924252) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154485265) (lf 7896071240443822080028) (lf 3154485265) (lf 3154485265)) (node (lf 663629) (lf 138004682096672) (lf 663629) (lf 663629)) (node (lf 2023543) (lf 7674674279463350894614) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 105564055535660) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 936857584546742342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 8560118002699601379364) (lf 3219847) (lf 3219847))) (node (node (lf 963870386017198226) (lf 1008922871206674499) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953575607) (lf 139646433460268) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 1062924286098145288) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227975) (lf 1153052359644790852) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 810737552788455440) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 116558433779736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747592) (lf 1130531059349127182) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501005) (lf 130851414065166) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (node (lf 335889) (lf 1015848) (lf 335889) (lf 335889)) (node (lf 114912724066449) (lf 1107975678689460260) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001717) (lf 828752495148040224) (lf 17249001717) (lf 17249001717))) (node (node (lf 12013707411) (lf 900827139937992756) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 105557411594280) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 13959913552) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 1153049058962374692) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345582600) (lf 7084234350616960499728) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1597507) (lf 1144019866925105216) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 101164197019656) (lf 1925351) (lf 1925351)) (node (lf 3424597) (lf 130855843250256) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1006706695) (lf 107212584615960) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 7896125281440327368728) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939107644646129676) (lf 16845537300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 140747420729364) (lf 8523735143) (lf 8523735143))) (node (node (lf 112710479093899) (lf 14362894422) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 109962840309806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158341) (lf 1130534359494672422) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 1044942872669356064) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 954868679756505152) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548443) (lf 900818886352863272) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 16375832692) (lf 8389369941) (lf 8389369941)) (node (lf 3277089) (lf 8707908129171172032550) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 105562780467216) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 9127026696) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 9003074032256896827400) (lf 7852564549) (lf 7852564549)) (node (lf 3440993) (lf 17181868148) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 89620666974236) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 85764860084252) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 1071941933532561430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893033) (lf 129752305074196) (lf 893033) (lf 893033))) (node (node (lf 783705509597364358) (lf 105564055535656) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1130538758749208632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544365527102) (lf 2097184) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7822230220957885309060) (lf 109959484866627) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389140541) (lf 112158508154920) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 8707502788712033533960) (lf 778327) (lf 778327)) (node (lf 3211577) (lf 8560181070686570725444) (lf 3211577) (lf 3211577))) (node (node (lf 53328528744465) (lf 918813493921415184) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217821732469624815622) (lf 1130493675819008012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567)) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 7084252369413516525592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 747682759824424974) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1062927584633028622) (lf 15638257865) (lf 15638257865))) (node (node (lf 110510650499205) (lf 89620667662364) (lf 110510650499205) (lf 110510650499205)) (node (lf 385065) (lf 918820094212669468) (lf 385065) (lf 385065)) (node (lf 5436416017) (lf 1130504672546062372) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 108861718052886) (lf 17114783987) (lf 17114783987))) (node (node (lf 5436088337) (lf 112163272884268) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 16845946950) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 8707745998485074772004) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 1144030862041055299) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 7084369478396991160372) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 6789140484234552836104) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457353) (lf 130855172161606) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 918841536031588368) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 1130534357884059662) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 8781713106670514438158) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 12214255660) (lf 12148170899) (lf 12148170899)) (node (lf 114912656949392) (lf 1130504672680280102) (lf 114912656949392) (lf 114912656949392)) (node (lf 17249001657) (lf 1071946878649925664) (lf 17249001657) (lf 17249001657))) (node (node (lf 1220629) (lf 1008913530995081268) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 117653515894824) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1062963871671484496) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 7674674288259443916838) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 702640709660016656) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 90170356359204) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 8707745983091911983112) (lf 1990891) (lf 1990891)) (node (lf 3424599) (lf 8707908152260916215888) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543626759) (lf 900803493190197272) (lf 1543626759) (lf 1543626759)) (node (lf 7046766601) (lf 10469343260) (lf 7046766601) (lf 7046766601)) (node (lf 112713566560397) (lf 1130537656821645332) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663206) (lf 91269397528596) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112710479093893) (lf 1335420) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 123156980039726) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879364) (lf 1130538757541249062) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007723) (lf 1044943972181000224) (lf 1007723) (lf 1007723))) (node (node (lf 117108525703317) (lf 105564056027200) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564827) (lf 918834384642424872) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 2097307) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 114361557975096) (lf 3260709) (lf 3260709))) (node (node (lf 846763051944411276) (lf 117657408552976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289221) (lf 1044920334828765192) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 8707502790911056789516) (lf 16443580645) (lf 16443580645)) (node (lf 3539297) (lf 1153052362060709992) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 783715955829489692) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 864776894657396764) (lf 7449468943) (lf 7449468943)) (node (lf 5436399631) (lf 91269867290656) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 9076843000750429503508) (lf 7986913395) (lf 7986913395))) (node (node (lf 95667176464518) (lf 116561319460904) (lf 95667176464518) (lf 95667176464518)) (node (lf 30239992635415) (lf 139650191573046) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 1130517868833275972) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099734106334) (lf 140753326932000) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 47832446984211) (lf 954875276826345539) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094009373) (lf 963869282075574316) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 8707529810309797806088) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 8707800059272789360708) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164750401552) (lf 7084333429808762830864) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 1130512367516958732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 114358605185036) (lf 7986798663) (lf 7986798663)) (lf 3342711)))) (node (node (node (node (lf 1597579) (lf 878287698908119056) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 10200875032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1130511268139532302) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 8560027918612425900046) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379382255801213173892) (lf 1144021518205829148) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362444841) (lf 11677319208) (lf 4362444841) (lf 4362444841)) (node (lf 5436448841) (lf 11007123492) (lf 5436448841) (lf 5436448841)) (node (lf 17114783959) (lf 129752439291926) (lf 17114783959) (lf 17114783959))) (node (node (lf 114908697043081) (lf 10939760684) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558569) (lf 14362312790) (lf 35737953558569) (lf 35737953558569)) (node (lf 778323) (lf 1130533262130511942) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 114360215797796) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188951) (lf 123153624596547) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362543137) (lf 7822338320538517733428) (lf 4362543137) (lf 4362543137)) (node (lf 827459) (lf 9002749773083725561864) (lf 827459) (lf 827459)) (node (lf 3457357) (lf 8781695123058330501190) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 1144003925214478352) (lf 13221568645) (lf 13221568645)) (node (lf 7046766631) (lf 83571205570584) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162629) (lf 747682760227078164) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233612) (lf 6789077440436839301140) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 42333143965709) (lf 13422362691) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 14227767340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130512369261789222) (lf 5839167571) (lf 5839167571)) (node (lf 16443580601) (lf 1044926379994693664) (lf 16443580601) (lf 16443580601))) (node (node (lf 46731190542357) (lf 100066497888310) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526425) (lf 819750793317302312) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 1098992668690514000) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 8707745999584586399782) (lf 3162391) (lf 3162391))) (node (node (lf 101165338640520) (lf 7526974222785304559632) (lf 101165338640520) (lf 101165338640520)) (node (lf 1728707) (lf 85221278220296) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 127552476479496) (lf 1990819) (lf 1990819)) (node (lf 3391835) (lf 130857453863016) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764917767) (lf 954852741401444376) (lf 4764917767) (lf 4764917767)) (node (lf 15771984011) (lf 105563585773596) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 828747553654112278) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630382) (lf 101165002326036) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 918820095555379338) (lf 17046683715) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103915996881045) (lf 109963242962996) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 1130512370469748792) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675347548) (lf 1044949469739221024) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99516339626117) (lf 1144019866924638272) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 954868679756480552) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1071984265065775208) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 129754720993336) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 79167790317584) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412634141899923931268) (lf 1071941932593037320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1062926485121400844) (lf 15906676933) (lf 15906676933)) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 864780749122306076) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780147877691534) (lf 864776894657429532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6375923727) (lf 114359611818016) (lf 6375923727) (lf 6375923727)) (node (lf 68727329169461) (lf 1153056754470141972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143082831885) (lf 10939760680) (lf 18143082831885) (lf 18143082831885)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617996332616565440534) (lf 1044942876092203076) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249067233) (lf 7305658340891777351716) (lf 17249067233) (lf 17249067233))) (node (node (lf 118207768879251) (lf 1008918473160097859) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559197) (lf 954868679756480556) (lf 12953559197) (lf 12953559197)) (node (lf 53332555735073) (lf 738665108095631368) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522881) (lf 134153572876356) (lf 3522881) (lf 3522881))) (node (node (lf 1351843) (lf 7822230214356251344912) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 1044920335097200652) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p28655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c26a86808eb70904179875b212d1ce63fd873882f300ec0514005800a05e286cc1fd047a4362880c5d5011943fe2db865aa1fb0eec300841d07e91fce10087f28f0f1a543c38764a1f71a9c18844f38362028a277c4ef0a4e13ca865c6a70a211cee3fa873b01d10f861dc83e08f1f432c3c750f98ac2076287bc5a70cb543d61a6827e8e7f1fec39f446385e2088216cc3b9008a118a16ac2d905aa0d9a84bc1fd212d05ee095817aa1e716cc2da8024a1a709b4079479187660be486690dd21a61e42878c3bb0baa011420a846388ca0f7a22bc46308ae1502877c5030a8143b60c281bea1d7187c32b90e98d2e1702873c4150c351e1e3bb87f6845f080411747158e2a1e1a3f8c7fb0fe1425e2fc9096811b187c31d408b8116000404650e5860608ba871c3b1005a0f22870c61f0cb51bce37980f6a10f09741b34783a10e1e0a86fc1fd0bf20be411050dd83fa17ec11050db8c06417a86cc273043d435e13680f8a1ab1f9430a50d38f921d8a868c53108cd200613a821e8a270eec20b88008a2314442978512902b01d440a50cf8982143a3bfc3b90efd431617c90c4a19b17dc27d83ee8e4f1f24393431380ca028a188c31106a60c4a854c039023242a2019c1fb006543160fe90c48ebf03a43af90cb8fea1cea864c00d0012062a863c009031943162f8805d04410fc61dd83f08e831f9c3a050c380de0fd2176c69f0d42063a174c2ed06960ba2860c559203315d42c947f380ea40623edc1570ac213b2349c5a30d261f6c3fe87f2a17f3b1c0c9c1a71c91063e0c98015031d3b2685f90c11d66093476450c184a2096475750bf9b1a360c1278d7e9df73bec75d82cb1c9d42f66b88d93059635fa85dc1ff0086084285cc12d02c919062ac85928c7b19042d3863ca16f17bc30a42198bce0862270c4e10a8142d61ca830aa16704b40c650b18bbe119432050af8f36200c3d250ad9f5e3eac3308faca157177c805420b83f600bc135820aa15302bc06e50a3829e428a852c7050b31166e1dc85590ab60f8a0b7c16f214916662cd85250b311dd61a387810ee9429e17e876990261fe43b450a59466078453450a38ac23f6a850d0a1214607cc51450a3946642860f781ed160107760e381dca13f427c0f681e7141d427e51481e114bd42760e581c701b5426e05780f0a1331bcc32b509785e6088284ac3910749424e1d9806107dd424615a8366a11f01240b3508d840218242e0508b8cba1c82844c0870ea71d4c843c7fd0e45421632e87de98af33b41628c56a107135c840c8050f5f1fe43d74801807e0f8238bc8010e2e1f342c243c787620f1a3c5c7fb0f1541fe83f8ebf04663aca83fc24b047e3ab283ec52d0a7e11a283dc2f316a941e60fd820a8dc31b443704e3f834606740d48e3e8dbf1b4436f50778762171c20483c68edb1ccc3aa4033858a1724019820c8eb70ca43ad87fb0ed9038e096816681bf037c00580e2a0eb157c1e684688a370de431a86e488a31f4c3ea877c875b15dc1d6444b8896146c22850738a8a16021d6c6d90e060e4c37d416f83de07a4507416982d200340b743ab83fe00f42f282dd042d029e1d6834907550296053800901491c3e02483dc8e1b001c387870ca0e3189421d43f980e60fe2837c5870dde41b640687caa0d71f3c3a1c7f90e850fe61dd85090c160fe2834c3990df9419e2ec83daa0cb176c30d50638b92082a82fc20120bd4186100860f0459417e180822ea0bb137c2718540a0b70804301822ca0b31a2c3645057856a0c3282ac04902d51dbe822876ea0a7006c0c646fd8db21bf23b8c7e70ee108a61008228a0a30ee40ff804b0049413e26085408fdf105482044618bbe11841f147158e2a1fba826cc37186a1502825d0450fc141262f3804b07bd411e3e48786a08b1ff43a9504388324106300903e816b072c05a43f387760fca81fc3bb07e940ee3078280902b0eec81d47a7902a1e9a81ec61f0cad40ee30783f4a07318341174231840208c281bc12d031540d625685928f471e8c40787caa06705840a78024a063052c0ad802483b715840ed502f8abe13aa816c60b20570eec1fc5029a02a161a813c3bb0c1e0fe2809c1c720254096100860f0461408e1bf83a8a0431e14399c7f50e6540460e39010a03f203c3d1501d8ab611a280dc7fd0f054066307822e8f67203c3d950178e8a1f3238dc71b0f4d40567f087cc8f771f543dd47198e321eda3b5c7bb0faa1daa809c56320230dfc0ee500f8f0e1f243ac500d839603c2805c61f0c7140263b387f91009401e3028656a00b16c42db8656a00716942d38656a0031c7440447eb8e361faa7f6c3771fd93ffe40687fe9ffb1b4c2b986490dd53fee19c874885130d6c1444ff9840608141b347d98da21f627fbc0630142002c078474590061d127fac3bd077e15027f9c4bf0a013fc609b867b09d93fbe1dd860700e60fd27f6c5570c621b927f5c1c50aae07427f4c38102aa3f6a7f3c1dd03b20e040b547d98aae1b8a3bfc5e307c1197e3a8865d8ff61d6a07bc65d0b5e197a07ac0f5002603da38fc71f0efd1c2e38587d90b4520563f688149fcb04b40124fe3898213b27f0c80310012036407880c8e930df41d2471d8e3a1d227efc4991fbb15ac2c341db838e055c0ed4fdb838e076a2c5c43708cd16262c585170b11) (ReplayFast.packedGroup 6 0x148c1a384850afe0e740fc51d9815e03e28ebc02b021a42248dd51d584fa03e28e9c10d011547462bb86f8a39f01bc89351cd8252279a8b4c4d522d11fee03687faa39717c430a51c985e22a828e3c0a901d143fe2d890fea38b010c10a51c38bca084a873c5d921cd46d62f391b4a363011c8d851c18bce012c10a42e1808e17941708216a37f1ed427e51bd808a0f728ddc5c9233546e62f3804b07c546de0168088a23700a4027911aa36b012c1f050d58e4e43528d9c4130f91452e2ec841f0f912006024914a8f9301143e447bd87920f1c2a684bf089a1e7c3de45f58bea20028d8c5db235f0b6c10b51ad8bea1f122e8c2c70ba146ae0399040a35310f48d3c5d3078d468630091a08ba31744106513f8ba644fa8d2c2b5061d1dbe3b78328a347021c845821ea3431064861519f8c02186a8cec0670145466e017826520f1466601a82c50419465e2f282168b3f00dc1ff859f0419465615a8395061d464e292850e8e7f169481f473782fe04d239ac065036a028a2cfd0450fc242da0fac0a904ca00bc02b81fb0256073c062872f0e6a1cdc39c87090e9e1d64074859f03ea0a4c83c400580ae1ce439f800501d146462978592a31f0b14019876f065546362ed8214a3171ccc0035189807e1084050518780ca06d404e5185807a08428c1c067013943f603490fca2e3018c04e515b82aa0e042b18fda88e317c4122821e88d711ac2948470a1a7197486990dd003645c2869c5fb00c21974869821e8ff709f43fd4e8ba2b63a2a8c0c333074945fe2c2872b0f9945f612e85c0a2f717743665179826a0092273c4e707c545ae2d78636a2a31a2c274514f8bfa4382810c5cb015200c413480c720420f1a792c52f09d5387e36085989c3b38748b591511c3e107478c4e1f9c3a387c8a74e21a00a1ab270fc0691e3e3c9470f866722ee3882231c05d08c53c960348f1f08f240ac3038f24a2ef181c81551758ab213aa8b9c55b08cd45c61778190a2df054409a516d8b8a185283bc03120ed45ae23b8f1ea2d3173c1e45167961205d4576516584e6087a8b1c3490629458601f915f8bb20f7a8aec37f1fb5456e27d8f268ffb1ff4787823f1df945662b181d8a2af13ac29b8468a2ab14c42c95151a2a238728a9c3df07ba178c2765151a292453e78f84771e31453603380a0a297139c3bf514980d20fca8a3c0690fd94516301861aa28710e405a5141993632742a0513f88820f1a89ec5d50c3544ee032818ca273016413985f1043d3cb6339866b1e5941de2209076a26f177c1ef51358bfa186c37f9002a267400c882511f8196009288cc705014d43662fe903ca19b1bfc2cc50858cda3c72831c55d03b13fb623b84751c413f9e2bb86ff0ab6165a407cf1908063c82401c52f09d91ff612a823b1e051fee304822c8ff31aec05347f58c1e0fda3f6c60107ed1f9e2a585848fbb018c81f47d5838e3f9a3e9c5f1223d1d6e029875a8f930ee484247c7809e44623e2c05321b11e4603087908f870ecc86647c183f6418a0c9c1a90325146e368851a83a307140e846e78da21b9a106c1fb0419074e0e281d283ab07140ea43c587620f121e5c3b10795088e0fe822287df0ecc1f7421f83fa087a378c6d30de11bb636986ec8dd71b4c37547818da23fb2371c6d10dc51b9636886e48ddf1b4c37740ad8f0202b23a5c7810e951cb63ea872c8e231f5438847a18faa1f4a3bbc7d50f411ca63bb87288e271f2438947378f921cda3cfc7ed0f3d1e5e3f687968ecf1fe43b3472b90061caa3cdc8030f351dce40787728e9f1f9c3a7474d8fea1d32398c7fd0e611c263fd87088b471f742d145238f8e148a3dfc7c10a451ef63e185228ee71ef4291472d8f8a148a395c7bf0a450d1e3b98346815b1cb405647118e5602b2003c711000d1c2638480068e271c4c00345b78b6e18e287cc1c721f144c630383f0a1bb018486e50c38776430a10cc1ff0431082e2e6820aa0e30ef48384033849e00ca387c3b90e1d11861dc8460a0cf0ee4833505f80e2417a897c60320c904d60e481348cf31b6c33c42618406098237bc6d90ded1be636c86f88df71b6437d422d840208b2115c201045510ee1de843a83af071c0eb41d9838e07620efc1c703bd085e0ff8216842707fc109421583fe08521eec3b907b90f8e1dc83e28c4f1b7431343f787760fda15fc205057d132e1df84ca842307fc10847d986f61f621efc3b907bd0f6e1dc83da861301c4184510b8c16442a86dc07121b5409603a9024a0930ee4824508588ba0f7a110c5f103fa4214110512d882e40fa895c60b207d44a603491278c0e40fa16cc5df05b144963048656a247019c87247658eee1d92231c24308c54486293850aa0d315e4834506f8ada41ba3dbc5230f6e140288fc243212e42168428614a073027400580f286130804184903886070804181860d0455439610090e48f5b200c3d6511d80ea409a272c1310a81138627284e087930ec41e4446383fa17c4231511b81fa021a400c1fd10011ede3db87f90f8144662f890d8a22f01bc815511589b21eb440191138f9a1602872c60d21c9426630f9098a22318842a04179836e05e2887d08b010543be28390eea21b18041fd903ea2170eec039850907ed44262af84eca20f18041fac3bb00d20fd2882c5fd0c35440e2ec861a8d03)) (q (ReplayFast.packedGroup 6 0x69c3608ce29a1b1aec6ab4cd19a2a10146974cb3984a473c6874c318d8232ca3c1c783010d2e2e978810d04d201dc96d8b8b1786277c2fe853f0a5a2cec338862f1e3e2ccc23784af22052e2e13489070a7e0724296853b0396414402385db23c211bc6868c3105ba13c497d823d197230fc668844509aa2e2a97dcb330c5e2cea618c269196a336c11e8c309a1b09a41a7835d062e094c68652f184d2241c1a7853f039214b41ae81cb25e20c5c1298c9f20a2011c8f0846f1a1b0b9c59986bb088a343297cc1cb23a94bc696d85fd021a07240e587fb045e327c82891e1225e0cc41fd8c1b19b640862229020a5d3073c64352e189aa0b2c5ba52db8cca352a69bc3012191340e97a812082f701440cd817a994f072c96d4c31888a2cca601c0f920992f6e2228abc920f4bb4618836103920d5c0e592f125b224544838285050208040128bdb180619946034c03888a4be25edd2d9038e21d41dc8c03194e340c05f8441105a34dc08e92e104922f6a483d2d9120e072c07c81c903964bdc10092e8a5f30ee43328d06a5b34be496c8c02a5e330c41b0853f03920d5c29681cb08de0ee4012820105024bd497b890725f24bc460152f984ca09a465352f7a5ee09dc1398ccca5ef14fc29a852d0a76305c13a904ca5eb072c07c52f3997209cc60e52f197e22f945f6827304ce241a976c1c903964bb2618cc310392072c973826704d24bb45f651a3839603e4806826d01f6468a977d08b010d4bb610a81ff0b56009248ac1c90396245448b8024a5d74bac221843f17e54bae5fc844519e94ba64568024a5cf07240e58d5b915a356a972d2e308462f0e972823304922f0a972cc91047a2f02971d2e3049608fc64852e3994608cc6634d5b91520092665c11d201930c66ad81c90396300c6658c31004a07fc65382650466238a68ec6bb0df130c66ad8ccb1806072c1dc83bb1a06347401885fb00c2435c65382650ba608cc83c8c310ea1435e2d58214986319748b2821f21ae30c296dc11d01dd356e29f81c90a5a072c1008025077216ac23792db1806356c10a8ca6a5bf01542f785c721aa021a6adc3b91a0616ac3048265122e110469b92df1ab64b84124861b084a2f6a970c26511c94b7e12588e4a5b714b429f83b908de4b6c296853f077211bc13389170c5e248296dc5ab07724b6c1348917088a085464c52dd8cde33fa96dc21517d9241e0e481cb120e241401252d984ce2fb295ac1f325690b7616e8212a5af030c0e952d58bbe177427452d38dba18942a052d18406080413f52cf8a964832966c3b9077a119a965c54724d94b2621884290c0240aa963c54b03d24aea962c71b0f714b0e2a581e92576405c2c252c1893615ac2a581e92576405c2c352bf81ae077a95ec5370a62143a95dc377017a074a95cc56d16094ade4e792b583d2297a310c62108754ace0aa82e89e57367479582451e094ac61cc82878d3e15e437c4283850e0d54141529782ae43e294ac3812529146e2a3921b0a351aae3559296a55f055c27552ad830606fa955c5770dfe0e6437d52a98aba3fa2953c0d503b14a962638134a54749ec2cc855b096d4a8601d80a0a53f0e441bf929d867e1c141d35281867e4a0294dc7050b294a66293850ea4cb49944025297830a0c3a94ac15503ad4a4e2f0821485f704dc17d529187223fea93ec37723e619fc3a5880b24f94a3e2a986e4a51b0cec1d3528b8bc2084a944c37f242514862ac91f4889b11342908580a50f2aec1518aa4a50b1e043ff880d25070e2c915528186fe0e9a93fc0d5202549f631a85530dcd49ee2bb86ff0b2949e62a9851aa4ef1adc2885275901249ce3d0927189321602937c13709b149b6219844ca4d715dc2ca5269854e2aea933c6e524c61ffa932c7af09b5498e406922aa16b089485a526187121bb292fc61f0bba18da915c573245546061c79180a4bb0cfc88c525b902e1e8492cc48d0b01495e1ba867f0dc549563dd8500a4a70194050525180e606fa927c4b10ab6164a926c4692497177c1f0524985664902923c6e5248b47ac22352438866111a920c67f201148fe0ae84eca47b18bc223523b856640261ba90090dc548e62f183dea46f15747ed523580da0a12919c80d0ddd48c62588592a45f15dc2c9522d898604d2915c6490ddd48a62f08216a44f055417352258982143217dc67b05cd087610e82faa44710cc2425221a2aa11b290fc33f014d487603180f8a43720243d08580a4330e4c38083a89c4318147105217871e485619a83a4a4270e3c19a83a6a423182c1f8520f8f4e120a328c6510ddd483609e81d0a0134024168520b8dde1e9c2425209898213a2903c0b703a9480e3829202a40b058c7ed52038676029a900c7af09ad47fe1c883a8a3fb15748ae51fb8d221bb28fcc70523dd47de29784e8a3eb15d42ca51f386e2153406191f1828a07528f7c5590b291eee3dd8816a3db182c1fa51eb8eee20228f4cecd039e39823a4c38f065a1d228f3c335014d47960238210a3c70cd488c51e18bb6084a8efc55d202147762ae81dca3b701cc1f95147871e0ccc1d350898ba6466a7f2c1b121653e2e2ed87a9807a08523b7c41d228d1d4e2e882c70edd1c462eb85d91f1515fe0d391990ea6022a21ac06b1fc90e762fd821e868f466c0869088815b10d405687110f52) (ReplayFast.packedGroup 6 0x11a48e649bf84ca27dc97886a90b9a0d1c4df805500a6014465e8c9b18c24bb486d804719ba311c12981a7011526fe01489f725e226de151808692c732ac67591b118a90d1e29f81c9038e14b40e58bff17ae34cc68c802925e210141d98055091e0d1c1328ca303fe4144234842b19fe2a444b18965017200940238c5110561c8c0438085047a094c0cb819b198e4bd4673482ba0361c3409d83c4868f2ffc5eb8d331a324bc424784050a7e072429681cb068e328c828846908562e221a3c48f00aa101401481cb049211d404383471abe1c8c2ce8731040e30b48d180f904fa331a2e6c9f70d52439c69985cd0cd6357a2e6c9f70d52439c5eb92f11a662ffc0e581c9077617341008025004e14fc0e3852d105611a467f8441136e328c0238c510ff6048c97489be936f102c89f90889057000c30f86a921ce2ffc0e581c907761734100802513ee177c8288ca303f6099431d804918a22f5c9788bff004e071c21e83d107ae473c0918c2d13e226dc415804f0152081c09d918aa1cf17344fb8003262e175430f860f0a7e14b48738bdaa6370804989531999f6102c697531793ee34bc3358d4aa62b1ae428745cd8b9a2f42989c5d506ba14ec30f85c10d7e1ae433c45cd8b9a08f466147ef810e422c2fa45cd97f6173488687eea62319ac67a510f80a6443c2fa47ef93ee4bc42e680030baa14fc29687ef08d202340148cc300a6021c390865d0bea352a89fd00f227d4bf66608cb9192211041328b888fdf1fbc2e647c58c02439a2e6c3e513ee1aa40e481cb17fe2f5c6998cc70052043411e80530cd6357c3e28cff20a2328c13289df024617341a3859d23451f16029823d021a00a4220840b010e1c8c390901b0cba0f1c2ce87c5043e4bf46165309824227824fbc6a913ee350a97acd3718d54bae6668cbd25c3120460b514585024bd2681c029005a2fca4fbcbd125d64c040018bd1262227dc2ea836106ae340c8a282809a074c0468192f5262527de257930925c127ae4f5829b052227b24f5c9f713d54b86970836106ae0a14989d31320b64bda989c9eb05462782988c63d000527de15389f6a61f09241298c94a61b175431d85af0c354c2e142822ca61312bc806530786620b9a980c0030c3e4c0c9805305805600a45f653038baa18e2844c24921114c063548d42a5f717f432b4bcd97a22f1e67d84011a291aa600186a923c22f3488183fb224e2f1c5e4c40d19f52f1e5e483ff178d2f365e881cb03921aa45e6905123c20fec207840725e22fe478f8d0f04ca473c09189c6979b2f34206840f19e92f365e68409178d4b7e3348d06a0770d841ab81cb01f240ec86146a98d5247863348d4aa3a7013c61450d58cd23482354c00317a24bec5fd92df0d52072c0e4905119f6171c0ff82570c2234541dd8607224e009484c91e1008e354c6718c4d0bda069c86a91d28d53187c2f081ff0a6a0d5c68a83bb0c0e170481586570d521be296fd2fb039607248288cfb17a22fec086825700524b7a97dd2fb17f54bfe5f991038bbe440a97dcbd125f6327a97ec26d25e94bee12b91d70cd2014c0278d4b19864be461452f1822a04345fc52eb822604345f552e1820a04345f252dd8252403296dc6f90cad46ee12591baa5b30f4401251e1800617840ff861f06ba14ec686842d0c0e170484c86bd0cf1475602490b8a207116c04650f3a1e618243028cd4a1e7359c3068ccca11b01541f750218392071c02381669a3b187c8464d0d87720eec2164cb38bbe302622d83de97b711a431d4b8b8392072c8794b738d2e347433c4b4b86c20d5c0e585fd0c060a0407c4a7d884a186a483c2f316950bae088844113dd07d60e591cf012e03c209cc10f033207d2001cd47120e000c175852d007e00ec29f846f027209a453e8445189a071c54081cf190529f601f8cfa85d7000c5e84207815204040634139977a00fc01e803b25b219bc5ff81390d76303209ccbe717da2fcc1a7852d06ba14ec60482eb09e24b82001cbfb25b6241c0138003040e29f402a81390cde30b497a826d04fa331c11e85fb043e468c3ae8401208a33fc105804b194504e602a83b3021a09a401380a90cde2dcc67f804b0092328c62881fb0492082c3a887550eb21c243998727018a04e40414b73821a10048104a7d804e29f43378d1894fb09a429f852d0396181c81f83fb082611bc5b98b8b01f209f45ed8cff1972095c53e4b8b8cde30b25b9c10d20424b72103c003040e110c3378d32840f14fc296846d021a09a403b820694fb014c2f891a28b9b0fec20791cf1a31081e09489ee8007043413492db120e009c1a7853f038e14b41ae8b8b040e07ec2e6824923361d443ac87271a1a440c2368003076601541a380830802101467a8d3f00920bac62582cb14fa2dcc05d81390e11000e29f852d08da09242e6919b0eb21c9c3aa87330ea207ec086826900ee009c8ea83fb0006020c6598123239e3452659c027038e27bc4db882b08864bac05d80490e1204e462540038006013c06384431965475612485cd23361d6439387550e66043413483472236000c063844325d630946878415239d440e5c582490b9a466c3ac872725b6241c01381cb2086440c1a3911b00aa014c61091d51979440e12485cd23361d64393810d004e345402a8401010633ec0248c4d1aae))) (q (q (ReplayFast.packedGroup 6 0x2fe408480b90ff630940808085040226fc67a80030c3e14fc2968469038e14ec3548f1f04960f14599803b13ce2cc41e1863b166a177427847318ce6000c084853f0a5a021410089bf08d202e48808d4285d711dc68c41118cd2301a05cc111017234ec3348d328173021408481110e6214fc2968201137e11a400189150172183c4f8892905d6025c81f4929a622341a05cc53f0a5a11a405c482b99fe092c64c40b9817220ac22082eb012e2e241fe84091a3120ae4158cf0922b07240e580250b5616e431d473190ee1cc43544877807a4bb23eecbff04ca328a398c9f104ca3cb2354cbf90b9b099478f448b92c62fca1a3c09b0c3507d619b81850d4e0c3a088c36106ae04243018085045a0a1411782010392072c08880f103ea025c04d802509160d1c45e85cd03c621222e6cc7f18f611d4646448b869e0d5c90a4347838e21b20fac1090c0644f40014111883a1f72084c10913ee042439885cd010a07d41a3890502210d1e20b91ce83eb042404283470b9a1cc424592e30a7e14b423486a903ea2fac63c8c87081229e20fac1c9039621dc48281f511420092482c53f0a6a14b429d8bf504ca450243bc1c725ce00ec0fa8c4705ba2fd2245ca6f0211044645489be82130d842e68347010a000c1ab827f0212044497b914f25c6122c132879323761d64823887720ee4bca43bc03f07891e4e6168273198d122e648827318290446084835706c209fc39885cd010a071c08885b5120a21dc13280c3193624a4896907c82230d1c084811106ae0d8413f87310b9a021429f81c90a5a072c4df84690f261aa41fd802509164b8c594826519321024651448b8a7e14d4296853b0916410448a49bf8392072c1dc803f00491e4e1a3810902220d5c1b0827f0e621734042853f0392071c29a852d0a76072c23486a9004a1e4c97189bf083a245648a8cbc937f4b8c29f85350a5a14ec82092fd122b08cc8a0479393ce2d0a084c35706c209fc39885cd068e02145fa8bf117ca2fb4119810904e60eec0e481cb0916239c012448b8a7e14b401f846913c2025c5a1848b16891cc61a38a910e620d5c1b08a9104fe14fc4df85cd068e02142968b4b16ca11a43c98441122a2f5c1328b89012e0baa48acbdb12292d961ab836104fe2d2c0e481cb007e2e2c01285bb16ca196c97b4bdb84ca2f5e23b8c1496cb249c97288e6969707240e583fd0f2600fc5c580250b76196c97b890504ca3fb2548c9bf0b9a0d1c042853f0a5a2fec4fb8a6f152211a453c840307fa33fa53cd2e30222071c53c928713cf025c4da89e70186277a53cc1c9039629e2548c1c9039600fc53cc02525c62282537c003010a17545a5910120fa108c30d49f786c20d5c8a249f18ce62ffa4dfc0030a7e14b41dc85ab0b722f6a4b1c26519311e4e23b8c1c8e6311dc5f245cd868e072c0e490510a7e14b4234808517f6072c0e481ff007a009482885cd19f51aa61dd8bf519e2173622088c6868f33045fc80850392071c296853b03960d1c11f8233047634cc78f8ce103fe414401e91b10756009467a8c4b1a7e13c426a888f039e31fa1a3c0850392072c63f834703fe00f42d0c8a500490d1e5fc80850392072c78f8265068e356a1e2c1c90396238c4728024868f071c01d8c4b05bb073c53740c98cae1b0437c408586c20d5c0e589f70b9a021468793011a76032414080f909023092064c9f70d5217341a3860326020d841ab822d25ba0a12042c48f010902e60648bf4810b2f444fb85cd19a227dc35485cd068e021405c8bf4819311d460340b98006175423a900b180d02164fb80b9010a09240e481cb11c62ccc4728b3125b241f2042c9f70d5217341a380030a7e14d4296853b010a45042ea847514f102164fb86a90b9a0d1c29f81c90a5a072c8288469010a072c0e4905113e2072c0e49051047a168465e408593ee072c0e49051017200a497886a90b9a0d1c02a82dd0f1a1e4c80d87310e52081c0648087010a08f4129819708ea26fc1e284cd027e40844b149bf9a0e26fc60e496392c630fc3fd8c0e85bb14fc4fb852d03960724828846901724bc435485cd068e000c16e82530a7e27dc29684690b9a27c62148b64937f1fec65c42dd85ba26fc29a835708ea11dc4f8861f0bfa1b0435c92da93e314fc1b0853506ae14b429d81cb0502300a4dfc1cb039241442d0482b88ea341a2d0c429225d0b7602a8029166608f465a85a10e46021441587850e660b72415c197039607248288cdb078e0f142ce84cd211a408427a8c41031a066c62f45a18e620b761038c1b0ff611d467540b9805227dc00186a90b9a0d1c2ea853f039214b40e58265137e1c8c390901b0f1602e42d0905108d244040e581c920a24bb4023882b08ea33746788c4705ba45a4692482b9a0e258c675916905ba35922d0c53f0a6a14b429d9141192a01542d090db21ca316c3e18cae8b4301545e185a0817326fc3918265005227dc00186a90b9a0d1c2ea825313e220ac23a80b914f3402c65545a1992211dc2fd91a3182902e623a83b3203600a429f81c9038e14b40e5905108d2440468383c70b42173c6b282e101723152415d01b04ca14fc0e481c70a5a072c64d905108d233c41d883c70b42173c69282e1188e02e653c80b9105527c612989f725e2173429f81c90a5a072c02a8c9b20a2) (ReplayFast.packedGroup 6 0x1a40338063017220ac43b89f101920c142408ccd0486357a064c0c919cd21de1e2806900c620ac05c8877183633742408cea90ef14d439883c500d214ec43b8425227a17fc28a8893250d234611d8c169057187c43b8c8306ae02e41a783a5038e427c1e2806306c2019c13f80690e6214d429d865b182616942fe851511a24a1c048882b095a18da468c3c510ee0b7403480b91126339c66e83ff19b5224e1e2806900ce1cc4641830516860f9c0cf8a3090ef0d5c1e2806306c2019c13f8069001202e494992e310ee453c59f4877998208ec67043c599060d5c05c834f074a14d4296800300720f14051809d07f6047c2c98ccb11250f160018039078a2e2c43b8c8306ae02e41a783a50392072c4df8025040223449714a79940e29e42408d3a937f000c641835701720d3c1d283bb137e209408f809b250e31741f3852d199640644674c5d8172317466e49bf838e33fa398c1c903960194001803910ee317c9718201061226fc01283bb1a661cc464a8caf084d34ce1dd8065039214d429d850b03191cc604d873098bf01940018039039234cc0c6818b01461a9c62f4d3380ca000c01c83c51716320c1ab80b9069e0e94468c8d10c35332e0e38c7f917a21b40f588d491a3072429a852d0396109404d85931996234446a802498bb14fc29a852d0a76091c43b91409687317411a8c7f18b50c1611d8cbc8193095411f8cb4817314d429d80b9036a0324182820121ca26fc2878b431a661fd43984d33840207240e381cb013602645c58025045e0ccc6418d25904a33fe45e81e710d9332e0e392b5105532be22f909c9687180c19b822e860b02e40da85350a760c145a193150edd329e359850e992b0284943803f0d510c160648305201a302608c8002860b032405c81b51686302404c82eb171614d429d850d06c20d5c1ae827f0cb60c12604cc09012a2e2c89e4c09981202825a1c0c910ee4b8a064c0b901264a1c05c81b50126018c0338069192a00240db852d0a762d0c35480c924960eac2764c958a6a14ec286835706ba24a4182c6b9062a0c149758d15190e359c17c84fb15e1321e2408c28860b30446438c60817302e4182806300ce01a40328c5d1822318411f8c94860b02e40e480030072028c5c58877194e319c0c6818b060a317a653d2e320be316c1258c6a992b31ac4948c87890231ba63fc03d2525317e29a853b18ab10742854c51a13e269a05cc0b918830024604c03900052f5e29a852d0b2528562ea919e878b07240e583c485d707240e585b90b760092064c2eb0192285423b8c09197928566168239182d0bae29a853f0a5a14ec78f8bd72281032666082391a6502e69498a1518824a4c50a81710a6a14ec051809d0172046406492e3083a143466182331c3903265c5817106c2072429a83570a76072c10090e5045a009414283bb0b72145470e824b01920baa620c1710a6a14ec031806700d24b8c49486b90a2a38741198cc114f2305a609c6050cb52856609811f000602440338c410bc2085c16d8a1498834b8c2ea861b187f16bc31c4a159826047c0018067023a0d5c1b0827f038e330c6268c2917f6320c13981cf03322852609c0a5013a10940338cc32526327c11c8d429813346411c8c9a88ff09b4604447d80aa00b404387230e4211fc23e901b0f161ef48464c098cba087a601d11b01522ef65de872097e7047c5f3c03901412f6e0e481cb040201d40124bbf8a7e071c29681cb01be03640228466977b1ce407449e7801203e2415c1c713ce071c4154b899a7617d46604b718aae0dec3724b65847a33625a5c23d19992d0e16e80690d512cfe53c8a06912707240e59287012e026c01281c7167e21fc42181f111252cfe45c81e310892a4603a906094f311e4537c4771a41281e29f85350a5a14ec612904d08ea30824f8cc2d047e305a175cc2d05d634ca4f3c9b303d627624b1c253196924a600b80190bfa4c4a48ac30b04760bc459f48f38c0e4382473c445040d042634f850a810b02140018113021e041c5de806317c902160018beb020204346098063177d000e001808501720b74084482ba56e281a398d2870d5333ec6a183ff1a290f162d585ad00490b762ef803f08423022084c3c5021202e404282dd03fe080497188e309161aa41328ccb04022fc41ab92d117ca09cc47346a9838e21bc2da81ff17da030c05e88f3104e12bc81f892911e10b7604281c70d5200f401d873119060b745f68c3b039e295216ec0850d521cc454e803b05ba09945f342dd99061cc40e38bfb04ca0b72398c0850d5200f41e2824b193d1aa608480850392072c01285ab114a1aa404e88250556245445e46a9878a072c0e48025114a16ac1dd81090172021400186a9047e09545c580a3250e20ac10b896307fe32e43988cda92c732f43988cdc9057092c415892987fe326a48acb8b069e0d5c7fd9181042e08bc9714731865e08ba354c5b90b5612bc31d43c59a86042605c808500060d8429a83570baa109430d85fd0c0617fc5c582810dfa00f465392f702122d245948649180e0994655410986c20d5c14082a316e219246558233199902e604280030a7e14b40848201137e11a405c8731078a440469943c5810a042410087310172182400181c9039608bc1e285e1007a085c01288a504aa0cc467043c58e62)) (q (ReplayFast.packedGroup 6 0x106489e408b80124434044cd47022202241fd82d911a102266a181111a8e071c0e586730112009c01681fa811319cc04481111a8e022c36b842b08fe0eec5ed804519f510ae088808901160eec2158bdb008a4b7a215c111011219cc04586d70172351c21587150cd234ea215ccb90856014c60e810508e2021a38ac5df236511c697b84708daf351c3c886d5838e072c182c00901c1022e3398089022202e46a381c703960c140458009009a01bc11586d71981022e1828673011204446a3808b08ff11fc66080530da911fe1b0835711e611fc13f46d58be21b5236bcc25020a4bbc3e346d58172351c1b0835711e6468c13f408b860a19cc08880b908564bdc045804f08e2041404344718e4219742388928860b19cc0448111060a1b5403a810501151b5603a92f908bd11f60828c2488bf04146144305822202241dd8bdb008219cc6a383051896117c31e43058172022408886731a8e0c14391901b08fa45a48f08d4724be353a215c0e501150c1603a8087009e474c97c808b8cd214fc29a852d0a76413423f8d3a8113044403b8d47060a0224013802d0daa1224215846501151b566a381c7039607ee3c880e08113071c0e5808903f603ec06c41fb8ce6022405c8d4703f601540438723203610ac23ec43d08fa1e42215c1c7039603820fdcd47038e072c1158d0e811710ac94340899a8e187c05c80090082022c21e80d30112406c23e86730f2102260fd81c90e461e340438089020a044c0cb8c7b0bde0fbc27a900d031a303c0cd8c1083f7072c02a8053009e32f4610827d01dd022e0218041008a02dc05c81c701be03ec0fd8723010e022c02a805300a2065c6788c47193632f463085c70afe34dc66e41fb8172351c82281fb188a32642e4820d0c760b2c2ee8d0a83f7406c68a85c7076202e40e180550bde021c390878b07de1ef436a86d7176e07ec385430582220c1407d8d470a7e14d4296853b020a0454334904d1a7632bc004900c860b044438a90d5016e02e46a381c300aa17bc04387230e42406c3c583ef0cd22eec3e083050f7b15bc2e386730f7a0f1a3e0cbbb0ade02dc0e180450086341c65585c7234e19cc3dec4330f791e4622f846519e91c566a38027005a19a4182c1c703960c14683447f82364032182c46501c108ae22f80e08223000c182806d08fe24a405c8003060a01b423f8d4704561c543c887c1005204423e0c003009a021405c80870e421974238864d1a951e46001804d010a2ffc6638d5f00521fba23fc22b1a8e1c541828d470c3e000c035806d0456013404280b908fe1e445fa8cbd18c200a404387210cba11c4862826d1826349a3c8c0b9010a000c026822b060a01b40358d470c3e11fc3c887c10c0a42646064791817200a404387210cba1e2c6338d470c3e1f0c3c8847104da304c6a947918c86351c8798cd52132336223fcd1917fe331c63580290bf61e440438d610e4211fc60947c197fe2fa45f88c0b080e1e4223ec5c7078d0c1600183051a8e002494943058456000c02680850172351c1b08357260a1c540438723208a1f04182826d050a11f46518bff04ca2a7223ec0850006013405c9305010e1c8439c847d182a471c5f6447d810a000c02685c9017217bc6a381c323ae19cc5da8be508fa4bfc5fc47c19a3224143e08c9a8e2b1c5468c840f081a343c678910321a91c562038d42860b01dc04280b92612021403b81210609122e04280b90e2908ae042800300ee02e41b0835700ea01bc13f822b02462784182c29113bd08ae001807504560d5c037836104fe013400480b91a8e23cc3c98305198e32445f8848b19711e4e2098cb2860b000c02683051abe32ac6038d07091710348eb4305a60a000c02680850bea1d8c3938087112609e4594848b081a1f72115c357000601bc1b0807504fe01cc0428d470f2623cc05c822b060a30d43348c2c860b0c14390865d12521f1c8d68d5e9253331c3348ccc8457351c1fd822b11a32f246a14893985a103460e4793800602143c98d43081e34ba3c9c06f00ea013405c889317fe30b43c98c02912702e4026807500e601bc3398877984a2fe46608305015209cc5de43058116446c182471582462712340d0290dc908ae22d90488173351c05c871504561784415800300120852115c2570492328a05cc5d50d0207fc4158003003208ac2ff90eb01722f44449887704a633aa43bc0b90d0220ac5e88893000621dc03a892900da1204468492984a63372468c2531835224e35c822b845602e4340882b17a2000c038807300d621dc4948b4b1126120411e8cbc912708f460b422b845602e45e8860310ee1b045b2422b8d0220ac00180090baa085c05c8bd111261b04494833116ca0d841ab806d050a08aa449c5d50d0220ac0018009042e006405c8bd103fe0d841ab835d0a760c3c43b806d04560a1430f85c10d0a19e243bc23d12c520ae02192928d0302e44158bc10172091c3408bc490570924618930e86070d841ab8303246a4392398c61f26051c5605c8bd08d031b045f143c580964a4a1a7c7150d010c165f5819d17d1041e0c281bc819306c404e40b9990602e41b08357078a018c033827f0192023c1828c1b196a041c13989c8860b0f14064808f01720d741ab873100ce0c2c0318c83069e0e944688107139e0c7c4e640c9878a) (ReplayFast.packedGroup 6 0x40043ec414d829a057c0124905817e24123e3c5530c6a1f1a503c01f01e127e62d290f693ef01c4116436186b60d341b088d093e3052401242b9857219e2494c9290c71249e30c8926869f0d3c2fa49e185ca0b9c0238214937f246c48e85c093731a7c83449ad856e00924b1c93d063e23f2494c5dd0baa1b22493c6890d911e462af83cd0f2213a23a6c3790aae1d3480086e4920b1e7c3e1406d850201b414248f3808a10c2449cfdb11260772468cff922fa0d9a036c06d045d224e02080dc90ef01141f147f585622c02114c06704511fbe0b181de8fcf0dbc3c647dd8caa17023e3c0c10f87124493647c18e3e0e823dec7d9026e19ec27745a1870216823c8c53708cd1e36317928e8f070574277474d8aae4aea39cc3cd09dd1a6e3c0855720024aea113c5c10d36089c186469b8d361a942e047318da641ba2e9c23d221d167e2e9859e88ff1a2c23f4725871a1942355c3970d551c8e26092ae8e431234965471583ca4b3a388c381244d1c361b9920c8daf01648b2448b86ee122a239c38b08e5070e1bd81c28d5300dc8d3439d80c20e7234ec5d50e2119662a792568beb00d48b445f380ca3f922d0c5612409167611f913880bf017c3e1457f86fe076a088c5e3022113e62119160843301d43fa404b80960862273c5470942161a245c55525ad11fe15a8163260d0bee1bd85570e8a3f840e882fb0fb111f62a7813f06f60742239c57123f5048e2aa812288bf1a2c276435d81aa4a5a181c6a1061d0bae2b487e684e32ff45fd854084df0e2c576422b8b0a41b4376421f8a4a14bc0fdc68b247d070e2ab81d282ef158c0ee4123817e074a08ac69d21d1044602484e68173019409681b1032102b630f808b8c0e195a042c009207d013603580f8804f009c5e88085009a018c604404d8172351c1b0835701160134034806704fe02b41e086a908be4bdc54f40ad9a8e022c02680691a2a30a467d82dd08ee34ba026c3fb1882000c5c5804d05b240fc68a8cfb07fa34ba045c0850172022c62081c9039622842d0408b81222a92044c0d90005021662080b9138a1c5404240538ba6014a043c1950379014e01b8302809b047c6574043806e174c83c40279a8e009c021804d01122f1c0fd8cd0809b010c1fd8d47142a0222021c0271a8e022405c83610392071c1ab81cb008602b402983bb17b610648d0827f11e64bdc4938025009a08ac97b8085010e1c8432e8739011617d45f891c7182d022e29f85350a5a14ec60391c72099010e021805381163452021c111004e022405c8d4707762f6c8788177022a403407d805319f60eec5ed81cb039200940ff8123038e00b404387232036468c2ce8043078d014e0298cc2822b0eec0138bdb022a014c0278c16822b0d5c1dd802717b60d8413f81cb039205dc01281ff05d604440448d4721e2180405c865b0229048e0e381cb0086048a0bbc1110112351c87883bb004e2f6c05c836106ae0134037827f02ee20ac08a41778c02438208ac11502ee19ac67a8b89005a4bba0bbc1c7039632ac683802b010e1c8c070901b2351048e6488cb900561e0c8d3411182ee02e4013808b000602140918111009a351c04485d517ea00a404387210cba070c0368cbd0bea023469041c38dae2cfa0bbc00300ee01bc2454123809a00646878bdb00e601bc43b41118006005c00c8085004e351c04485d500ee0d841ab8177022218045ed806f04fe048c4fc92f70c3e19641ae85c08223000c02680850116022405c81111a8d05de83e8003009a021404580890172351c20a811197ea00a404387210cba1b5c0268d210bea32f40368b3e8117022c0148bfb1a8e0224013808b015a0f9403b81c703960384232821e815b071c0e581fb0456340a045c0271a8e071c0e585f3045604442f983e5004e02e40458a7900da072c0e48201004a0ee41f28077043d022e05b805507660d840e18357050215fc04580e513ee03d403580fb010e1c8c39087250cba1e2c3a6847f17120fbc23a84731776333463781fd073a43740ce84f904e209bc17b8177015a1c32045c3e5140e2cfc0458cc0822b045423e4715838e072c06c45f39a8e02242f986d788be000a2f9c0b90be6321c6a545f380aa021404387210cba000c0368d4b0bea330a2bfc5f30bf6333223fcc8d0bea31da22fc0170032175430f85fd0b82195c1aec53506ae0d7429d8b7286070f1c807907883f7107c6594043887a0382013c00901120d841ab80270c0604449858009000601dc022804303f6426c08d821f88524a1a10dc1eb141d07ee0048003008a2f1a088c0890e62351a013c0270086351c04485d52016002465e8ccd13ee4b82013c0430012000c02280890172351c10d8053178e1cc44fb92f7004e1c8432e85f5043e17ec6904027804e117c043408b80a6086c08280870e4219742fa8a6f1711010e00480030112351c0458111008a33ec022931900a6009c05c8d4703f61c8c390901b0cba17d402183c71a9610f488040438086351c2e98731195507ee0fd8086811702240049043011607ee08a8d2e8117022400480030086022c661804501720c0c0fd8cfb193e338c2e9857e88e3174c8cc442b885626b409f89b8885705140a089a483f714ec00486010022351c29a81fa860700240018041189907ee86d931b0606143c81341118c02)))) (q (q (q (ReplayFast.packedGroup 6 0x95e12b8dbf047e369a1fbc5a507ed429e29b852909d942861bb81d0a13b48cc3e5509b86a60d24172509982aa0702844c01b001a0372843c13102cd39ae1c487309bf30df484a42b79cd6073c6fc4151801a0adc0a88c4c8fdf0e043f74fed89863fb2840c4c3032941f62068f72a0df41bc7bc84011f2541e68378db520ef0ffc6dc506f880e10347b64d5b9ab635941558fea9acb35944e24737898e1cda5bdcb7b07862dfa814d029138941a613382651bf5353e6a789c6a0c3175c2ed82e484af08f412b8f46a0a317641f0504f8a9215145d5504da02a1b8a81cd1b905c905be2be816f134e07944d9502983d22952115c56d0455409e4e281ef143d05361c089ad05ce0b940ff814ca04340846d382331b314086124823d1e0140362b18466a01302fc52b40d381a600927f6c2b722dd1cde15b8736952f15242a58547152d3fae4e3829f1ab53f9655181eb14a93c3e2a4854b0a8a2a62781cedd0ce63b92761c3490df936c63a2848a9b373e447d584071b75365657d81eb14c5086e10d8a2903ca297a10dc1f1043535a62ef83da90ef177c43b49f1807627c405141059a763582080c105020235a26c0c069007a028205ec0c1017a298a6bfc5690b0930366bf8d951b0208e41288c0c9b2b35fc12c8243181936066cb82451df935fe6bf8d81046a09346064d819e7208dc6d84d7f9e1e3c0c1208d9a9af335e46bf823904a2369a6bfcd99048a3c026bccf211b7e08dc7a34d67a56a273c0f589b29acb0a9454e4d4b8a92151c5894d3380d2049a13bc27704e63b0a4f5cd331a962cba14cc9eb1aca0a641558a9e9acb2b3414ac295154505de06a81769ac32a8c566828b1571357e6af8ab30532271a6afc28d054a27226adcaa31aa72ae415089ce9a9f49e44ed4d4b85160a3c4f24bb18a92151c2a28bb09a7f15f485089a703e2273a69dcd3b153e0a3454e4d3b85260a7c5594d33852a0a2c4f64c99802a00240b646838d063262693cfff0f190c460c082250621348685d91e503ad1b162ea85dd0d891c8e2b087229a3315840ee4bc586fe2f12118c071046134562b084ea97c719fc0a28d788ed317f487b46f197c63b1a15fc2bf06cd08761c586910de21da410e4d0f86e6343a242c7c3215e1212687c55123e133fe2ee868c82a7158c0a98cfe9a1708e46de4d0787161bc2370d1c3251642ec02591e509e10b0e1048eba84c70dc413182c705861b82681c6a703190b461b582d099ff035c0ec4cfb8ef233d64068c8699e30dbc37246e786ea1b9a657ccaf1fd533ae30f85e18bc218da077c01d002e03ba3e0c69f219d0bf618e82fc859b0dcc09e82cd0e19048e1bd8122859f0acc167467987121f02264c4c90cf1339e1c586f10d2205d48534ce389d613b434383de99c316d42dd865699bb19fc2a7814120111bc62b886f0998f3fac3ec8137198d336e1ba878c99b332ac8008658890b10cc248848499ab00e406d477582ea1dd2668c2bb061d333624e8482999718042e04cc78cf63f8a65cc37b19711dd61c58691214e11ca370c77510161b82482c905100d330e2ed8216998300f410b4cbd8d4e061487d8a910a2132e63a28fe11fd60b243ec4cb589763c7a659c1371fc532be16587d899570dcc2a8814503a1328e2ab81452481327e1c283a08247048c800878c859b1d1c3b382cc9937003400a809c99331a1c2e04bf98aae0dec5fc81c2992b14c42344c91877e0ee42744c87871248aa3eec6530fb931ee004816698ef38a46fb80fd1b7531be173804705c93056009800901b92f9600f801101b113c62af846f0a6e13c2579c38115e52066626803d05c51fd659187f50e922062579c155183a4a5240cc7f506761fd460a881907320df45f24819903216845798ac3164a2c641c583790c62153c9334c6b80d20282633c7ff0fb131862ed85d705d1317e2608c5d879a40ba107c5dd0c71057e0af820f05d11f063e086ee989b0b8c60d82149897178431c46f18d221bc2342c2b50d121a141134c478dba421a622c4c10abe0f342744c41985a01c413f4c358abe3f8a618c2af05522ce2616c28504fe30a6304822e984b157c8274c219b1a360411c8d7e94df158c1c08a6e85eb131c2a041ab85ea06aa4bec97d1302009260bc68b0ac2305a60ecc1b238a0b8a60dc2e30bca0b9a60bc1631fc53056561828f15ad304e01d81669823157c2334c0f8ffe20345b94bf98e962fe240cc819164530366d18d95049e36a2603c551180d2eee5f680391775302e2b9920a981315441b68c07827e0742601c06300ce09fa5ffc1812169048e1bd812297fb0dec7f542b9898a1a6434282b897f7192477c4bc7816e2f1a5fcc80b0dcd2fd604e8bed0076075a5f8c7ff101a11ca5f6c03901391b7e84086de97d301940c54be58e020e9a5f1cbe3049a09047564be39b0208d46bf4bdb85ae0d9a5e4c06320712f1e38e81c2978b0e4c1d34bc1850a09fc3048bbd80ce08ba5ddc01301b52ede1fd8614976b05c47f947ef8ac21fba5c5c2b7025a0b8a5c4c36f0dc52dce2b8872482bb1a2c0ae82e896cb18143564b4b8a4e1432328c5730ca12066561869b14d11f063e088189687149c29b846e935b08144d64b3fa002070a576c06301412a960e09253037929e626087da942b155c1bd8a1503a11f1e93c91eb0f8d29be0af92be942b) (ReplayFast.packedGroup 6 0x19743c587270bea00b46278bd500a2331430686dd0db2195c67b405180c2118c110839d18d20bbc27a80b8805b17bc01690e300a242341e384bf0ade10cc2a687b6922b0b6c6aa8d510d5e35623e9c2db1aaa1adc6ac447b96d62d9c33f8b4e869f11ec3b942db869e0b6a28ac5151a890eae186824120f50d3e48a851507ca077436c8d4519fa3534216803d0fa60eac6a8867720062e4410b8c4f05820d3a3e9c5c703ba1b7436c8ce50fa6449466247d380c21f4a5c8c047235d27c63248902922b14546a2875b8cc2312c6a4451585b60f162ed86dd0db607fc30b85c10022085217bc83d0c5e20da16dd28703bb0b6c1e291d70bfe180c02582c107f646d40ee82f7236235545ea8c8519ca33140d4875a878b07741e28d1088bf14f429584691056119a17bc52b0a72117a16dc2db03ba0f146778d1a85b70f140ee8bd504e7101c68b41dda30a27c403183c507f6077413991c105b6176c88282f707fa309c2408d3c85ef307c2408d0885b733cc680427383ba0f143d485db0bce33cc68d41dd93e2018c0328067078a0fec69a80a5023e31240ee83ff23820d641b1827f1976307c139823f153d07761e289f100c6019c0328d3507f6029408f801918d2312436e86db03fe07746648c190bb617042fe8481199d0776624835906c609fc36e86db0a660d7c29c81ff03ba30bc2ed85c10bfe17f418a851518722e4461b41dd84e631241ac836304fe288c54f852b06a2077452c823b05ee300448a8c89039e0b6c62942f78db20d642998adb0dba1b6c1af853903fe176c2e085ff062a14545658ad509020bdc6734c498a560d440ee835906c609fc6118cbf18c62fdc63e827314b2288c54f81cf033e08fc6248cdf2362346a48acc6d19920d641af891519d134d61ac836313e2018c033827f011e3fec14c49f1878a0fec4f883b90b5616cc8f0861b1a89340668083fd1a6927c61fd803d01420d8c29e89f123f6482e5f9811d016927c601e83fb01460d441af853903fe009410889f1026a06d440c51fb87f600f405183c50a5614e48fd804b03f646d2902cd171a8a100c8dc51fb99fa345c1fe8d30878b47c48fd920523ae181c6a68661078a3522902d1eb1a1219846258d04a3f747c48fd81ff0db61b741dd85c10c0e33da8fdd1f1081a0fec39f806917a947c66a291b783fe176c665405180a206848db45f587fe17d2665c6dd0db60eec6654c4b8dba312a8f5c6dd01171b6404551b7881a46da677cd45080e2f525c8c2f909f62e42639c69119de335c1788c729a232f5468b840119f92e4613a8b9094d3086c5198b0103c629a267bc6691a9933ce67b8403081233ca67bcd1107fe33da8f0cd1707fe33f28ebc6dd0db607fc1dc85e70b8146e66a482dd1a6130ae662859d18551b5e8da84ad237117ee2fd82330dae197c02151d3802610ea8e6c2671bc9471e2f19168a38b12843178680941718cc3188a0aa34f0dfc0eb4ead984209441228eaca127192c3984af986f218c43404a7d827e07945fe901705d513ce032803b09e5239e4738f9c8a0f141c908475987f608343ac45d38052174a473cdc908023e0a3acc5ff0c350e762fd9092865708342ff8a7c841b466457c820d0d6a3e72106c6b50bfe1ac435c86190bb617542ec820d0eb246647c191a70ea219743aa87330eae1dc47e58fcf1ece3ca41fe82c7006e099c7da88e7014a065c3a9832b05de0a6c5de839d1e99239e08f811d1c02239c71951a78d6a1ac435c85db0baa17643ac8f83234e3c8c7af8fc7006e17428d3cf2904ce010a8ccc5d90d6a3e0c35a8dc90d6a1ae430c820d1ece1d642ed86b1005a100479491991f9e1d4c17791a6a3870f9c6dc51078d721ad47b34af98c32441a106c619041a49a457c51b38e8a46b63e68fdea353156c93d51a79f3a442c3f98ea505e23d328d1c55f08dd467e2ac84e89a330dfc68c518b8a6e14a427450478aea48926d9c52f0b212f9e64c92a0821b04345f34d9da08e36746d982351b55411e823824d04823c12823cf11046e3cea807c067045931ee7b38c7b1e51083610687598d6a176c35c875898f709346e447599e52091c7b345c3802a31ea106c6b50d621ae430c85db0baa1764557918b0b8610f47c18fcf201e13347c1867f09aa3d9c794843d073600dc10687570eb21dc482386a90656065c73a91991b9200ec05180a5002a49fc0b35199880206847ce910b1d49403e7948fcf1ece00dc2e8900f0795462e55391818c5e3f2a8bec37d21360e9a8b7c55922dd2cee3198b3aa2df13a42978594a2d315647f151658aae160480a87d8a2234b5431b86dd22211dd61598774a2c318041f851458cb219fc9325141871a08aa81dc561255d1c568e7903a8ca30e34328447f870211fa264c3730e290af615e84c8a1a701ac86946818a921a021e9c3d31fda009289fc24b04663d1289cc86d03ca2122896ca6d03ca28da88dca1f03ca295284ec56d213a1612887cdb5081236fa886c3790dc5440e1bb81d2a1ef061486550f38ada2ac2878c349061d057619e815c860b004c182473782921cda875c8bd03d621b2590c56d0ad22c82874c5e307c5439e2b689dc9bab400493c4d6d80e242ca086c01300120362080c1011ada04346ea50e5808a0f7a43bc46510ed4376184850aa1ab094411b8f44a0ef41bc6da90771b7d)) (q (ReplayFast.packedGroup 6 0x1d3c4cc854510361d6c24483b9077641e46df8bcf17a60ebc473875920e61c046e387cb0f9a254c4cd86770d261dcc7f0836f0c3a1b9240ec99d0b7216cc41c46458b660eec6e28db912fa16e41df89bf1b8e142c2bc86571b8619dc2fb85cf075e192440e86450d2526fe1dc83bb20f21d646df49798b560ee41dd90791b7e16e41df8a3909d2149431b8dc112f21d64285497d877236d24bdc6bb11cd25e64bd862f133504262bc81088e9f0ee41dd8d110e9e1d6c3de88e692333b3476a84011b1520e632b86491b851d6e1dd83b90eb636d46dc83fd1b751d6e1dd83b90eb610142058f6c8eb70eec1dc8f7308023e423a7c3bb07722f321e3c1230b7216ac3ad83c70ab6157431b88890c5e123c77043c78eb6048c2cc83c70e9e20e43b68edd0b7216cc32b89190b7216cc32b83bb1db211e470888610c92227a48cc4751dd121861dc83bb084e10a401180190022007c078809b02321f5435d8c90907719247714839878e23023f2c55b25991d6e3ad83c702461d3c442855d0eda25d42dc85b30fca1ef432b8bfa8fcb1d6c1e381230e9e22142ae876d12ea1f4e2dc85b30fc91d6e09183c70e9e16e42d984ad0eb622242ae876d0fa626243f2c6570c92323a3adc123078e1d3c25685b90b5618dc317875a8fa716e42d9876d0cae12cc1dd8019003e1ef476d8ef9090203c470d475b9dee322c3de474f8b7216ac00883b9003e071c63c888517ae12cc25680db111218dc5f584451a8d0f1e3ad874f19060f1a3a7c3bb18fa0ffc3a78c88878f3bbc3de83bb0e9e0f1a3dec3bd077e16342c7854082470ee476681230e9e1ef41ff8ee48f7b0eec76a465f8cbe17423a7c3fb0b6616ac30d46cf9baa122a2b2c557248a2dc2268c7eb0ce9048e46086cf0f7a048c3a7899119b21fd42688991039a0eec0118011077210a404d886102ce04fc73444d18f7a1d3c091899119b21fd43ad88c106f6155c0e681c50da216e42d580230032004400f84af12fa159431b84330f1a18bc3ff88091a8e322c38e8ff517fa159c26887728e9f1b3c460874f09663b723a7c6cf0e9e3b742c78eee8e9f00440e6801f11821d3c06d86cf0fa6231c05f80c310591f4e1de83bf04e237dc2c68e0082471f4c09146238c923eea091c7e50f7a188c09147e587720efc81787b71471188e3de88c106f616e42d985ab0046006400885bd003e188c257897d0f1a202438e848b137d188e3de84cd0d9e16e42d5883b0c4618dc3178fac82130eec1df81088f7b1b3c2ab8fdd12f21ef43ad88c107721f343a28fe10fca2ff40e187d916e204dc05b867b0c5213c423584af10721a6c48c49798eb625e43e687451fc2070c2228b7092f31b3c2ab8fdc8f7b1b3c2ab87bd0b0e159c53d47bd8eb60ee43e687e50f7a25e253dc3bb077e161c2b4856d12f604244c4412380460064008801f024625f251cc55f1921260625f88ca8e9f12b43a746cf8d9e23023a3c7470f5e136248ac37d075120ee4c8862313011b3e24c8489122a1b3c41d874f8ab61d3a41dc5b90b5618dc0e6802300221f4c0b3837b10761d2c405878d12f2217409f8e489077070c05b8a3908fa20ec42e4a39907625e2367c4890b7216ac011801900220ee400f8861147218dc4be86cf0c5e3dea51cc5b90b6616ac2de8623132211f43a5880b0f0226fa48ac48907720eec24c8429013624543a7855b0fea33643118990922b07342dc85ab0022007c31b80db122a20ee3678a388247048c41d47f590761fd449b4a39877228e42218ed094730ee46ee4915893a20da3dec7451fc21ef45fe46cf888210fc36748f3a0022dc23f2c7451fc22ff426a87d88fa70ee41df85590f0a13ac3dbc67b026e28523c2c3b9077e467a3b6c6d90aee3fd23adc3b91d991d3e1de83b9259a11a4314873d816e1b3e59f8b708c470ef41dc83bf0abe13a460884690cf618a405b8bf88c3f00e447945cd8b9a37da2fac61f0c460a122f0c5a522d514560a0813d14f5138e5a88a73027e28e20bcc06702f1020e07e808289bf0de431885490dc9081e132802f0886082c3b6820688bf078c50f43cb8e661e141e543c79dca3b742018ed4878b3b9412a8ec6875719c47de42dba02e1602108c2471eb107e622d85dd07b6138c26f91110b1a12d20fbc1971c5602a47728e9d00ae03a439e874f03ee07e40e7839f1cda06dc7ae413980ce38ac09c80a300760b6c1a481d6827337f47729295012a084479082471eba05e40da8e6d02723a721cec2471eb90b6e0338dfd1c563b9401e803b1e4239b40eb824702720d347ae8e9d060230b2110c03707910776025868b236902e620b914881170cc482c4061847e095465b402da382022c01691b703ba122422f86dd0db2018468f86630171022e0ee802d0116346c1ce866d1a3d022e1108d4505b60e7436e808b1ac50e760ee848908be018216dc66703b908866a2866d03bb00b4698822103ba0e7468d82db17b10e768db8f8b17950776110802d073a346c0ee86c11a55077601683c503ba419466f835906be17fc3018d29075632fa1cec22123e1032603280c885b7077420d9286844308840168d1684431d6c8f58d4c81734bec69140618dba1782028c067230e0c0408e8c2d045100b60ee82db0fa6245428a8cfd19ca09546728d55177217142f786cf22da1f843ef87e52036) (ReplayFast.packedGroup 6 0x11441d048399b621f32108c24b042120de2a48547130920d60e385631fe9207e8ad80dd252920762d58011056a085417247838d161e0a40dc4bf22891e160ab87848feb19fc72647e58cfe3ae23e9c48f24d91ef62b180d503bd1e161dc83bf1a291de61be8778872f158c9534303856a0e5c181477d9e0e08f46cf477b813607023bcc2b5065a0b9a3b6c38f06151d562b5874f891a146a388d0170b111bc61c6909c863f35646ab8ff4845b2654091888e842f0c7c062821712aa152411683b9077e048c440903b12a2196440487a11fbe255210bc22d058203142d580110b7a0ee41df82170de223f4091889520762644346867f1d72082448e46f1845a1bc41c98701250216ac00882c1042e048c75d8871041221d2378c5490cbe08b41ba86f10e2215b4091874f0b0e1f347f086590dc6223c33d8a390f1a22223a7c3bb07721224214809b0956207a388c123113d1bc62d58011045a0b0410b833f0b7a0ee41df903b0d1a12167758ec7058e3ac2116c005045a2074002822d125e456c00289650b7216ac31b862f1dcd08b618f88bd02460cfc11680c5126e1d3c44a422d8ad6126476e8123090a0cfc06285b30b56006400887550e2212e404d9095213208b4378475595f221d2388d15b15f2242a378c2170de223b2242c37f06fa21ea1d7c86d178a238218fc31f06de031424289370a920ebc49985690b0a1f347f086e50c62242a242c485024621b2311c7cd1fc21962242c4850a920ebc1dc83bf20760ab447c88f70ad21c5c32c4485818a235218fc3af024603143888895112215242b486230e22048c438836f090a0c7c64f4711867a0ebc011801902aa1d3c3aa867b0e220ad4043474f85820314002896b0e9e1fd23aac3af06de15245c4880910161e8438f8485193e0c7c6bf88f8890b0cf4242812310da0ad4008838102aa3132242c3af024603142d58011127a21f449d85490ad216143e68fe1171219ec10a92b2875f12141dd90f702121d541d788e08eab0dbc09180c5000a0ee41df896b112a40ec4b18991193e1dec7f08659126e1fd419e874f813642621d7c3af0e9e0c6418f88ec8e9f15b42a4836f193e188e3be87a10932161a1d7c56d0a9204241b7839b0246031419e83af171219ec3118c9f0ef22034930868f0e0e1b1a311c31f11490ebe1dd90f702121ffc405871f075e121418f8903101a0eec1df856d24c21a3c28585251fd221b2242c3bb21ee22da1d7cc9f07420e244a142f7a0da160207ec4fb1d21031617b90cd05ee46a406284b30cbd031617b84850b7216ac31b8011003e036c1d784b7084a1ccc41280fd0e9e031431141138226043c6b5474f81fe040c6b546239ade042c6eb40fd8032007c6ef8d8f01fa03c470b4485838e15743b643c79b9a042c081848485ef16e42d98657075e001431182f712e2268c21284b30c9220f41e3874f02261f4c40d474f97be2f843de43c79df2044c6e942f791c2007c00283af0b7216cc32b86230e9e16ac31b83c70f0a006494384b301e2109432482f70b1a1ccc3aa8d471fe90bde7ec8dd31c76040c17b47858022007c2ae858f0f0a19247ec862f12ca10942598dd305ee036c0858e0a8f0b163c4ba8989084a12cc3178dd1022621023aac6491a991d3e3aa862391b6197c2cc85b90b66195c2d586230aba21843f2863707761e143a78fbb1f4a11dc71b47e58b7216ac3f246238b7216ac31187e58c721f923c2c64911c1188e2dc85b30cae16ac31b88c70c5e1e14311889e8f0b20d42c98575075e166446385530c5e159c36881c516e21ffc35d88cf0f0a10cc4c08772906b0f1c1dd83b90cbe10a42cc85b90b56156c31b883501361c1441c88371296078c42e4839911220de317848f1f5920d68528d25078d188e2478622903b048c442475b9aba19a46b146938aea142a1d7c005118220743ad85b90b560eec00883b9003e109c2568637075e20d44a5895b0c5e351c41b86d90eda1ef42ae80db0d26220241bcd470b7216cc32b89610c923f646b187bc906b12b42dc85ab0c6e0ac41d7c835106e20f417b836f078e1e346a387ff101a321c420876d0aba0eba40ec3bb0772197c259842690373be464687bc8eb71c142cc865f0966209446d875b0b7216ac31b801f0e0a00642cc865f096603c400883c701ba1d3c70480ff1c711d6e38285990eab12b432f474f8c5e18c448b4733918e18bc46d4693817e382232fc0051181187612582331e8d133e2ba850c875f21b40f38824866715742ca42ef8cbe425a136c2670bf504e67be84811c49031600c8a06800b004486b83fb0b6616ac1dd8139000a186c7c94005877604e478c83b91eda00dc0088019075e0fec0518197014203ec2d984091f222fcc08e8df31daa389c13291bb01521d443aa865d0e6616740628f41039e08bc1168e6505de09b40d880051d2d04e61fd85b30b56186c09c41f7890238a209cc8a5075e004400c83fb01420ee4267811d17e603ec05185b30c3a3c846fe8ee50466091c7a38f5d045e08b40da833304da04e487581f68c8b09946ff461d87fe092c78a44cf899e3dcc1ff8faa899f100c1fe8f78875f0fec2d985ab07760ee41d7861b20dd0fa60ba88ce875f0eec1dc83af20f225ec6df43af8776470c4be874f077636e46e285cf12f219144cc898d099e20742b583e90dd2))) (q (q (ReplayFast.packedGroup 6 0x1e2c32e805f198a30ac634811d036a434a028c5b300a22f5440a817984e64a1a028c05102f2197c8f0928682f306d469b873480a300140bc806704020d8c29e835906be14e401f918900a2482c8bc4615805a17242e28cac8bdb472c30a85ed19ad1fe65ea840f1a611d6e35e84ec8e67092c1198cc88def099c6a446ed8a5614e48a9465f8a6614e4891850f043116e64478d388af700b42dc857b195116e61338265180916ce2d58d450ce634c22d5c6c11ab115ee1348bee89c719343248b94896b0b1c5a7444386b20d7c347830d20f5110621f8b5687d3126c7ee43bf8bfe466430d434386862b0a069c005019a034a1ddc00501a2447a1dcc3b91d02360c0cd8e44877338fc6b981991af50ebe28a84e287430034863434f869e0e846fb843f1bd90e8622184451ee50d3e7d68dff08823dea1a1ca5703d62ae2196ca5703ca2882192c32f23290b3627d8ed4800b0b34002431fa4e6205a15fc5710da612fc2a285810f9620343d986ed0dd613f41a2834e84c312ac2c4422d86d60c941d04217894e048e17b8724821315dc37b4005800a22f2079c6491f9900461c7801081bb0cb482b40c58ada1c9202ac38d2125007e09b81d0800b001410b80c511aa44e400f40239cfa068c6e9401f80aa122406288d5003e008c2a585b90b5618e4091892110f6122c8818985016e2182011c005018a23540118109113d008e06288d5000a21d402a84890ada098200fc0c511aa042406288d5000a15ac011801f0459008e06288d500aa122410b8836803f031446a800510ba0154244856b0b061f343a287cb101a0afc603834306ee48ac492401986ee301a008c32d2349001600f839101ba49fc02a80c5042e0c7c46a8109000a20d42b1837f091216ac011801900223f6c0b5833b074e085404e83af0cbe3b2435d86b5103a15ea00fc0dd24fe031410b801f003203cc46a83e907760ebc40f40dd818a015425a83b9063e085c02a80230032004400f80dd234e05ac19d8df901f10ee61bf92170e66031418f821700aa0fa42d985ab0776008c00c8011077212e41df842d023e469c10a822f02d60a0c19d87e90eb50efe2dc85ab0c720fa42d98019002210948c6822f05061d6c6ce86c11e6a09246e8431f80aa20b42b09011023e20941dc83bf063e13a468686bf0ff120b6412856106fe007c44948258ac249fc0e380051fea20944164837909e2be4432482d818a23542b38055091222b457c88da904b085c06283af11a9207e77487fd9daa120470a457b8776008c00c818b0a2215ea3f4c7fd048e1e2612582331e7116f66f08eb704d63bca10bc5bd042d197e47290f30f1116f632f80c511aa20943f4865f018a2354412857f0b5616f434688db115a004410a88a51166232c104867f10da18c479947e98022007c40f478995f224023adc8e5052223a232fc0550cbe12bc04d87331a1a16e42d5863900aa122406288d507d21844084833f0eb6239449286491b9a094c7b5475b8eb61fa47f084df054624023adc675054627c21ded21b09bd0c7e02a80c5096901561dd83b90cbe015418f809b08510c7e2dc85ab077a0c7c1dc88370c72403202ac0c511aa042402a8925018a235402a831f109e1d6c1f4849910751d6e06288d503de0794416927f10e9015606288d500aa0ebc18f8055018a235493f913880ab031446a8499063e1d6c32f8055077600641dc8bed0851015618f875b0cbe0fec21e83e90b560eec00883b91d963b4c77180550e53085478f405581f61aa401b87890e52120470981191b1201544db475b877221b423547178e2e1b92237cfbb0cd23eda18fc5b90b5618ec18f87331f590c7e062849911a9001606288d5000a14ac2dc85ab0c724b344444005800a16e42d583bb0c7211bc94388910b7216ac31c852b095e212418f8d0d003214ac1a88fdb06b20e940db8bf488df16e42d586390a5600641de83b9003e1d6c237811b01e11d6e2dc85ab0c720c7c1f487330eb522560168ca0863f0d441ac831f0d820e9218fc5330a560c7a06ec011003e046c06e48918e66347c1f48d63090230ca447c02d04ce3c7a444c5b90b5618fc24c87331a7122161248233049636a2440cefd047a365a43ecf2f047e3c2243dc7450f9a3f72398c38b0e6121c60f28711099121b62dc85ab0c7121861de83b92345212600883bd0772007c233846f095e036241ec3430f190fa62dc85b307d2195a41bc5b90b560ee45f2863908d52096430886c90370dfc1d243e9818a2354084c109117a0b3615688a482130e4c380891502110afe43a826195f2226a084c701014e1b641c987010212008c00c8287031a206c130801102ca0afc2d98317045e2294424886d116e0fa42a588b3027a0acc16682331c7909862dc80230b7a007c13042bf8b72008c2de801f227209860e3837f23fe0e9c19d8261057d206e1c986a1066a0c3c1a587858e02484a1d7c84903de2092084c217021220f41d788411179042600292870b7216ac1dd83b9013610a42578109118e236c31b91808213001410b928707720eec04d8429095e10b408487010d8243ac46d883703821e1484c8137119e232c40d88b2842f085c46d4841872621021d7c6e90afa31fc380833f075e21860f4882490bb152c2a2888e90831c0494047d18f3e1f4241ec1f310491e8e3d1858088a3) (ReplayFast.packedGroup 6 0x3c48158ce1013e1ff448c8e8722ce2152422c833108a21ec429855924f62574670864912ae16ec2d6890f0c7218c4779485390a6255c49585ad001e00842df868d02d6226c4a64869827a222a422c87b108a15742dd85ad03fe24ac4ab890f0c7218c493d895d19c21924798820911dd2116422886903c622e2422c833108922960ff8d851ae242f46c984d51261227e007802102d616b42df868d10aa25b44968967113705043fa488991ce4a1a43cc5bb0b5a18e40ff8879111221cc1048f34906722841578832912f156c91048959d5a308475f82371d6522463a28fe1197232bc757488f8dfe4a8a444c8970c6221ca43fc8ef11e21c144734833906621ec92e88ee906721ec43f925d106521fe43d888f0b6a16b4007801711220cfc495889b10fe12cc2cc86c1085e10c42cd9019205521fe43d888f11220cfc495889b0b6a16b400780170b7e186c4a28613112a1bfc2bb927b0ba247bc2cd888910fe40fc346894d20de2f8a44dc5b50b5a026c30d89450c26225437f85770ba247bc2bd887f129a251c93e890e912b16ec2d6895d112a12c467089470c6e19243178fd2912b22544a248918b6a16b410081ff1122026c30d87e8912b25746708649092a3ee2448c5b50b5a08040ff8c0d0c3612cc85288b89113003c0108888911f49744ab48898ab215740b6487b855a228243ac55924f520962ac84c1194e3f8a3b6c201002e0084102838f104a0804102876c85fb1a4417e486d8ab21642432c13f028221e2430c4ad0b2121767458f18909f061487d4849902e48aa3e0c5790f8120ee2568598906f18c449c48359212213409e8872905b18e440e48259a060c3240fc63110c5207613482651d691f9610487e4901f11d46c342fd85660bf2401c48f24451fe630091168fe3282c4f7862f13e51f7624689d28f171fa447140db8026002406d47518f0641240ae4735856a0cbc1734717a3f21a3237cc6d10a9e1caa25ec3e5097a142a37bc6ff0ba11bb62b4859e829b006c00a814c8d530cf40de46858aee1c0c1c986f88d071d147f08cc68cbf13b48ea84e88bbb1d147f08bfd1fe21b8a2e8c55d24d517062e886770ea21fc434a45b98aee03da278c09901260092002c0af00820012113c5af06620ad42d885a5044d020e17491c109e1013e03783f28053013c01480828b3f15142c24597897e15a427f457b8ab612c42cb453d900647ba21ac17d0302034a002c00508690f4e00283d2829b00140a64539800a26b2299c0050d0513ce0028684896b00143ee4479800a23421b0c00506c1045600281148887001468e4227800a089a1b2c00520610d7e002903286b300142e04025800a0092171d03f0b5e10ea163c2711c5e11dc7cb427188ea11e47134221823a2bb20fcc5490ada1c5a030c4bf00bf153c8a240518ada1d3a021c03f07b900ae015805f0e6a0144016835106be328467285c9049e018468b90b70fc241140198c4f10020b941638b4e8057017c015873500a233f440a802d1942339412785c90db6345c2cf90b705820b1c3f0901b208a08843548043099a1a342ee86331a91018640a802a80bf00ac39a805f0e6a00ac40a86111a2e33bc337920480bf20548f0402b8e6a01446ac806100be0d643fc8cc519ca00ac5ea802d0a7a0d941a885330a560d7c29c840d1942354467e85e3100207e43e482e3189e352413882c504d62caa015cbd5005a0d7c1a8867b05ca01842038ca11a2e00ac16385d10f161d44885865d08c631a21acc73500a200b402f80611ab233945ea8ca1198a12d4221882486170c6464f405f8e6a01446ac835106b2018402f830b16620a9c1d28b5a86170d641af84f30616018429985390af616e42f6d1ed0a1916e61af835906161b6c36c86ad0c0a33da2bdc6110d9214e4299850f007e184401686dd06a20d7c400820f05c61bb48a48ce50bda15ec22e85b90dee203a2f6c6d9165a2cf459b8b2b0d2217b202fc0511ab21cd427980610cbe1abc40e805f23c1207636c8b6d06b20d7c1858b550a6614e42878c7316d1197e028835906be356439a84f3061600b403083510a5614e417284e90cbe2d5423d8ced19a60bc4638465f80a21cd430891e100d2207a279c02d00c20d441af84f305c620b441a865f169e4784885881c906b00b41a886db06be13cc17185390a5620b4275868d0bba1694032853306b21b641d287070b262fcc81f857b23c22cc2416c4f300ca0d4429983590a561b6401f86ed01420e949188706904b1abc6aa481fa2561b22163c2c719c920761af802d06a20b9444a878b86be0d641868ce5198a355411a8906896b00b41af835105ca33946a8824d09691cd66a280511ab200b41a8835f0e6a1aec17247359ab201446a287350f1632141cf8ce48f1722541ac8351074a33941238b4c8e6b1aec0168ce519420b1e1638d508cbf00b432f8c97195a0b2461e465f98ae0b1c1658c428c2b180c5de45ed805a32c41628c588b57099455c42738c622bd2028c0510b563512028c051250e017c139405180be01422d9c32d1585017e8f58cf680a316cc0288bd5091219bc8dc91e080a301442d98d590d7a1adc30a8d550b3a017c5ea459d805a092c11f8c9280bf14e4299850b005a17b43f087df208a197402f8c9d197e46ec2ce90c517ee308c631811f0072018c0da809e80bf)) (q (ReplayFast.packedGroup 6 0x8dc6e44117871a045a299c4ab15f1148e2a4921b0cb113ce3258e3a88cf06846c5445f8a6615841af8fe282571fcc86e40578256015c384445180ea449a1e3c41701410e962a984330a450e8e36387590d990646006800903210bfe18082ff02690da6535865914c90d8e264901705d50d861e1856486ab295422f8aa28423084478f4351813606fa13ac33104e90bae0f282ea868f0c743ba401d8ab2007218cc337109d032601d80c8829b00340a6430383c6302206ec38f01b90b462ac920885930cc4181424986aa0922145c06f0e2909de2ed8cc084d7106c894426384d6098a13ac39509e509261b18360847b0e4c3808286840b130c275415d82ba47043c1420388a21612007c00f121e0ab4471420184ee386413a8e0e83ff220411982491b4505ae18c82b305a1045e2559092821f0cdc65e40f1a5321642077c4b1112d03862a483e881b319042ac91f6813f20746ef826904ce376a044c2b319b9014e2a48b8880433724752819b1ce900762ba8590802f0de48e2400f801e0e4445788a905162282007c00f06a20ea400e800f0d82005c450401d801e0d441d24017840207fc2ce87331949003e10081ff00a6036407788a9003a0df41bf83a30042003c35f809f002e03c2007c20103fe027c078800f002f05ac83f400f802e003c051810f03fe0b2421185bb103e20dc277886510d10086077801d0746487a00ec8a901de036402986290b5a003c1018017040a00741b383a90a7614b40e3853f00060224070811f08ce0cec08786bd0042026c88483e0804307fc11e81c7021e005c01083350316045c40f423d84ce31d208bc2671876066462d410f801e00840db816481df036402983a506d20df41bf80ef123e242408780a710e616d42d68201040a07fc38287010d6a246c491830d121a0e2c11e811703d20d1c414423d8ada155c44888110f9a1bbc3318586821f08040ff878a81df014c31888d681b3014c06c83c7014e0dfc1be823d243e027c07780f111c503be10081ff01de1afc442810e81e30084007816503fe21bc475884b11f604f407885ba847b18dc90f8835040207fc2df884b10a20b2c11e46378cf6003c01081ff243e027c0b286371212045c77d423d9b4208f4784463783fe099c72a45bf84ce3aec0d18da08b77099c72143c7875203660298201040608140ff80d906ce2f0c45040d987460df4100820503fe03643f486b5061a22a4318820103fe24e449f82090636220206cc8ff0c62238a029c0271ff2014c06c83a3114216ec2d6820103fe18e46ce40d9a43e0362077c0ef0ef903661be809f01b20df41bf816a81e321bc0f2884a80a7009c7fc805301b20dfc1be80f107460b2604f921f02d7045c0b582a311f505ae0b581e510f221ba0b5c2a31095045e439891b03ca2132089cf01047e3c82087c20103fe21f2078c201040a07fc05380f1105e209c08787e9063620c435a830c81e303c4087c8a10b7616b410081ff0c723c441198f3a81e308040ff80f10fd22282078c0a70b7616d42d686390d760d1c007802102ca39bc0ff81a510a20b141648f3281b3036407885bb0b5a080411986391d8103c60ff85bb0b5a18e475a40d991c60dfc1b4886f11fe23cc47f85570b7616b40ff882d03a5014e0138ff906fe014c157886f11fe1d344714053804e3fe41be837f013e003c00e80fb01b216ec2d68639022e043c07d820103fe044c6f38de91bf608cc25c84bb087a0fec2108df10552014a044c00f002e00740e3808881df09241198dac813f20cc42285ad0b7e027c34680f1001e00840b580ef10a2217c42588630cfe08040ff83c70ab645744218be3028a394c11b8e5a878f218c2dd85ad040207fc31b88590c5e3d4479982371b9d03c600780170146145404e40ef9066211407785ad0b7e027c346800f004205ac07883e101e21c141cd85b50b5a0804007801703fe186c05186c301e6442c6bc887e81e3003c00b8515013a03c20c9c1931b5e06946ba41938326068c72f40f181e6005c01080f107730cd40c540f381e606740d18e4081e735d40cc8d7c81e3005c010876d031638fc1dc819f1af9027e07788450e0a20cc00780170ab247e493d856701e2027c41d809d0b7616b431b8ce1078e03cc41f43c791ae237446186490aa618bc1e3409f81e220cc0078017013e16d42d6820103fe186c6bc88a08b7b06a40ce8e9081e3005c42287050a4216d48158599106616b4007851509624a1c05183df11cd03be4228705106616d42d68201001e005c0ff80ef0a2a028c078855d06fe05dc8fa83df2056246430d889511e103c642280ef0a2a20cc2d6800f004216fc0ff81650b7a1a34078885110c6213442f87e5109516f628a87050b5a003c2ac91f90b3214bc258810187be13aa078c021001e05942d685bf0d1a03c4080889e8a2b12cc85241018b5a003c00b83fb0102028c1f088a481e316b42df868d11fe23d447585150fe903be00b8833108a003c00e80ef06fe036404e882101e20402077c845040616f429682050a560d9c1c880ef001e007442980d91066005c410809d020116f6007801d10a60364010883302ca16ec2d68639108a1c142da801703fe47d493d80f1205633843fe8e4b0b7a20d2429c8450e0a166490988330b6a003c00b8021003a15748ef85d123ea224c22e81911076) (q (ReplayFast.packedGroup 6 0x1ebc27f841183321362164c8d911be153c14383b70766234c2b488450dda22c43e587b309fe05c40ba82c911690bf646982878f2a0a1c3f687e511be0eb42088684850f1f9417e83b1076e1b4c3ca8571050e07142a883030f56129426c84d70d2204dc0a2867b116a1de4458428790d61c6c2ad84fd0f2a15c441487ed0fca0bf414383b1076e457493f8137117e208c3c884d9108e1e5c3d8471b91b2231427e87e505fa0ec41db871b0f3a1ebc435855d24de457238dc7ed07620ed491e44fd8f2a15c43f683b3076a13f43dc871b0fe913f617e854f0f2a15c441487e5076e0ecc27e869111324a244a048298e0a1f923f6c7e50e0a1fb23c8c7e505fa0ec41db83b322ba0dfc09b914709b21eac3d984fd0d2222d2208c6430d1e1e42181c3b7076a1b4c2b8877285fb104418182fd12be21d44a7441185fa104446f881d8aee47e23c8c3b707660ed42b78483258a13f2252c3b7076620d2208c2fd132e264c3688411111a1c0c2bb81c5094a262c85284890b2a156c4bb856f1051104617e84108ed71c0c2e844118e0a174446f42fd8fca1e5420887910e0a0edc1d988c910d616841bf857f1162484c42388b502ea0e2c17e876b09fd1fd632484828f2b12944664791894a15c44664411894a1f9420885670ae247e44c5441188221f9419f87050da60a1c0e283b7076a22fc46c83a30aae19ec3c844118fca23240e286d3094a0a1c1d883b707660ed438291ef0b32159c24488cd117e211c46c85570fea1cac0ba8795116a104419a81a11ecd1fd636985710f691f9618188ba8f4b1c1419944a58aea12942ae85950e0a15d4252855d0b261224418830312922444319895907620ed42a9924524f1129618188bb10621e9411e8987113a268414384a512e51e96418881d0fca0a1c3d247e5838a0d143fa88868f4b19242b986d307660ed43f287a50906125624a9286903b207444c8555130520c62ba83031176156c94d47b5876e0ecc3da47918ee6319a3c1c575219d15961b2802507ae13aa181c7910f060a1c18185650aba49ec4298859106216b60a985ac8acb21442b248319066261a2b2c28711be159441988828acb07141c4885b0aae1592181c7911062215c42f83030ab612c491788de86071e0c4c388870aee1bfc8f7830312ed217e1438833117d216e419896e90af1e443c1885b0962156c1438857245e217a419c4951065217e24a883310cd21661538912906315743c1885110a6406441888c50aba214c2c985310a5e0a1c1d980d5112e11a496a90ab0c7216bc1f88f970c92237a418c55d10a2214c80c828710b225a44c589970ae2125441848598f0623140bb88d9070221562a788451161214e3c18489096220cc4c348518f0615dc37f857b1189213e0158540906715cc418c3b3076a20ca3c8c823050e223c3c888de8f2f1e5c418484d87e20fcc2d2800907bd212e1ef82d0909301cc81f473f87ba0f6c004873e908b0ec41db86590cfe420a41ac7e5237d20c61d883b300fe10423a3c3b1076a1d1a3fac3b3076a123c2b9883124551e0e14383b1076a22fc24f874711b1159636983b7076a15cc3fa44a58c5e0ec41da849f0ac90a1e143878311be23641b784a5118a1e343d3ccf50ffd129646c878311be1b4c14383b7076a209c2b38c871022129443581c50aae1caa252c2870f06237c64388111fc2209c29884a50966236406a88ab20ea18c44228cf08f0720fc252474786de154c3c144a58f4e12b41438823118a23641b7855309490c0e1d883b70aa204fc3a383028f4f208c86688df050e1e461c4922b0f4e20d2252c3b1076a12943c1c62f248d1aae15a832f0d551cf61e687830cf61e448c586290e7a41d2422c54f1191210e2478c0a8f6b1f943da84fe850f22ec14385151045113e93c8635100e1e7c227483f8966433241bc7b50f5b1eb426c48358ae60ecc1da864919990a1e14390a511750a1e24484ad050e23141d883b3076a236446f85530c5e19242b98447215e120a143c8bb095a23141d6864307261c0c24483b107660ed441a8555017e11243cc901f090615bc14388cc906b1c0c2e8886a9067321c418c649241d20be2ae8592905b156c430482987620edc1da85530ee61e6491e48278ab640d2410c09b0375207e1788f40903b155c2a988868ffb18bc5b847f58e5a21223dfd2010f7d1fb624485988c3b01f419381ae82271874089436986d2296a272c45309ca41523f2c3b5076e1caa3c5c37b0d011e0e2af8a150fb204dc4048bc722ad1df632c805f1012147c3d0859e8eeb01bc3f6476d846a425a3acc45b1ad11d3612d80b48e671ccc6d782371e191cce11a82411b311c560238cc28e130c6c92446fb8c2e4a1a144c3530511134626888068c6f1bfc08445bf8c923f622ddc5bb0b7e28640a28a4a8b7f04f40a08a928b772a1c521813f1739117e08c8bec801f003c22f4005801e0012278c00f09e110d60078434844f003c11343bb801e0eea069c00f01a516d60078cca87a7003c1e94275801e09d225ac00f09690456007811486cb003c1b2435f801e0d7a1acc00f06b10096007802480bb017486f45ad8ab6164c298835d01aa4934077400f91420a8c007459d895e04a229fc55d203114ee795853b1e9e08dc6e5453b84a208e46d54535870205da1abc3570a6a1bea1c6cf4d1e52) (ReplayFast.packedGroup 6 0x98e36882628a7b156429e43af832e0eba3a9c24f0ea50e26127918e870f0e1c1c48ada910f128457d44499ac2112414d8ad088933584443888d08922b62446c29b1ac1222e09f8b98910f35840f8829b144522161488ab89107146c55c48818ca20dec693487f8c5e2e3a43ec48d140521ee15c868906b121e635b850e90e7192439848518a8e2142378c64b0de109be586826f245521be0d08e9890d7149486848698cd23b8a433c03f007613aa432c06500d24892120c6651f5d0896772823f1d7907fe0ff8225049a090478046a38d46083430d4863807e43a2430cf1f10c2093c11a8f4490c33d6411c8f3690bf46ac285485ba17e362a42cc5a90b62186a42bce491dd6135476648558cca19bc7dc41018d0e0402399c5490a8e2942112c7331b4d0626112818921f51e46548860313ee432a118d0250d6a180c11885108b0705043c8858290a713048a8485189420152423c59f202e11f2422cba7174a0f0c5d14325884e00fc21742e7856a1a9c1ca8331064a46941738c6f01c520f686480e290730dbc8e248378982142c03990ce8f6f31143db8c5e906b2bf456e8cab14bd20ce2a58545151920c601f913685eb072417a4829807e01240dd4823885627044d8813d13fd1fd640a8f428fdb18bc67847e58b4a0f8a3e8c625016702cc21d47bfa1ee205418c432186de0e1419047b58f6a1c8a3dcc52723251ed691c8a78845b0e2411647b1805a2f6a30bc6170c320d62262c4c50a1d1df60a0877c8f5b0b8c2a04325830a0c92185c36b06151e660c18798864315ac101c32104051eae25390728f4713042af81fa8f3b01a4288479982fe00923cac5470f291e5e0bf8147037913c601284f125590c761ba8d270189022618e80888f2b496c0624791a0d6187218ac2bb06291a5e34b84b48e8f0cc48ca471b93ae0abc1548b368e270df494e45b78b5216da385c03f03811bf63148b428ddf0acc651468186f6155c31789050f19193e572867f162d15467ff86588a3b14742a845f7a02a49e22d1c1550379075e09a802480af075c02b400783ae001a2a8c1d70b45150e0eb870a8a3b075c38945138a9e19fc37344fd8c5e154c3e187990f3e2034403883d245512968de870f20c5098626f88090f420982224c36f0891124e32786eb0bee120a234c56b0a65113e1bf921887270e4c380928c81bb0ad417d4011802235b406e44158f16199473544118932192473543b78c620de424c8680876b20e427342fd8e0a484a0ebc1d7082a0bf42a581c5076e0ed446c86d1082111262b591c4888f1a2c6224415882a075c17e854b038a0edc1da88df0da615b4396880911561e0446c441583ae0bf40f281eb1176211c1fbc701243d0ece345877887631a8c34c835881af033c06b8024854b0f34257918b08d10a1e0aa8737252a0eec0c1808f03750766249858683af21ac14382fd11b20a940eb88470ada1b4c2a483b1076a208c0ec81f3117615fc46484491162456c94a88c5016e0fda0ecc5490765075e20a83970a92076425281d683b30e5c1c081d9116211244644415882a2324224884702aa22c220ac157108d0a962a4856d0da60edc1da82a5082a07bc411927f0a920ec41da8447016e113a223d27f118a40442b0856d1192123422342a5854a1b4c2a4856d07670edc1da8414854b07c445d41d98ac2152425281d8850f21ac15288df050e233411e88ba850f236414382b111a60ecc2508746876715244668823118a0ecc1a48176876715ac34f85790dfa190c24c87a3076510462b5917e87670ecc1da849909050a96152886a84c307cc13043f789461042164c79b22250a9615282c9050e0fdc94b84fd0a26260c2a3899e8a270a1c2a4855312fd06060be8181077513f625288d887ef0b24152828709fa150c28b851d17623fa41fb899e89fb232446c84a5252a2152252c0b707620ed4227c8ab089e23121fbc287131e0fdc49a42a58592158c152835d1fd20e5c09b88d9076e232402f88b0854b0b24252857f104622ec15288aa894b232446c915b10a911262a7884487ef1b441d883b7076a153c33f87be8593211c43582fd0ad20b241fb88bb11b207c41db83b50da2152420acc8122fd0fde1bf83f71fb6158446443f78ad20ec41da83f724fe232446285610a8e404405b84fd082310442c043f7826e0e6c2b488c9104615842d081ef202222c405b841508920fdc2c4444983de1f3c3a1861d114510561d883b50a8e128c2c284118fa211221fbc8c5117649fc255882286070d7c87c42c9850e234c16483b1060633e41648303099a13d41d984111a260fdc5e786ef190110461648303068a10442b883b3094a144c20a85511a811bbe2a283b1076e0ecc0ce81a3106e165a2a8c54507620edc333909d0dde068c3d688108a270ecc68944a59a26105c5e743038a8a15c436983b1076e0ed418187b50f5613640cc917e87ef01a41fb85128823151416485710da60ec41db84a50aa20c0c3da87ab082115461d88cf91a5a0ecc2a884131a25154625282c90a8a15c427a83b1076e0ecc68991150332476c63244a5859215142b885830f96320418144478a8a0ec41db91a7026e4452164c28707620ed416488d310d607bc2b481f10a8a208c45d927f118a129427e84470c5e236227ec287091a234a252c3b1076e0ecc3cc879d0f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153451a862f018115362a686e7a3be02dc51a84fd134d15364438a37145e28d41c9862f134e283c2a68a25017e19fc37390011a1d030631e80df018238222dfc5bf14591a1609b92068b7f224c5198685097a15d42df83910e0a47e448a84e7112916fe31e86e901ee1c142df48938d0a12f411e8a368d0b1a1425e8899146516fe44985be913314549438a2d0e0a145431e889311321e5451883e71f4d226644986e901ee16fa342c4bd146614549438899149e294c51e83e70aee1a143b583930c7a29448fc9211143629140b48631149a05147334899946e15dc3b5839323f2225644f8a20908710cc32488428fa71f4c3cf880716e1223e11e871a910f1dac51b48718ab213b22eec37b0bb91e563ca83f0907319ac778479ba07e430c6994795809e1d1a3a4ca17148e051452047478c0e205414140c18e8e030405f8a128e8f269406189aa8c9f1bfc95845a38d3e18da28ec161115914663278b1287db0fb4544814115290fb609e813f173d0fae1f583ed0a390d160b083451629086e2b6838b0d22086c28c822a868b05842d181f1068a2bea18fc31f0e490d162d181610ada22bc3ca8b11068a2bbc239834702ea1a444098ae10e3216847f98b0e8b47352c2d181611afe2c4c3e68fe10c9f137c55e45a382c222bc588421b88e605d410d40dd86620372273c37f23fd12361be9212859305d43488ff2831306b45574161915e05840f88547031235fc3e68fe1059213a2227c2a70f3511361538ab28593151c3f6418983e215ac41c8b1e82c322bc0b0818915fe15a444382c8831306241c988af031211342b487490c7a113c246837f0ad2146c31987012426063c57a81751d51113e2a38ac510e22ad2226c39315821d1c31984a1163e49e440288090f5e1e842a38581089a147c05b91a71a3204dc58b864f09b505862278547115e2bfc2b485850f9a3f840b0444f8b46223c273844f0ad21264164488f89ce113c4578afe8e5712e424c8fb4889f113c0c444e7915e1cac2b584e690e3128490d8cda8e9307942a3874714d615a4250921b0e91168e1c9818889cf151c27387cd0e8a168a395c5470ad216143e68fe109421d2443841898e5606243bbc2ad15611cae4528188835b05d40d6470d82ea273210dc69124a906260c488af1642151c25085810f9a3f8444c4189831222bc2b685470942086c57f4189831215b42a384a10da616043e5880d08e62adc28d8af48da722bc245cac105462aaa0c4c189068b0dfc90b421b8b021f2c3e6880d203e1b4c21986491ffa48ac24184f7068a1caa0c4c8af03121ddc2a38b210b0a1f343a2888e831322bc59085470312086c52f84990b0e1f343a2848b1571062636988af1642151c386848d0b021f2c406901f1ffa48ac324843303111d2644a878c8e1b22bc3a38b210a8e1c342c287cb101a4a0c578474783ca299a386c547115e2c842c287cd0e8a1d242d1ca670e1a2b92113c6911d450626241834509ee1dca0c3c2a71579057e3538395038e0e041988227056a0ae43a38189188e0d640c382751836057c01282e504b6168a458d1b309910c8e7f084de835b01f419181ac915f0224456caa705462af2455d01509bd22a61e08428914b151c0f8841090fb4a0c5bc44bd94520a9c51040898112128e51082a3143d0abe25e84828113022415784a3047a34fa251c0890afa21f425184b90c7a2244770487d893202242be84b910f90abe04482af03de271c441c2a3204d0abe2508089055e2b1c4ee82a115611f0e55c879b855a2a72157c0891106151c2b685870f9a1e6c3e1808911060abc54e48838a8e15b42c387cd1fc2353a43ec63d0fe23b823e1c0c10c661f0a40dc59f13a91b3e1ca90908b671b3c4ed45679366030c4e3444b894215ac2c04089889602240f8887c81130224250856b0591112e2a387cd1fc2112c3f684e9855a2aba225c7cd1fc202240b0cb0324f22ae20a7c161029e112607580ed00490ed63178a6a8593220c581408988920e441da837f2046206c11e921706761adc36086bd1a4218f416480890ada22442508f231f7a092c557851b15390b262a384c10ac234642d9883709d202dc2b383c109422244164844a8b670dfc68c90a307750ed611e85b3164e29ac2b681e5076a2b122d9c23d0afa22940f28a6d0ada128428d85b2914b08f44528a6d0ada128457c8a56914b08f43678ac70ada1284448878a8eef07945364449889208f43bb4795945a079453147778eee22943ca8ad0914b1ddc58a47958ada031440b87a11a9649c23bbc7770f2a2b6a451c9c903de288a3cac777094215b456c851b15651dde3ca88a0889b151c3d08777089922861488ac68f2b15b43ca41238a8e29b4250856d0245227e5078a35144a49f45174089964e2c74574808915ed1bae2b682f70dd5227680b8018913703048044899964e49e456342fb85f629b244ac37b06ea296a438ca3515ce21c45354305860a0482449c62f0c6628fa448c62f0c662b12447cac7091629b243ec56b09cd216e3248ada90ab129c583484783ca211a3c8c49b10f908c63c88230854b157c15243a58da20e92412c57510491ec633888548327064c42d45a385be1ec2233c3390b450ede2b583b688bf067c233422d83e208b21c9c37d0725018e031845e844f0e54113488d86f62242341c37b0d05) (ReplayFast.packedGroup 6 0x2afa0fcc6a7056a0cec1be868920c2416417341d9916a076459081f90a322b0455b821b158d146626f8af90dca202424487a10b3e35fc58b8a670e7a2c220fcc519163d0066480801906f218c40fc41d9916a11f42b6890314ae2b144238abf0d16157c62284c10bba2aec3e681d8920715b41c249018e8a1d2c3e6880b0b3e137c58d438592020e1409b8499116a161c57c87cd14d61d14850447d916a11f45934901916a227447ec3b714d523be2cf8d7f162d23a67878fde91bb28b451a92791441228612d80eb0872033405a40ed895e22dc093812901da034a440cc03014518363f98bbd0c1a1442428cbbd0505195e2c58656902f237454e47a391d22882367c2b50d9e00b41724785880a3e4a3afcc4704e91cce83089e08e5b3a6427d8f908447088c33286691f79088e7e2866f1f7d05be7c084fb1d2505863af822282470224130805502c2048c0b78393146e2dcc40888171fc21e84399872c8e6f0a4451047338ad2168493f844724b228b20b7c393024628dc0b789a70b42111c2b484ab05ee2dca0b0c1230ad215f469f88d50e6628a451a88cb1459048e0918161072607945368b7310220bee7f0878082c3048c1c9834503de49fc47e412383e215f469f88d502c22bea02ac2610112048c17d83930f461e1439b8a35146e283c4288055145a1224253873d14551e8e2d08785945e1bb43e5880d16e628da2a6c54d134d1cde2a4854b14390bee091826101121e8c3c282b506760df427a8737076611fc00888b50d1e35fc46f914105f61f3239bc785088e1cdc46f478586fa1e123d1c12304c202241c985190a921cde6bf87cd1fc21bc4477451995ea086c593401994d62c6c00c8ac48777137c55f42af89be2ada091c59704c1031626f8b02811302240628260822f49fc38d40c585222b02044c2af04c2031421e8089067206e408b823d02460a441a8cac511022b1a18fc1e914d906e614e88fc82e305c41a841178e6e055494a80cb01a20eec3cc808f037103161578261022e0c7c11e8b15018a20447f08518863f456c11e856b0f463c3c18f88a091ff276c0f48a6a91f323e40f488fd8522271a40ec095103923ee1798aa091f30a4452b48f794da277434d8ac691eb1dec257809b09b2049c479c005037d23c623489b28e23276c562871114d523864ed88e71589045e157811704c11a0e09b8384822f22bc11e811724fe1a0c475912d018a20447f084df06591a0e11e88af11c249fc47686f108fb22bc51b8a6d08fa2c742af8683235911f623e874b101623be26f8ac691c323b446f4117847a045c14888e4822f23b408b86f111c22b1a08bc9db022e2c9a476c447182e22d2475ca3503ca29aa474c3b7146922761db8fdf113a2c6a473d2c114d5239651081ef138d238e51a81ef13b52386378846913b9237e3788b2691bb137c55748db83d6299a45ac5490a9629aa3e0c125243a04a2157c2af04c20a6c57f42af84c20a6c157478194ae137c535472d941e28843c08a34888f15242a28b1a855f0abc130408b8af21a7c3e0844709820e1441b850b206e410404542af93d622a458186d10a9222d44578afb050e18bc52f8b71038a1ffc404880d203e0314582869f0af212842b5864d08660abc39648b593d614d414b8fe491532c0c2b588a389322be455c459d88d22c0a2cbc29b1109098656480dd81ba098446b44d981361672130c8a304c20e4c56d856d15b2152419e815d15662b4c26f87ff100a202440687b30f5e1e841bb8acf013622d43bd81bf15aa04dc0b884bf0b2e160426c83e5091222a245ac09b07262b6c19e90ed25062b2a130cad904c227248ad8ad10f8e2aca451cad9159a07ac52c915b15661d545684181856a0e040aa9295030222d21bbc54909be129c90d426194b207a44e440dd95920984511851d01ba228c29a837681bb0e4c56d856d0a3a2b642a4837d11b629644238ad30abe3f7c2b6884715a61f3406e868315aa086c56548db8ada2b6493f89c90a662aca130c2611445236606e87cc84c314742be826111aa235e56c83b71565098656689c915b20984559437783ca296200fc377003d235629a8a688dfb15ac93a41c383862dc405b86fc8dcb129c57c40839fc21d141bd81c317fa1b9405b81370c52020a388c4ab0e224b1a469c54b236523462b58846919f15242a58a8a919b15a4465c4a124361fb21c2c68b18690dbe2a283e8840715a41c2836f0a92080a464c04100760482362c6c5201515962af8564886b10d445980d2918f0dfc69041d7812a06dc0eb47698ed24412152c17d19a1083e1e69075086e11ac10782a4918b0d2c8b148c3801a00240ca404d80d6414c02648c1a21e36ea45fc04907bd22f66e08fbd048a3d2245dd0ff13f21a3245cc00b13cd22de04b809100491eee7cb8e2f08ee3eba164c2c90f76341a0c8c191217115c62d2900300d90ff61fe9286859315c416448b5903206e23a3c747207d22ce15d814b245922b69288428912706f40df814b02b6023c012825b1125229619b90ec913f130432f489984ba401a44ac4af079a4b22449c14b06ca034c8a148878e96343a40ec08f00491ba615a8af28b7f47948c281c0897b05240ac8024818328cc25e85bf01811b9e2ba87a48a9b039c51140c1945a153451a862f0e0a03022a6c54d0dce207451b454d8e0a)) (q (ReplayFast.packedGroup 6 0x15f41538342810f0a240438057106646cc41a40878512015c0dc817114be021c06e4289852a0ad478782b905123f7a15cc21d1fbd0ad602b82a185422ad2152c59708990a861db8ae6852b3c3c14681eb00ae1f347f08368851b15ac93842898f9a1d146558275957e0a7c554421d85f61f32101c323156906e60dc8adc83a30cdc1888395054a00920dcc1eb14b506be73482cb1f6106ae4f683b7141105762af8541087215920adc1570ac21f6c275868721c9020e2a485690746020c2c0415582b60f5c277413b86360872091c4990c921baa062c4ab0779021e33f856b0932459202bc057010e152c2a28547018a04ec09185a10a6a28bc0f789d48247015c062857d14d20b04091413b8a3a286c2d08a4c818b0314043c0570276021c69f808702aa22bc28e8a21146228b425085690a3628d20aac057010e15f409d88d4811321f45c34087810e022494a80d1019605520acc56906ed05560aa8381067a074484c414989422c4a044c057027615f41a182c104ea15f409d80570686021c0ae81490d5602242b480dd02b20ddc943415981ba0cbc15a8bff0136070425e88a10eaa36520a4c05702924a1c2be813b068603742b583768293057409d8057010e026c19e8159035607040df8149032a3f94038807303fe47048c6842c82bb015c09d80871fca037419e815d0afa0d0c38383770c623f2c943809b02b24a4c63d417194ca07ac57e415d8ada4ae40f58a6c81bb2c0c0f58a6a8113236c57f40878276015c160817122b60a240dc808701ba02242b481af0f9a05742c041af9fc2353c0f98294810f456c94a8c152112055419e81af0406021a144cafb03e6274a117c1f3138d06e60b8915b027615f4383872a82e304ec6b3805682b3056404c81c082bb1f740f9879080ab147402a413b858204ec091c123067637e209dc339058206e494880dd011205742d0813b072605c20aec2c103724a4404480dd045e0ce41be839302ba0ad4148856914ae2b1c1a88725157a204410b8fe1250e053404d84af0cf6278417287330bce10c20aec1b902ba0e4c16092910112037419c8171852215a45638ab7157e1c9434884bf1026085c38c928702e214020dcc2c1252206e406e428794ae07a44e3427585220372117c2c1252203741488ac483f315b418f90e680af015c00b80c59a96456c45a4057845e0b0402b88d703f202242b485850f9a3f8414680c4845f07e416080570112235c1c985690b0a22ac46f41f980ae07e41c9859711ad07e656380570de2235a02bc01702ba015a0e9ca57031329ac29989b282bf295c2bf8ab881572bd45938473163d015e00b805702be05541cb828701560a9c2238ac5157a233456040ab80ae005c0af828702aa0e5c94880ab15722bf45818aff0bee1bb20afc15f054e060615889c682bf005c02b81af088e074c4208155234e456c19e81c121520e0460e8fe90a4a149c0c086a902560a2432181f90c7a0624773863102bd07e64e38ab7158e12ac39841d395722c0c23489ce83a3023c29c8818835f05541c081c7056a0e543af873483030cf40aa91a722b6305484486e9032a119a0a1c87f171904ee197818081574a4457d40579e1e06bc1178abf002e4a4455c8a57158a015c563856d03f1015e562856b14ae0dec0e288a7002e47147ef84990f961f343c5901f0f661d147f0862d0c5607440e9814d026e050c09d84d30cfa080c37c8ac101560fac06384ff0e5e015c2a18647090d08be1db801725220a9c5814203867a0ae434f89b90caa194c25a887b18c21b220d7c0fb035d06ae15c869f035626e20d7c1af14d623c452b41af9e1e1c449608017067a2afc25585890f9a1d147f08bfd029a04dc26a867b035e0ba20ecd283158d06be8e08ecc8357249c25a4189802e456c31e87f11dcd057e55782a1158905363ec910d14ad02f644d80bd1579022e3f9822f0c0610ba041c67b2099015646e8a3717e2289a00fc1ab035d006653689dd25762b1a00bc0190da615a428e8a2d146a005c51040198f46006400f85a1088e020c02a856b11de1f347f084df0f850156160805502be0edc55c8321156d020e045801f8f46006493f8a6f0582015400f8549029a045c6bf87cb0f9a1f3c3d98fe10e86137c4e38083055e06b454e40838ad20e4419d8381038e0ad423f8c4701060eea0a6c54924fe0b0402a823d182e057c0a68ac7138e2adc2558872829b053423490e6829b137c40487a10a66206a00fd27f14de0b0402a89db0956007c58f85690b121f2c3e787b30e8605340c48af4829b2c7c1c8833b0702071c15a847f188e2c6c041c2750ef21b3c0a6801104b600943478bb52169007e93f89db09560b0402a823d02be23b4593887315e900663d18019003e15ac45a808b0a322b0455c8a5705d629f410187cd157e2adc34583310105022e2748b02803f007c0ec847d01160e141db8a56870b0edc4688abe83b300640ec82e794be086e1538a5683b315b400f88b50032076440484df157207e624c841483b31c743d08bfd0d0623a200fc8b514d62b1400f847d0116227200fc019160622d4208401987261e8c1be88b503b207e400c8ac114ae2b1446c8d7e80332c8445a8519163e29ac5938d7f00321f341d98745003d07e60ec82b506760df4160805508fa15b40fc838513c2295c562868b108e) (ReplayFast.packedGroup 6 0x3163a2874b0f9a202c2c3856d03d5006628b856d0031017e02f89d08157014c020857f00a20a8c814405180a20fdc029405180a2014c020833f015615b41518aaf0e9e0ddc553928711421dec0a580ec81570a8c558405180a601042bf8051018a22d402b833f0b7e0cfc05583fb013606fc16d820920423c346cc89f704b21bec79040ab8ada4a1c055837715b103161488ada80a3015c029804115ce15fc52d854b037101060208abf008203144e384ab00a6014402b8ab510822b1c2b6852315890316020805100a649fc55e837f00ae2ad419f8841212a2b1c562831d156501460208057156a15140298a5700a2271c14384ab19561d143e686ed0b0e2b042b6823d158d0146020805300ae2ad452b8145158a196403087ff15822034175823d03b22ada020c2a900a201044ea4051808205f40288053039607542a2856b01890146029804102fa072c0ea8051051e2b62028c04102fa014402981cb03aa12ac1bf80571a42038478f8aaf067e3c3418d8af503e6158c0a990131fb6033c0bb814709e21c6a0f9c63d162618cc791417790822c9c2be84b9057e054c809868f02ed0756420833f06fe276c87389dd0cb21ffc4068725212a27220e5c0570552272a0bec05700a601040e5817d054a23820e5c33f0a8a276c4d989cb06f219fc26f81c519b20514402880900c21d9c38e89d703aa08f44ee88f913920e4484a834b03ea27341c582b32476098c169417d94b64b0c2b6856915d208f4572405f94c22c342b692c280a3010402880531082151402b9287039607cc254817d0cfe196429188050a3e15b43d7805f09ae04dc1e1915d0ac62c520bec4a90082014c02b857d02f907ce029884121ce043e087928683972b9c574856d06ed05f61bf8d2101c232d2087c37713b50146029804100a2043c11e817d039607a60c4856d11ee2a6a0e5ccd90e2105f694388ff03f20dda087c05100821c6c08782cf0e21043e943871b0ad20ddc47f405180a2043a0acc15904d247320acc6451e4505267a98f6309aa397a083cee50cde3b9a028c05700820524029823d067e01442df8ec71d62093411a824f1b163af47728be7020e18520a4c9cb03d2296a087c05702b1014687989e3258629ca023c8f3038101060298041047a0104029833f008e49fc31e814900ae231c0878051059605f455390f30e9d05f61048f231e1a0c6c1394047808205f417581cb1e1e0ae42b6804716262bbc5318b0f03e62a9a175c8a5063243dc04d881485cb4a0c57a41cb82fa010402981cb05460b6e1488a9e83970cfc7878391212a23d41a5928703ea0ae42b681ca85732c9c5368b1d15ee2ac40f9c1450e1105f602b817d00a32b9c570805115d105f6029833f00ae2b9c574856d06ee23d456f40ab8ada085c9434041815601040298841164205243a782ca82930dfc19f90948157015c02080ab008e15a45338b1724fa2c7a023c0470e9e29aa023c547087a1d3c0a48047163502ae57285690e9e2b9a023c2db23e50106029804124fe2ec402b8ae1161e2c4c588867f097e137c030856903e5010602983f70156014c19f8f0f00ae2c8415c92870ef6026c0df817d02da010402384df10121e842c084890251011e19f877b008e012404d8b13095e10a488e9021155d0ae659081cb86ee0a8c55740ab80a6015c0e5928707ee3c3c5908377094e0bdc055415995ca2b9c0ac8ade83970cfc3bd809b193206fc096819480a7072c55c81cb05d6014c58187c7139d021e2b48afe80a7021c02982fb05ca072c175805706162bf42b58377250e026c4529279100a1d9c56e867f15d60ae4551430b83962c0a17dc1cb15fe15a40e582eb0e9e2c0a175c1cb00a62bea15cc37104120ae20e5c2a7158a015c55a836b00a62af42a3878d03962022172c1570e4643e402280cb0f6a1e6441041f38a46201409b87af09ae0f042448b130c7a2154318809b0862070435f8fc6835f18c45d940e195ce0824557405380a62ae402981f30b3a03820bbc0cf03a103860298177139d014e17282a703e62b1407082a705d62b1402b8ab505ca021c0ab81770afa1f347f080530cf61ce427784bb0096126c0d78f1e85d70a9c0f982e505d61f347f08057156a2afc32c8ac485d70dbc55f42e5854e05dc4e342cf8c461bb2117c3b7141907ce0bb81f3045e2ae215cc31b059d07ce0f9828d160507ce0bb81f313b60a3626f88090f4215241464177810e0d7402b8177156a2b1455f82a58ad6098624c852282ef021c1ae844702ee0d341cb8147026e054c06a82b908920b2c26f82a5100a1ebc130867f05ca147c26d42e5810e0d740a98397028e112415284df10121e843d59287010e035426c426185220982165c29115b10ae68a18025011e0482152c29115a50a56326885a83d7137c593418197560edc5bf4087810e22a40438b030302152c2be834303731bf426f4181810e297a0aec5b313a5021e0438181010e06e40f5815c851305f445941cb8f42112a0dcc56b116a126490d878082e3026c44a415da5820edc4ed40dd83960572043c08701ba2a5c1538abd094216243e68fe10fda2b12043c2a5010e037424c85890372162445081710f9a3f8426f829f155d06e62a5821c82e31f5c38f87cd00ae2ad452b830b08222adc5638fe10e8a157c3508ac503a217741eb81c281bb))) (q (q (ReplayFast.packedGroup 6 0x2b6c32c929d0ffe0e0c931401f803e015414c876b0f4a1c142dc80f500be039c279405f851e2b1a02bc6310c5e2df200fc055002e273c4e4857f0ed6275400f89dc80ab003c00b8b0115ae15fc4208b19164a007e6078658802f2b6400b8293155d005e56c80171606007c1bf864b0e0a451c57a813b155d007e0078b228033003c4ec4017802e21045934017801e2eb437b8bae801f003c0438019002e003c196857d021d005e00c801703a2003c813801f03de0a8c4e3401f801e07440e1401795720a340078017003223aa00bc00f002e074400c88e2802f003c00c8146801f015c00b8055001e007c2b6805f15ce211c57180ab0f161224253873d15bd02ae3188ab480bf00640078a24803f003c02f4017801e005c52d400f801e15b400f854b0b0a1f343a284c90395007e007856d002e22d410e8584801f003c2a588b10155003e00b800f14d9005e062801f0396005c1538ab4818b03140e881aa818b072c00b801f01c2031402f856d0a662ad2070c01f0396005c57340c5803e072c00b89ca80bf003c574401f803e072c02f800f0eee007a02fccfb0459007e02f837503961df42a481ad035606042b6800f018a158c2c287cb0f9a1f3c4068fe10e861b8c33d80e103a6045c1dd82af188a0e2c137822b00fe32cc00f41d381c2003c0e580c50356017c0c0856d0a9216143e78743035a158c1a3915d0a6604dc30e8b2c81c306ac0c0805f03960dd419a85490ada16143e68fe10dc619ec00b837f1a42121202fc1ad030212ac2c487cb101a0b9402f81ab066a003c0e580c5002e2b143708aaf01c20c9c757405f835a06040e584ab0ada2c6c02f8aae835b06ac0e88181035a15b42a481eb0b0906b60d581d113b506ae58181810ada228a0c0c1ad030215ac29981d2830306ac0e8818083a7003c56341ad801e2c9a0d5c00f16090606007822f13e902ae0078019146d003e0c080570032003c05581f11449060602b800f054102ae00780ab15b9003e0c08197001e02ac2be8a69030206ac46984c8835706ac007821a835702ac0078a5e8303003c055857d03960064534408783e20a9c0d6400f889e003a030c2a7138d003e0c0805500c2021c34f8579038e1b642608c250a1610dc21c8837001e0d7c3038ec30f79021e00c80ab010e051c2b5826115f9021e05581ab03a61df457e40618302015406a80190156021c03081d9028e07549438377157107660d580ab010e228a0e9c019145106ae0558b0280c3060402a8019015606ac1cb8137028e2bfc0308afc828f051c52441ab8156413c04385850f9a3f84581865915f906060558181003234fa0c0c1c70db206040d585790d3e074c2608c25106e10e41af830308ae40ba0d5c0ab010e06ac581853315710606055904f030206ac1f487cd1fc2196458141d3803222ba055c0570156015493f8019047a07640e981e503be015c1db8b7683bf02ac02a801903b249fc02b81d303ca233c0ef8d7e83cb076402b8ae683b302ac02a927f003215f40ec832d021f0a8c08741d9839607642a481e51fbe02ac02a927f043907962a488b083b302ac02a927f03b229aa0e9ca2503ca296a055c0ab00ae074c15a81ef1395074e00c8057144902ae05581d3032e220c47241d3815600640e1d027054606b600c8a208157072c05582c103a60dfc2b18701047a1c6c0e181e9095616243e687cf1fc21d0c0f9881723ce06b415741f385822b140708eba83d3072c11e871b0582074c1bf80ab0ac61c040e181e90a9235fc0f5c7cd1fc2137c4e341e993e60b0c4f441d3839608f438d856b06c6074a0efc2030f9907662a581e511610756257820e83a349fc02a41cb80321e8a0e1d0bb23ca077a0dcc34b21e106266f981cf1cc905f63a4888b02ef04f40a08a8c82e329fc542820914ed057e8a483f302bb01bc090415b96f22d4c1048b9682ab056c94b414783e22c0a02ac155028e05741bf84e70e02006405588af00a9057600c80ab145a283c51a837b0c5e1e34403879f0e42030c5104147803222bc0558a2d146228a42b481471469055600c80ab0e6e288a02aca31242e01520a5c1bd037e023c1b241018a6e14a408090a682770acc09d40dd81ba15920a3c5531195048e0798e48821f446c55640ed8a9e492200bc197002d03160cb83448157065c28e408388b2139202fc5450b05014e2b98492808312c42d6401980be006402980410afe020c52b8ac5157a1bf43fe40838a96151c540405f8032015c55a8053010603142a58041067e2b148d6855f0e8a3f842ee805f1119020e00c80c500a601042bf8287158a0cfc2a5855f01062b0411e82eb158e2adc94188111fc2053433d81551fc6052c0558ab3052e2a72041c0190082014c19f857f050e13d40418abb079a026c25788ad02e1020e00c80c500a601042bf8287093215ac562833f00ae2ad41b9854b01061c048b28ac70cf6048c10b81550d1e1a445598ab711420742062c01900a601041cd815e8157228422487991125017e02581c280a304745e0401980a601042bf801900a202ac02f80c50ad21c6c076869b11cd03b64ed87b702b9031696189db02ba2be4244873c80bf02ac02980410afe23f200cc01900a202ac02980410afe223c2b481892586043a00cc0510156014c020857f00be129c45a81e9018a006496386e513b5) (ReplayFast.packedGroup 6 0x59e45c830b02cd0d0e1888f568533433c260885e80033ad476080011de908f611e81ad0532168c37f869f23ea0a1c41f8fef0f710a66327823d053103762608837219e05fc06e433983ce0cc61da8a62860f1a6426241cb9d3a13ec7e040cf819e3a120c8c1cf1349062e4ef82a713c90596096818b0d4e42ca064c54f0dbe1372008c011019205940c8842d042612b408841918e0a04b41fc80730d960cfc1dc41658e0a1b3419f83350676072c0c840118022497430c86b90d62072c19886a7060e0e84096816506fa2782198c1cb0e0a06440c7883d0ab2007420f885283971b9c0e5818e8023446419f833506761afc0c886e7002106460b481910ab2227a008c3a100210a1e2ba8286802304b40c781cb0022059203fc07f250d0cbe19782a914410cbe8ef800f01aa269a196c497250d0c9e2cd901880eb183c03a857520550c8e0028192855f427c15789ce8643192432689fa863f2d7c53b814516990c760e08193001d04ce098813306350afe2e182be863706ec15f43199d4206746e14015801a005405142f79ed219ac7ac42eb85ee0baa188c86f1b750c2e00d801501f1011e023812886070ab414d8b4510862d2207ac0f508624a1a17ece990cd63a820bbc177055a0eba17dc6730cd23d6a17bc67310d10bae41c8ede805b00b482491b508a63092172c70500ad0b6e1f3928685a710648324177832e05da167c13d027e2dd2133c2cf1bc6099c6fa42cf84ca09a478e408181024a1a109c42f04264a1a166c3c3250d0b2e2bb87030af50b0e2938db281e315d407840bd817a159c4e942bf81e6003a15cc70d13ad0ad62988594855f078c4d942a587be471c1ee41e5a1b60c040388c2920be079411142a193aa26cc4e689cb0dde276a14bca01140a28244de86ef13f90a06259829684c3071405f888707490936382811683af023c0eb42139b3609341308db8822f487c028406d94ae04f455a405185420e441d4834d05261454028806d0b3212c400780e1219203ca070c3df07ba178c29e406d807e2202028c39107520d3414980510ab612c42bd886b245e07940d7806c80a30a841c883a9069a0a4c00780510ae208f40c780f301c22f02028c11707222454109863d001e145415083a9069a408c1498599054a0144079818f188215d48fa852702560a048999005239e41dc6bc87170b7611ec1468e78854b156479291ee85430e441d4834d122a029c811829302d2156429085150f2a49ec2cc84b10ae222fc8b786bf00a20762070c0e1023a03ca14fc27f11320a0a14ec14d08f10a5e137809b03de049a149c335051f4464043c0ab0546021a146c28d16762dba146c6310c5e2cca0bec28d109505de0be817715090a36168804922d100062fc8000850f44842ca42859d2e3d540d08db8842f154c10b427389a22dc2137c09b096604a2131c62508d909862018dbe84b33c7c86a8d0b1b49093620787848493298c0f18afa835706ac2478a62845f08bc14a8ee8845f0a54116cf61033e3a82097c111025e3fb481c422b8a4e464210ed24b01dd086e7a08f4b09f63a3207ecf6501fa3d52091c49f250d03ce07981231b16066c74242178c5e1f4a107d0412356005400481bf03760cf40b642098c9219345c942038a5245520fcc7b9203107d62ad8c95249d07ce1f892110c0e18da0f4c55d002e07a20e5c37f05f906b60d682ad0546072a0f8c4b11fcd07be08c804683d71ad462a41e9a3ea275a0f2c5a5187d06be81e86568287050c31981ae83bf224455e86311625009e00180270c522efa0e1c01f068106b60d682a70385076e3d890ad0cd619cc7e941d9a0ee4a1a0ebc1b503ad07567d58f9307fa3de20e9c423007e0f82000c2f30cee170434a80010fee1d943b640c18aee166c2c9400f801e03020e8c00f1465072e0078b828387003c59c41ad801e2d820d5c00f0182078c2478afa830f277453681e71609060e58181e314d5036e06d8bf280bf15747f4805e830315d4413415384920a120a6c6db0dba0d6208bc6ff022e051e1cc91d0822f1a5c95540e18e06166200fc01f00ab038493d86ff0ab615642cc84b3022e01540a3928680ab015407086ff24f615642ad85990966045c2448275086605345858b1f15ce0f0c1f381451eda1c3c732414d8c5e0d84943405581c249ec2ac86ff0b3212cc08b8a6700aa29820a3c055162104ee7c18d691f95038615380e0822f476c1f99149193206ea070cac704360db4070855b0962164c2978ac5156a155c64388110e8a3f840a68b710cb219ec3148abf22121a1444b40e18f4e061c3f384e881af01bc8bb40cf859a3bb2044c8a5083643da02fc0170e360ac407080cf00be15d437b88270f7e2b741548b7f170a154404440cf82ae29e426081db252e317c08b834b019e035c0da92a50aca1acc3ce411782a606ec8ac80cf0f31035e2b0815709824a5c43387b50f2e06f40c180d6821f11748de40f5918203d47d5840b1ef103d6207907c80ab0f9c7ce401780aa005c94f8d5a81cf0aa455c40e185622c0c57d87c7157103164488afa8157003c5564087801e2b0a02fc00f186101560078c310031007e0078ac3053e2ab200bc017003e4aa45648055003e4aa400b828f1569015600f92a9002e272a00fc00f15ae0a7400c40179abe005c02a801f159a0dfc2bf876b15a6)) (q (ReplayFast.packedGroup 6 0x38c470684fb1c4d0a867148e2706d638aa14bce251c4e0d8c71542919bfa09fe6f683631be5097e8b4908110e102c6058825e84ef1bfc0a3427581b6012438542618562039a12fc455087508962ba8c248437017417c878683af430476e8ee5036e0dac76a41b7a292013c09341b5896216620c4d1c122e620ac80e40178aba005c8fa871a82df2aa41518abe828b0c942138f911f5617bc3378fad0bbe05bc0a285df0b922edc3f09045233637dc232808c82df092c394416ba382109a0a2d1c11e3d02fe32e87df176d02de288841b03f102d619f80b7016a075c1c581b5066e0cf40a2803f017e0f741f0855b0b52169493d83f5052e1ab40b740bf867a0cdc05a81d7071606d40db8825229205ac06786b7017d05161c581b7028a02d40db81891ddd08163dc91f483131af442b827515f902de1c581b7016a062477786bd036a026c05b871b0d6e033c20b84ef066e1fcc7248eeb1d9a089426a8aa883d3273c52f8afb0d022c0a0c4c38b0312109470f4189816a075c1c581b5066e0cf436086b9031216543dc876f02dd06262ba916102df033c0b5c71b03862bfa09ad07f1651036e06d8ee4821b3b341b98edc81b73b541b18ecc817f1acc29e40b7816e15d414b8879083608aa05bc5750b32165420d8b4a816b075c05a8a55026a0aac52f40b581b6024c05a810d03ae0e2c0db82e7017e04d405b8559028a46242cc822b0eb502de0f38b03016e05ac38d84fd047a061a0b5c1e903ce05ac19e8adc82d715bc25f81e704c22c0a09ac0b506a102fe05a80db026a024c8c4810d05ce0d4405f84911bed04d605a838b036e04d40f481458ab209da09ac135036e05140b7833d1bb202d44e589cf099a075c08682e7088a276c1028513100a1d9c0b58337139905be05a82b3028b043405a82e7036e079c05f833d15ba05146ec4135836e09fa06dc0b5021a06dc06d8069014200fc01c813505ce05bc0f482cd04fd05be05a80db00d2028401f838b036e156412f8866826b02d406d806901420e2c09a855910ce13048a4413583ae02d408680db14ca01a40508039007e26cc1488a6281b702d408681d7071606d40db813501b6086c021818905420c7c5328a63059a0cac14b816f0e350c7e17381e9059a0c7c05f8dec863f3984159c145067a272a150c2a105660b9c16681e983d22752173c9d303ce2bea159ce63039e37ba150cf7914ca0b3453142978aea0d2a0c4c10d0436075c05a813501b606dc02181891366298c5328291859a37b407f8ff71c4906260c4836304ff47a46f6421b871606dc2ac821b04ef13ac12fc4ef0a5e1af42ca421b8716156405a810d03ae06d40db803f054a13e4824914d01c21c6c29785950d6e21740e58351043608e455181e714a904d6086838b036e08ac09a8229807e03841ee4135871608ac0db9175016a0e2c2cc81d7026a1af40804135867a0c5c19b8135040b08140f389cb13aa19fc4ed420594b629ac33f8a64826b0a5c1508a5e82033e647d883fd1efd03862ac8ce2816b0e2c19b81d7067a0b9c02a809b021a06d40db8317160602d42cc822b0d6e1b0435e8871008603b41bc810101c245240e540e197360acc0704101908a3de2070ca8f19462ea205ac38b066e02d40eb833d05ce015404a809b021a06d40db811f023a04d408080e1103a1d3457d820901ee097c52f40e18ab2130c10284ed0d7a038209ac11d16060c5c09a80ed06f208a2076c31f169a2d4c0768b5e8453452413b82831c4244cc1144277a2461854114c1cb15fd04d608f8b03045203dc1048afb0c5e04d4111922902262a8a12fcb030c5e18f455c80c31c0d04d698682771c0e16ac79840b5867a026c1c586ff10ea04d405a86b90c6e051c3b441358dfe1acc31b8147117502d604a81b7013604341c586ff01c249ec29485270732047419e81b50d86448c05a813506a60d6c13f8104822b2cbc1488b40816b047408f881d016a461431e825f0bd204521ccd0cd07150b9e04d838b036a0b9c1cc809b011e04743a3810487330e2c2ba81b506971434293927723e90b9e2ba822b0bda07e215ac529056904360eb838b036a043404d924f0aea4524173833d003d0b9e2588599249e15d45518aff0d821adc1bc81ca843b08740fa410d8716075c0db8351021a0c5c19b833d069504361a8810d0716075c0da81b7062e0cdc19e8399104a0b9a1cccff70e36452416d8df301fe389a1a8c061139d07a60f38afc82df05bc7b6410d8716075c0db8317066e0cf40f4810d069712b41a882e785ce0a860f38afd16062bac3778adc83d30cf419b81d7071606dc18b81e9095a0d4415041e9821a075e1c581b5036e017c831803903ae005c1cc81e90e360604635927683af06dc2ae8fdb0696418c08f80cb0456075a1ccc38b036e418c01c805f036a005c60a81e90e36028493b841b0a7d0e2e19f81ac870b0fec1e4438387f60fba03dc07b250d0de6309928686ef1034943437588164a1a1b9c409250d01e603c928686e3101c943436f880a4a1a1b5c403250d0da6200928686c70ffc94342fb881e4a1a0e5c1cb1f250bde17d82f6825f04b409741f5896207d21b0c3191dd1004628a801080a31c1402841f3847a07ca169c60105a5017e07d805e83a717640e9435d8aba418c01d87d486a308ac62e43458bb222fa185c3a12171) (ReplayFast.packedGroup 6 0x21a1c5c38b010d06d60da8086802f005c04344d7a08e021a05bc0b7010d081610280868313062404344cf899e021a070c0e1010d08a6114808689a745d404341d783ae021a112c225010d097e12f808684ef09dc04341f183e2021a03ac075010d0046008808683030604043435d86ba021a268d01d010d13268b98086898b21c4043421d843a021a15ac2b5010d12ee4168086850f0a1c04342c38586021a152c2a5010d12e629f808682fb05f404340f181e2021a126c24d010d0a06140808680a301440434117822e021a0fcc1f9010d12ce436808683e707cc04344b190ea021a257c82f010d07d60fa8086864f0c9c043422b8456021a060c0c1010d080e101808684df09bc04344ada49e021a02fc05f010d129625280868957480c04343338666021a254d0cd010d129e3c180868943209c04340418082021a24fc897010d03be0778086803b007404340d981b2021a24dc515010d12662e88086892f14f404344938b72021a244c83b010d0b461688086890f1b5c0434485a552021a241d019010d11fe8ee808688fb477c043447ba3ea021a23cc521010d11ce8f7808688d349740434467a0c6021a22fd135010d1166860808688af19040434455a14a021a1d6c3ad010d113e2ba8086889b1564043444b8aee021a223c4b3010d110e2588086887b12b4043443b8dfe021a21cc599010d10ce2ca80868863164c043442f8b22021a202c58f010d0b962c680868403157404341358ab6021a086c087013e493c043809b261a0ffc05a9119023e02541cf810d23de21d43a88b031986099c1728b870c923e92086c08701364c3405a9119012a457c083918d04ce2df459782cd048e3c4a083cb5f05462dfa04fc087013e493c04d80951daa041c3208edd065e0ff476641078442043416e84f9020d04360438e151daa036c1ff84811dd1027e87e8087249e026c04a808f013e19042c9832f0219027e110811f04d620541fa87470bc21014100809f02690156043809b012a0104927821d043e015206bc0d7024d098e04386090ab6110c1318358885b10b433586731f7d10b66fb842b1e8a3ee42e98dbc885719a47d7441fa22e44741414299810e15d400e86b50531106604384b10252049c109924f01ea01bc2ba846522ee076a20bc0870ab617f48a7858b0cb5105620a8282835f021c2ad85fd035d105635a86150d820e542fa89288823021c2588129084607d2207c705010d1036349808687af16941f043d59dce068c6e041e783ce2712198c33103c21fc21d3d237010d0e4e03491768707072c33982b2865b0cb409189d286fb10b40ec437b8e2a0b8436640e981be03a21a3c0df1b5d0d0e303815da07e01a40ae42e7871a1b040ff421785b63a5a0e6c6010f350716004915e834341440b1c03f068504468258bb681d3058c6be40df8b7a3b1c0d08e84817b0b9c53140bba006076a02dc3d717a1014e1bd878d100e1fac3cf87ff203e203431786d10aaa0714219848f0c9215cc10b8ffd00a6194440192430ee619d424180bb06c613dc02d80e90f1e0e0a00cc0bd139a478c00c40bd86fa006438280bd0a42275c08881cd01be003a0e6c9dd068e272a088c01923f214bc2ac833b0222454205ec16f0032480c05e80dfa4ba006205ec1cd099a05a421580df1bb2073405e437d93a60e4c1be89db139649f44e3437d82de21d400c4343808a04a2190cfc322c23e72174c11d10a10b2616d8f9c850b0a141ea834306de058e22f8dae825f0b6c7c94111a382058c1be82c905d2044484d812f211e1c4c00c42e985d2218c18e42c9a382006416481110e0a45f2164d1c10d160ba2116c22d1dd1058e0b180190ed627720b1c0192552003c00c91fd02c61dac1be816f0dce1c14909833b0e3627341d382c907220c82205c5b107e1102659982cd1669101e229804909c2414211fc247014602d47af423b9f5a3dec1fe8f94835b08ec1238f04815702ac08f84250bfa4194203826b035a047411f41ad835a1852203c0ab084a0ffe2fe861b226644d41068108847f05641ff40ab84d602ac201860909662ef40d6c293035902ae20184b31f7a3d2411f80aa800f1cec003440587ea16943d444039ef63ef41b18f94880319947e643ff9ef63c8c7ca8e2d0bf63d221fdcd8b1d9a0da476a421b8bf2086a1fccf731b760da47c843f7a1de4842182c5750a06051c1998304828f163c42741098212051c4fc43ef95fe0a9c56041e395fe078c53343b987722c0a1f5c1ab1f590fa645f84e106a716941a98013207d0f9e124863314ae078c06243d79a5e0bec6a143d59d2e3a641b78d7c8793076489b83b68787422c01443bd83be0eca1ddc1df076d0ee631a8b2e876f3ef47ca83711b8104ae2ba87f30256133a1dac6c101e90ece6e083a59ef60ddc7de43a39b823dec1b48f9487370dd47bd4399a0860d6e35a850a83ab18f41ad81df03aa093c7af438b80860d94114435b854e2a721a9c5a707aa10ea09eca99027a04fe5d0813f15150d467e182fb1f690d2e7c18fb506ea3722197d1bd008604a2191c11906450b2e73781a51ebd0436777858f021a3b9215bc1850d4e1ee2154c2b71dbd074651081d10552269a0e8c1d1001e0b2c51b8a21065e283c51a92850526289a19fc45309c10cae51b81d12352003a18fc34921e90ace3968fb28557)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7487e8f54806702d401a803b037a00e423380990f7e00f42278057032e02fc3f9850921fa044409b803301123d1c04dc23514ea0bcc7e040899dca073c6fe4033858a093c01987570ee202240a58ebd01363bb20a5c24f03ce0e2209bc137049e39cc47d8e56826f39dc72c82f3046a2a82088c4671bca39447808111039e3ac2088cf211e4e090c1798a74817f00f478c803b1cca3b5404c80390f7e02fc30a81370222073c6f94137846a3d02088c03b0072119c52a40bf816a00ec01c8467013200f401782751f2609fc7328f19039e02261278a54806b113c02b80a1083610940448f93005e3db40cb80b503623d5422780570142171c7328035017e3d042f88243022211c478c8bb70fc21f8c80d8771070a13547cc919705820ca41798f9d0d5e3e6a088c5c7022102fe0d8844f00ae02840c280b51eaa39942e38bbd0bd616943d48f19049e04440194089805e113c02b80a1084a106c05a81bd01120b840a58137017e3d5209bc44f00ae04dc050414b82963dbc2e78fa08297171c2e28f70817f3d047c985f104863a5c05f84628113113c02b80a1083610940a58f93083602d409b80891eaa093c5508151903e3a5a0a5c41b1e3104de044860c805f113c02b802f08b221948c4402f807e00bc2f38487064d00be0e9844f00ae052c01f80b5005e3c6c78581370f7e004c050879900ce3a2477f8243239104de22780570296074c0178f1b084202548428f1e805f00bc2278057029602d47aa402f83a6113c02b814b007e065c7c981371cca06c42678e97045610848c4810f0efe019c6f98f99005e3d0209bc44f00ae052c0e98f93007e02d409b8aa5084202547c8866d1f29052e01f8069078d04ee33983aa826742b433386631f7904be35a85108027002c00980a081c31134070805b00161eb2083c48f01d712744e940c38982134a05ec491017900be01782f10ea5026e1798328812b120c09a863c811f1b0421c405584de02bc0934053918606541ee813301c1010600f863d0775007e047809b00ae14bc22783f300a6007c020805509ba12940ab822880ab023c00f809b0082014c02b844f07e614bc04a915f2076137a00fc09b016a007c02a81ef00a6023c02b844f07e609c40fb8f90814f3b3476a83fd1db9007e0298439003e026c22f84951f5d007e05a805503de014c047809b00ae113c1f9844b0a62025408684550926400c0618c29063e402c3d48e1d0fd2029c26480d307c2054400f815b02e22c0c597928516c5030e02b844b2006014c22a80b500aa07bc047809b089e0fcc298809520161ea470e80a7086a0f8426440a787be075411d80c3092a084202ac0a700a6049402a80eb011e026c02b844f07e6112c292852f0926041c086845503f6007c104410d9f7e3ebc1b58f96820f029c029812500aa03ac21c809b00ae113c22585250a5e02d4308828f0d7607ec06c801f09f2082458180ef0c522214541849504e5029e029812500aa03ac072808f0136015c22783f30896025410e832f09261154083930d014d041e08383870605041e1048aa3092a0de47dc405580ae023c029812501f2207421c809b089e02d404a810703ea0874126828902960d9412f80550d76077455187e904fa0bdc10882471e59041e047809b00ae14bc1c58053089e0fcc12040a783be08ea029c05705ca02d408680530bae083436340538136015c1728443012a04348af8087261a02d405382210a5e186c2d886030bfe1b1c029848502aa1a32029c0fb08960a0c0298b03041214bc0838afb043e0384317837b1ed606b408a410781f6014c1048b03020e2bec166862f1f11014e156829b16922d145388053168d043605a805705ca029c04a809b0442110c225810d0bc240f4097813b201e1ea43f481148277110c2f082e9072a17d431d412f816a45ea086c0b500ae0b94053811f012a026c1108443011e113c1f985310a5e027c1c5874d0209027e201866f1f85015e04d808f095a015c04f90430219045669d8114821b09ac1fa85e10445030e1dc8b5c813f030c04f8056818712b404d805721fa0fd42d285af0c7e076a04fc09b011e449a02bc0b5051e115c04f84ad016a026c02b810d073e030a086c13b1eba0b743378f5e8187015c04a809b095a043426c8457023e030c16e904902b204ba061c0570136043404a84ad09b2115c08f9297052204bc1518b5d018629da097cb81025e2cba02bc09b021a115c08f809f095a02d404a808f22be4c3409d8751073e2c0c661815900ae2cbc11f8f22825f0954097410d813602d42568043027611a4086413b9eaa3d4c1b18f5d010e4c3409ccf610cca3d7a086c09b095a010c08681391ef219bc7bd86690bc204ec7be843b207904e604f809b095a010c086839f08ae047c148813915f60b342228b5f080633ac1ff41398136043427384ad0086115c04a822102720a5a273cfbf06c63e5a09cc66909023e4a086c09b095a010c22b80950442027c086808702720e7c08382cd16ba0a8c5be4457895a026c22b84de89cb3d547ab83fd1ea5137e197824189ba10e422f8495261a09047d644dd89ba3dcc7b6836b1ef1137626e8f9106c63eaa26ec3fd06e63e4a26dcf1f07fa3c6226cc4d7098206c407043ff848e0954790408787fe021a182c305010d051e0a38086825704ac04341098212) (ReplayFast.packedGroup 6 0xe401d90690bae11ac1a7805389de10241568b7c808b389471383fd1c5100c66fb8ded07fa37ca003c00702e60582003c1fd000d008e09a902f10ce04b40124015801a10c422781b6801b00542268045088e003401183e502be47b4009844f0982433c433831280470034221802309f20b741118023088e110c006803f07be044400a40238886111c31e809f0046111c02980870061014e006801f023a005422380670d76028c46484ee80630054006802300621b0400f84a3023a0a0c25886bb09de01062f9822e80630b9426088650731008e01180eb0886111c9868447004600c4006811d00820d8c3348f8e8083045c7eb40319f4619a47d4402380460054006844301561784258903c8047003408e80230802111c04340238c520054266804501f6008c7028e351f0e02a413484450062172c1e580c6801b011422184470242010400680530c7a01a2029c015008a110c22380ff02be0a2c2d780b301c10036020800d0bb2177c111400d808200542218447117e0f7c005800d0c420ad485386bb04450036022844708860f7c0048003117e0054070831d0636003419b8052801b110c22388bf002a01141ef800900060034070818d063501060228121002a110c223810b0fa2021c02084a3017e02c445f83df0012000c07083a101e502c622187d1002a113422383d9200627e4224844b039202c205fc10b088e021c1be4015888e02fc0438443002a111c98680be802b02fc06d80eb017e111c221801507b60114034801f09461b04034813901c63b9c3328ee881c706940848665045a038c7384109833e0b2c74f80e3807604b41ae80e281d710047e540db808a43f48d08120817f036c05f810b0445036e05f8447088600541ed809f81d6100a011c447044619bc05583b2802b027c80180150046036c2d2844702123f5c7ea875901fe07647d1811d022f120471a41098cd2027c80180150046036c2d284471fb21d6407f8f8f06c63ea206dc66f0cca3f5a011c10901b6027c2218045002a04240a186492006479c23484ab08fa128c0b480228213005404f9003008a042408b91e708d212ac23e84a302d20a5401141098baa005422380450bb617642218f351f1a38241328409055a2dec5be4015813e400c2d280450886111c31e80ff0236088c2ed86c1081e036c1d1801f002a128c1ae81591826295c63082cf1cdd036e22180c5055a0a3204fc0db087604241ab811f088e0834221863d013d047e2d385a50886111c86183f5242240fc8e98304813f027c08dd0670445036e085811b13f2110c223843b047a09dc24c8117041a0df400f80db094605bc05e8249059a3db208dc44b008a110c223906700861c3c1ee800b001241c400191270236051c084804105da0c6a08dc44708860f7400685a9047a132a088c4b12005042e0228447068502c626180b081ff0114223815c81c3113c22684c101610116223811f008a03fc22782e501c2458444440ff81fe10142268201008a047c22184470216222482091ab041e0afa085c405008a047c22381079b923f0c1bb8f8280d30e8c332806881ff047c22380e108661b0407f91ab037e03a425140ff823e02fc0228447074603ae22181de81c302fc2238045023e110c1de40bf888618f2058c147086501168a58447088602fc022811f079219bc08f84470886452c05f91bd0f92169c05880410946046c6df8d431c563e4c7728d45034639b427084810896400c7df40bf8f92169c05885a5237a40fc426844f08f2130436a81468083110c22380408047111c0cb8ef9004600545f48eab033239f205ec2db03c5006e00d80cb06b902de52a81e7154502866c58ee506ee3b3204dcee51b160dc476a4095849205bc04a81230491016e02d81c52081016e04c884d00561304227844d00b615041a983df117e00240704099a0ce0f6c02183dd0b4a02141094095859a3dca019c3f9006636d41fe8db881271dbc3ba812681130abc62840699f2e3df41b48dc280af04d41ed403d8c92061a01ac10b032100ce1fc836f06ea3db2017c135096d004e01780350066004c0348089089e11541018095099212e402b803d1f59022610180950992113c02b810680d33b7404a866d1dcd00f63f8833903d1004e01a8033005e004c01e80951f0a3dd4767844f0406132425c805708aa02f43f8403da1fa113c01a8033087208ac1ad4013889e00d4019802f087208ac00981eb007a109c05a8069037a142436485e50f5101a621c8095036202dc03486f303b501a60d880b7007a461422784310a5a14ac04a8439097a0b7c16b825b06ce1bd405d87a8807b113c21882b7012a109c2278203099202d402b803d0a12080c264822b025602247ae8f211e8e08d403440899f6e3d644308f451d360bc45ab862f16b101a6075843f1d4e2a841788f4e807b08ac0958095016a3eac7ae8f211e8e3f047de823505e61102009c0350066080c0178095099208ac22784b9016a015c3df801301424a840958cd5007a06f4034850921fa0cb478f8f591e8a0aa404d4069887208ac227850b0d6a3e4a01ac0b5089e0194034809300ce133c3df8527086600d40978f92806b3d547a0815104862a82019c0b5089e015c01a8099007200f401d87bf0066397c786846701123d543f986111d8e37ac3c481cf136a03fc7fb8e228113)) (q (ReplayFast.packedGroup 6 0xb9a025c1350905009e0e4800301a6009a019c4290065007e234800d003e005413780b3024e10e402a809901ea084c30f806f004a0384042833d066e1adc02581c302fe07e2025c00d003e026407a80b3067a012c00a8127042601bc19b808b04de038443b80e304b219c429d40e388d2003458180b3066e0cf400f8127002a09bc04c821301ea187c0708085062e03b2070c015001a026400f8055024e084c037822b087202cc1b280db8d7a1312063c4691aca2a8a062c03b002e11a477780b7055a00ec7778469002e354c05b40bf85921c6a05ec135086102ee209840c81670a0400a40b1801a115202dc0f500b6084a055c1350865029e2d88849060d011e04c800f2202011c24d800d014e10e436080ab0402120c0ef8f5f033e06a40548e9f0be63702055c00d0132011c24d81df07d502a6165839f0189029e0ef91011dcd0116022840c8133011c006808f05010216006820101aa120c042409585aa05a2042c7e5222d01ee4e18691137501b60368631027e0b040a0813c80f32a8c0f68a1e80af103c2444035881e0ea2017c44f085d002e0058e5d0352391a005c1a3034e3b12000c001076e002c00083a28017452c6e0800d00023e546ff802f1cde002c02b86c108ce0f5477381c10069015e2ec804388e6015c219400b80023e54006800a805f35240068d47005e002e227800a805f101c1a2400b85b61c6a003c04902621f5484340018002001c1e083b28003001c000802f1f59000600591612356003403c86c1081e000407489ab054e26ba000c00b0c021ad47e486c11ebe458435d90c31c5a13d440a82d31b3a00040818dc0805f0f041cd8dc0801745842278439001a00bc2194007800e3ef4021800b000e01ec6a3916120820024828822508a61162021c0071f0a18048d58e9522c213d402188151e7e002c09a807b1a8e02148778fc90c36176c34e8f170cee08dc10d4085889e0c1c21b92bd041a0d62005c00700f6010c6a3800b00fe0e6c7bb407f801a12da005c84d089e0264152800b001240fc17185a507b641740be407b9aba34142ec85b480f306fc35c86c10409010e0038db71b9617643008043010a0f7a021c5d917ba351c8b0904100120f8411284530531001e0038dc08063141c016860b2422026481f8009054900b609a845307ed001e018802d00fe01e403d82fb1f5a001c2278d491a8e20547a48095008602661f4870e812b113c27a82fb1f5a35240408d47026a114c2a090ef0a0a3f2474f821b033619dc73788011f8d001e10c8f490be2476c426804f22623a7c22e8e2d1f8a37fc13c80a9000d010e1ea8e6e805b0bec3088fad005a086445e82191e92476c908884d009e3a7c7e4845d1c5a01741e18dfe805b0bec7d68d491a8e113c0168f2304a2010c22684c10a82114c1a983df0016002417140438e7e20547a4810f1bfe113c27a8d491a8e04d4229854121de14147e48e9f05f201743b087630e821c9c0bd80291cde38b402483d7218500c630883a4802b0034018804301321134218844b002a20c401f83df008e02ea021c015008645240238031001a025416c80a702763e42053c047001a00540219149012a0464150803105b2029c23b8faa814f00341b5866f1f590256023800d0062005401f821d03ae127c09284390086452400f840f0946025405e8f910ce63e4a04ac015001a07c40219149008e00c41cb90ab029e0a54086409386da19e2043c395053d01a60068382808f021c00a8043008e17cc00a801f0946010c00684390d6a1b04116848b002a010c3b7800d0cd60aca02cc6c1045d011e018801503a613e4023852f2212003435d8438808f00c400a84ad09f10116260908680870054018844f008a12b40214045801a116200ac00d002a049a01bcfb51b920dbc7ce4015806200340b18129006e0054109915f034208ac21c86c10d76011c88484a3000a0a1201bc44d026a46f2018c00d00b210e411580310066049c0948093002a113c09a86b50d82143c002831c8063003421c8059006e04640fa863d069e01140538031047609a420786c109ca0e7c5be4045801a073402c4037801a016401b90fd0089016600684dd006e01647148fab239e10aa02cc00d01ea00dc034811903ea0162034ce2b06e6389201bc00d006e10e202cc63d027500de01b800d09ba3c0c00a8201089a04d4034801f094600342078094806f01a487e80368077003421c4037815600dc23b8f6c806f00340589065015600ec02c83fd09b608cc01b84390d761ad436081011f360bbc27240b18156039430085fd058d02ae00680ab016218042fe8f9109023eba058c0ab001a3dcc034801f094600ec8328f1f01623e442fd826d0b9a3eb421c822b1dba1ad431e840f081a035405e40b1815643f403440ab801a01a426e83f5001a3eac303842a8147069476e406981ca01a204fc6770435014e006808e8077003401d87f50076014c1b9809f102a3d1a04fc0e5007643f4034c00d024d014e01d88151e7900ee00684dd0066007c034803b1e7a44bc301806720b6467478a913d00a200e4235823b069e05640188b7d055a081a01dc069001a00cc00f84dd07fa3d04897860300ce416c8ce861b227a014401c803b0bae11ac1a7826700a501a60068033003e13747b98f43225e180c033905b233a136c30d913d00a2) (ReplayFast.packedGroup 6 0xc4012911d0506107c016811903ea1782018c02d002a00c401d80450d6a007c251800d0456024482d8423006e009402185f3009a063c0c684d3024a0aec415830d06920e3c5c583a702ee3922021c01f005a00540188045094610740058043006e012a022c00d005a0bac021c01521c2124c25085e080630014016800d024e3624018806f1b0e11d46c8914f042500de006843909521b0407b82ea8063003409391d90251009600a802d030218f2002c031006e001400680770252049c057802d002a007c10980f50c3e01bc23288770bbe0c9c01280f9001e09341e9902d00860d0406f4043872a0c5201bc077005a00c40068129002a084c07a861f223a177c1934031800a007c00684a308721b0406f400580ee00b400681270252001400a84390062060422c831d10ee0ed2018c00d045610e4093812900d6001400a92c908ca21dc06d831c805b00b43388ee6805b003476e402987aa35da010c00d024e0c8c094400b801a002c74c800d005a008476e819f1ead002e010802d001a002c01480311ead00a600a80970122007c00690b3089e12bc0b280448017002c0144031801a028c734402180420034115840d006e3c7c0188053008603dc024913f03ca0acc2718fae8093010c00a849b0229010e029800d002a109c109802104561034021801f0092014424d83ef06aa0acc0ed85f32162119a028c053001a008401b8f1f0456103400f913f03ca0acc02883ee8093014c00a800d0289010e0068edf0cde0bac8558ee0806f0054006805302d500c621d803a805300346dd400b801a002c03b80530425002e00f84a30052003401881a900163a0a018c00d00523a3c005c077001a049c0948005001500a6014802d803e128a014c00d033a3b72010c6b70075000600a80c5014a000400ec037069600741a88dc8803b4584227801d085e04d4833400180563a9402181070042355c6e48fc306e23e740168fd100fe114c22d845d102a00047008f4d048a01743ae8763208a1c9c10580291e5238cc2438225009d00b66e483711f3a355c01580308043010c0838ea5004220040248107002a00ac6ab8dc91f9e3f0c1b880811f3a1e4c00086611f9a114425b91311e9a00b427a809f1fa1010e03283e511120054021871b00b20efc7e840438bb2113c021406988d20742032cf9d22c23a9430080650bae186a032c4f500ca1a8c7e840659f9e19dc40a8f4d04360b4c1c64063896e222409a847b22c1016627d8ea480ab071c22e847f08ce0e0419f80828073190c04483ad0072192401fc9dd03c229b201cc649146d00ce6a2817917a900be00a80be804700e4130803f0046015421e803307a2084c02c86170dba10dc031802f00ca1b040da402f887a04d4227802f01320bd4118807111420092032c0630046015401f843d0066470404284a300ca064c10991071ada03f4245406584a6091c6cc40638046015401f843d0066084c8e082e680b300e47f54057802a01d201fc01500ea00e602b808503a20204011840f1b91009e09a847a804702140138055004600e45e4806701c2109c1e78325026a10c40608493052a1eea01cc0850072019c02a80e10046109c1e783cd064a009c09a84a3007e10c4060849305d6076c2328125009a059c17e8199052a39c201fc0d500361f02011c08500ce021405980e10116009c04280b301c2105c01c8055026a018c218822b0872112c43586b51056387401f8091019a01642f980230d761b04123814902dd016604280270166038420b81350862112c251822f010a0384047403f99361c6c89d82ab00b2153201cc44f010a034a013c03f002a0604071808501c20194013803f079a03941e08039010e01a40ed408781c6021403280550072470408981e50916217412581ca80d3021425183c507de18a4364867b19fe14d40b7818305ee12fc0d280c880cb0214071803901c2019421c91c10d6e1fa2032c027010a128c07080e30072470418491230422012e335822c804f0214070803f0122009c45088b701c60f3c02a8039026a12d40328069072a0aec8e0804b0c0a0d6481e829d086e11b4031831f1c3a448c125839c8097038c01f88a1116e0e548e0813500aa0f3c04280e10122009c03283cd0072044c30487fb04c6053470e80d50496091c02583011eb901a609a805501c600fc45083cf116e02140708091004e12d40328e2101ca00e4042818f00aa01a41f74065889e131c96983b10819012e0708c2904f60aec187822b012a0bfa01fc0e3007e0154042803901c202948c1809d22e20f3c1418065096a012c141871b0706021c5b240e581c600fc02a8085007203841c880e5014a460c04e9171079e0a0c0328215096a0a7c2888e1d0496072c38d40e5810a0142071c055010a00e40708427010a019a01cc0e1016600e2070c00d087a0292059c42300cd00e601c80b301c20a0c30a8603072a054a070c06309a214c4069c4a100cf00540524039826a1754435846b00c600e403382830c32117c2174039807212b404e40b3896a06ba04cc12f005d022e10184d0810b007c234807584c23faa02ac0550116021425080750225022e02a8085011601d4250408ba1fa10f404781fe810b015421e82030311015600a80851b02015440a82568027004c052408580aa20540894055902a43f4300861b0bb6))) (q (q (ReplayFast.packedGroup 5 0x86400980152262013c00b8465092a31dc2164017892a42b200ac00d000e03d400a85df000630fc1f840158006001c00691db226204cc1b04013801a016c003d1490007003400a86b7002e001c19e8005080a00ac20783e50026113c25b801b01ba007c05b80a108ba114c17a8003037620a40b6401f800a017c0c54007800a005400b86b7081e0f94009800d062e006c00380a100f2062a003c005096e1014015840f07ca004c227805508ba114c00e8003089e143c253800701e50076002832b135228ec50885730c9201e40494003889e01cc2828003028d006e002844f014e008c25b4017889e02f4002800d07ca004c02d4015800a0f94009844f001a02ac00284b700b5003600286b90d82003405a801722c21f140318014802f001435c86c1001a2164143871b0036001400b84690872033c25b8023016d006e00286b90d8200342348017050e216405a83370d7e06cc21c8497096e008c05b88c320a20fea00ac2c3089e217c078400d800a003438d86c10c220b6c190400d80ce1b0400e807f0d82009a005c18f0001001600f84a3000a008431e4005802a126c010801b001a002c1008483008600140238212800b006c006800b002a12bc2259003004a034401082010906010c00283e3008e109a002c01501220034005822b087200940658021000a0d7c26281df0d7a02a47af40258042006c0068015001608042418043025204942338097095e112c24980472006053c1f184268043006c00580d501de42ac0fa400b801a12a400280b10016006c00f900500460d52005c01b000a007c00681ab07ce002c0568fac8037006c002801f001a009425184390d82008418c802d0cd60c42016c01f0946006c0108346804b02c4006801b0252001400a801f0946009422781810906116425780f50c3e06ac1f3846108dd0096006801b024e084c88b85a50b5e076c20c863a8037005424d801f002a009420e800b000a006c0168355035616dc011402d802a18f406a84108037007c2518015004a1074005800d0406108c01d8005099206ac10084af0906112c36086bb0d6a036400d88b7057a185c313834d04ba01041d34025805a009400a8091205616bc2d2800d0c72076a016c00d002a060431e81da804b012400580250cd63e7a012c00b08ea3efa002c00d008a012c0168edf1de2001423a8ed6800b00140258025006d00b600a8005009600c4016804d0232104431e404d882a00ea002c04b008a0094002800d024e36246c88d8d0ff2203a025c00d0952011401690d91dc9011602280498ce6002a022c025000a003402186731b1200de05c8036808700341c980d6806f) (ReplayFast.packedGroup 4 0x2c00a82931c410056004840f089e01a400381e1001a11a400a818f14ba05d475240158012103c234844f2426123419a830b0371004e002844f001201a40038199089600fc0f0800d08d2004c0c78e21044e2972009c009081e01a400381a5066a3d9a005c009000e113c034844b03c2002c1728a57002a3884352903d00250056002800b000e002403481e105ca295c225803f001a39fc3488a5d066a1b14009ca6b0c6239ea006c44f0915001e004800708a9002e22a8009800a356a003c2e51ddd000e000844f0a0e45843654001800a003400080070006084a003c00908d20004006800700150026002800700020034009800900020014207807f026a11ec05f401380020034003803306fa01fc02a844f05ca00ba005c37d00fe11741be91c1000a0df422d826102b2015c4ef40098112026a003c005000702d40524001800600043ca810480030004009800d00ce103c08340018026000c000840f066a002a000c1f3000a0c5c0068003000e004c0338015000208648ed83f1096e0fcc90885a508ba00241f087ef0682231423f4015843200542058022802b41246bc4001800a019c8ed83f1226212dc1f985a500120f840158001003a0b941b080f3007a320c19f4013800a000c00383f1096e16c401180c6800f003400380f50006)) (q (ReplayFast.packedGroup 3 0x149c31e889b230a01b40958e031bd208e46f3400b801200140018469051e0cec20783331046000425d800f075e01f40b4863d00da00a2004c003051e000420784b30012433c26b86b308260b42004c0030982103c259844d051e0cec000833308d2004432f80c30d6602ea003ce4f066239ea001c009000e103c0018fcc800f0014003800908d2112c14a83910072004c004400380120a4c0028009081e113c034800b001a11a40c7870d002a12240018216802b0014227844b1c42002400a800b2006003400c87f1011a01ec7e440158012124c1c880128017002424983910016004e1bf803480170024227844b0026) (q (ReplayFast.packedGroup 2 0xa3c19a818f081e000425d800f1d4a0ae40018005081e0ccc147833508d2000425d800f000e063c752871b1dde05d40f08a5c800f000c0028469081e0ccc147833b001205a400084bb001e002c31e8006801700140018469081e0ccc147833b0012000425d800f066a208c1f683af00162eec21c8433084a) (ReplayFast.packedGroup 1 0x60ac4001800101cd000e001800500c1000e00289cf0003000c002800708d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28655 : (runProg 6 (evenMask 217) (s28655,get4 s28655 0) p28655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h44 h56 h64 h79 h80 h84 h86 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4838,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z6080,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z161,Z4148,Z161,Z161⟩,⟨(R Z1196 u88 88),(R Z5093 u86 86),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1996 39),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2970 u60 60),(R Z7296 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4308 u84 84) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1394,(R (R Z5263 u15 15) u79 79),Z1394,Z1394⟩,⟨(R Z2212 u44 44),Z6548,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3297 124),(R (R Z7494 u44 44) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z546,Z4604,Z546,Z546⟩,⟨(R u93 Z1532 93),(R Z5458 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6780 u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3620,(R (R Z7752 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3982 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R (R (R Z4922 u15 15) u79 79) u86 86),Z960,Z960⟩,⟨Z1857,Z6134,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z7091,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4190 u15 15) u79 79) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1213 24),(R (R (R Z5196 u15 15) u79 79) u84 84),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u56 Z2044 56),(R (R Z6376 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3032 124),(R (R Z7379 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4364 u86 86) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1419,(R (R Z5302 u15 15) u79 79),Z1419,Z1419⟩,⟨(R u45 Z2303 45),Z6586,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,(R (R Z7546 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4731 u126 126),Z573,Z573⟩,⟨(R Z1629 u64 64),(R Z5636 u126 126),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2494 49),(R Z6805 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3677,Z7784,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,Z4980,Z997,Z997⟩,⟨Z1937,Z6190,Z1937,Z1937⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z7181 u44 44) u108 108),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z263,(R (R Z4216 u15 15) u79 79),Z263,Z263⟩,⟨Z1307,(R (R (R Z5216 u15 15) u79 79) u86 86),Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6418,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3096 124),(R Z7418 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z475,(R Z4507 u126 126),Z475,Z475⟩,⟨(R Z1460 u84 84),(R Z5329 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2328 109),(R (R Z6629 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,(R (R Z7598 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4761,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3737,(R (R Z7821 u44 44) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1091 u86 86),(R (R Z5063 u15 15) u79 79),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1967,Z6258,Z1967,Z1967⟩,⟨(R u56 Z2841 56),(R (R Z7250 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4252 u15 15) u79 79),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1353,(R (R Z5238 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨(R Z3180 u64 64),(R Z7463 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z503,Z4552,Z503,Z503⟩,⟨(R u93 Z1496 93),(R Z5368 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6666,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3503,(R (R Z7714 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z788,(R Z4785 u84 84),Z788,Z788⟩,⟨Z1762,Z6016,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z6942 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,(R Z4857 u126 126),Z894,Z894⟩,⟨Z1830,Z6090,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z7030 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z165,Z4156,Z165,Z165⟩,⟨Z1200,Z5118,Z1200,Z1200⟩,⟨Z2030,(R Z6328 u80 80),Z2030,Z2030⟩,⟨(R u124 Z2987 124),Z7311,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4318 u86 86),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1406,(R (R Z5271 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2235,Z6556,Z2235,Z2235⟩,⟨Z3317,(R Z7500 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z558,Z4620,Z558,Z558⟩,⟨(R u29 Z1557 29),(R Z5464 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6785 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3641,Z7759,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3990 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u84 84),(R (R Z4926 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1866 u108 108),(R (R Z6142 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,(R (R Z7145 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4194 u15 15) u79 79) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R (R Z5201 u15 15) u79 79) u84 84),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2048,Z6384,Z2048,Z2048⟩,⟨Z3037,(R Z7391 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4386,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1437 u60 60),(R (R Z5313 u84 84) u86 86),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2315 109),Z6596,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z582,(R Z4735 u84 84),Z582,Z582⟩,⟨(R (R Z1656 u80 80) u88 88),Z5732,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3688,(R Z7793 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4056 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1001 24),(R Z5010 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1946,Z6200,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z273,(R (R Z4227 u15 15) u79 79),Z273,Z273⟩,⟨Z1323,(R (R Z5222 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6428,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7438 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z488,Z4519,Z488,Z488⟩,⟨(R u93 Z1484 93),(R Z5339 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R (R Z6636 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,(R (R Z7613 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4770 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3756,(R (R Z7825 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4122 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1111 24),(R (R Z5068 u15 15) u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1972,(R (R Z6268 u44 44) u108 108),Z1972,Z1972⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7265 u44 44) u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4260 u84 84),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1357,(R (R Z5246 u15 15) u79 79),Z1357,Z1357⟩,⟨(R Z2183 u108 108),Z6512,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3211,(R (R (R Z7470 u44 44) u80 80) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z508,Z4563,Z508,Z508⟩,⟨Z1500,(R Z5376 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6716 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3575,Z7719,Z3575,Z3575⟩⟩,⟨⟨Z792,(R (R Z4797 u84 84) u126 126),Z792,Z792⟩,⟨(R u39 Z1771 39),Z6038,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2574,Z6966,Z2574,Z2574⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z4905 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R Z1840 u44 44),Z6106,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,(R Z7073 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z174,Z4168,Z174,Z174⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5148,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z2034 39),Z6350,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3018,(R (R Z7346 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z369 24),(R Z4327 u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1410,(R (R Z5279 u15 15) u79 79),Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6572,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3321,Z7517,Z3321,Z3321⟩⟩,⟨⟨Z562,Z4656,Z562,Z562⟩,⟨(R u93 Z1581 93),Z5526,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u108 108),(R Z6789 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3649,(R (R Z7769 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,(R (R Z4931 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1870 u108 108),Z6150,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2749 56),(R (R Z7156 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4203 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R (R Z5207 u15 15) u79 79) u84 84),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2071,Z6396,Z2071,Z2071⟩,⟨(R u124 Z3080 124),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4442,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1443 124),(R (R Z5317 u84 84) u86 86),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,Z7557,Z3373,Z3373⟩⟩,⟨⟨Z593,Z4744,Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5800 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3712,(R (R Z7800 u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1005,(R Z5027 u126 126),Z1005,Z1005⟩,⟨Z1950,Z6210,Z1950,Z1950⟩,⟨(R u39 Z2807 39),(R (R Z7208 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z284,(R (R Z4234 u15 15) u79 79),Z284,Z284⟩,⟨Z1330,(R (R Z5226 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2145,Z6438,Z2145,Z2145⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7448 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z495,Z4528,Z495,Z495⟩,⟨(R u93 Z1488 93),(R Z5345 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R (R Z6644 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,Z7624,Z3488,Z3488⟩⟩,⟨⟨Z694,(R (R Z4774 u15 15) u79 79),Z694,Z694⟩,⟨Z1751,(R (R Z6002 u44 44) u108 108),Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R Z6877 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3761,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1153 24),(R Z5074 u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1976,Z6284,Z1976,Z1976⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7274 u44 44) u108 108),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4274 u84 84),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1368,(R (R Z5252 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2187,Z6534,Z2187,Z2187⟩,⟨Z3237,(R Z7475 u80 80),Z3237,Z3237⟩⟩,⟨⟨Z512,(R Z4584 u126 126),Z512,Z512⟩,⟨(R u29 Z1505 29),(R Z5430 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R Z6749 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3585,Z7738,Z3585,Z3585⟩⟩,⟨⟨Z796,(R Z4806 u86 86),Z796,Z796⟩,⟨(R Z1812 u103 103),Z6050,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6996,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z934 u86 86),Z4911,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1850,Z6120,Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R Z7078 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z182,(R Z4183 u126 126),Z182,Z182⟩,⟨(R u24 Z1209 24),(R Z5176 u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6362,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3028 124),(R (R Z7370 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z380,(R Z4344 u86 86),Z380,Z380⟩,⟨Z1414,(R (R Z5293 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6578,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R Z7532 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z566,Z4676,Z566,Z566⟩,⟨(R u93 Z1594 93),Z5601,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6799 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3671,(R (R Z7779 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,(R Z4939 u84 84),Z993,Z993⟩,⟨(R u109 Z1906 109),Z6164,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7166 u64 64),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z255,(R (R Z4210 u15 15) u79 79),Z255,Z255⟩,⟨(R u93 Z1287 93),(R (R (R Z5211 u15 15) u79 79) u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6410,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3087 124),(R Z7408 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z460,(R Z4462 u126 126),Z460,Z460⟩,⟨Z1451,(R (R Z5322 u84 84) u86 86),Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z6612,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z7582,Z3382,Z3382⟩⟩,⟨⟨(R Z612 u80 80),Z4755,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5926 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3721,Z7804,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,(R (R Z5059 u15 15) u79 79),Z1009,Z1009⟩,⟨Z1961,Z6228,Z1961,Z1961⟩,⟨(R Z2835 u120 120),Z7221,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4247 u15 15) u79 79) u126 126),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1345,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1345,Z1345⟩,⟨(R Z2158 u44 44),(R Z6446 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7457 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z499,(R Z4547 u126 126),Z499,Z499⟩,⟨(R u93 Z1492 93),(R (R Z5361 u84 84) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,Z7706,Z3495,Z3495⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4779 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1758,Z6008,Z1758,Z1758⟩,⟨(R u113 Z2551 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3765,(R Z7845 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z150,Z4138,Z150,Z150⟩,⟨Z1167,(R Z5079 u84 84),Z1167,Z1167⟩,⟨(R u39 Z1987 39),(R Z6310 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2942,Z7284,Z2942,Z2942⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4292 u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1380,(R (R Z5258 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2204,(R (R Z6541 u44 44) u108 108),Z2204,Z2204⟩,⟨Z3260,(R (R Z7485 u64 64) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z533 u15 15),Z4596,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1509 29),(R Z5443 u86 86),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z6761,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3614,(R (R Z7748 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z802 u15 15),Z4816,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R Z1817 u103 103),Z6070,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z7010,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4850,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z6082,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7022,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z162,Z4151,Z162,Z162⟩,⟨(R Z1197 u88 88),Z5104,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1998 39),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2975 124),(R Z7299 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z358,(R Z4312 u84 84),Z358,Z358⟩,⟨Z1395,(R (R (R Z5266 u15 15) u79 79) u126 126),Z1395,Z1395⟩,⟨Z2229,Z6550,Z2229,Z2229⟩,⟨Z3300,Z7495,Z3300,Z3300⟩⟩,⟨⟨Z547,(R Z4615 u126 126),Z547,Z547⟩,⟨Z1553,(R Z5459 u86 86),Z1553,Z1553⟩,⟨(R Z2457 u44 44),(R Z6782 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3633,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3983 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R (R Z4923 u15 15) u79 79),Z962,Z962⟩,⟨Z1860,Z6136,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z7121 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4191 u15 15) u79 79) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R (R Z5197 u15 15) u79 79) u84 84),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2045,Z6378,Z2045,Z2045⟩,⟨(R u124 Z3033 124),(R (R Z7381 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4366 u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1421,(R (R (R Z5305 u15 15) u79 79) u126 126),Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z6588,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R (R Z7547 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z576,(R Z4732 u126 126),Z576,Z576⟩,⟨Z1645,Z5653,Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6807,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3680,(R Z7786 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4050,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,Z4981,Z998,Z998⟩,⟨Z1940,Z6192,Z1940,Z1940⟩,⟨Z2787,(R Z7188 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z267,(R (R Z4218 u15 15) u79 79),Z267,Z267⟩,⟨Z1309,(R (R (R Z5217 u15 15) u79 79) u86 86),Z1309,Z1309⟩,⟨(R u109 Z2116 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7419 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z477,Z4512,Z477,Z477⟩,⟨(R u29 Z1468 29),(R Z5330 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R (R Z6630 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3434,(R (R Z7605 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨Z2522,(R (R Z6865 u44 44) u108 108),Z2522,Z2522⟩,⟨Z3738,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4114 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z5064 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1968,Z6260,Z1968,Z1968⟩,⟨(R u56 Z2843 56),Z7251,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4254 u84 84) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1354,(R (R Z5240 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2179,(R (R Z6506 u44 44) u108 108),Z2179,Z2179⟩,⟨(R Z3181 u64 64),(R Z7464 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z504,Z4553,Z504,Z504⟩,⟨(R u93 Z1497 93),(R Z5372 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6676,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3505,(R (R Z7715 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z789,(R Z4786 u84 84),Z789,Z789⟩,⟨Z1763,(R Z6026 u64 64),Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6950,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R Z4874 u126 126),Z906,Z906⟩,⟨Z1831,Z6094,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z7033 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z166,Z4162,Z166,Z166⟩,⟨(R u24 Z1202 24),(R Z5125 u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z2031 39),(R Z6332 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2988 124),(R (R Z7313 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z364,(R Z4320 u86 86),Z364,Z364⟩,⟨Z1407,(R (R (R Z5275 u15 15) u79 79) u126 126),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6558,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3318,Z7513,Z3318,Z3318⟩⟩,⟨⟨(R Z559 u79 79),Z4651,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1566 29),(R Z5474 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R (R Z6786 u44 44) u80 80) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3642,Z7760,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3991 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z984 u84 84),(R (R Z4927 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1867,(R (R Z6144 u44 44) u108 108),Z1867,Z1867⟩,⟨(R u56 Z2736 56),(R (R Z7152 u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4195 u15 15) u79 79) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1218 24),(R (R (R Z5202 u15 15) u79 79) u84 84),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u56 Z2050 56),Z6386,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3044,(R Z7394 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u1 Z408 1),Z4426,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1439 u60 60),(R (R Z5314 u84 84) u86 86),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2316 109),(R Z6600 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3368,Z7552,Z3368,Z3368⟩⟩,⟨⟨(R Z587 u44 44),(R Z4736 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5736 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6813,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3707,(R (R Z7797 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1002 24),Z5014,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1947,Z6202,Z1947,Z1947⟩,⟨(R u56 Z2796 56),(R Z7198 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z275,(R (R Z4228 u15 15) u79 79),Z275,Z275⟩,⟨Z1327,(R (R Z5223 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2133,Z6430,Z2133,Z2133⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7445 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z489,Z4520,Z489,Z489⟩,⟨(R u93 Z1485 93),(R Z5340 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z6638 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R (R Z7616 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4771 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,Z5996,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6869,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3758,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4123 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R (R (R Z5071 u15 15) u79 79) u126 126),Z1114,Z1114⟩,⟨Z1973,Z6270,Z1973,Z1973⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7266,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z329,(R Z4262 u84 84),Z329,Z329⟩,⟨Z1358,(R (R Z5247 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2184 u108 108),Z6518,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3232 u64 64),(R (R (R Z7471 u44 44) u80 80) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z509,Z4572,Z509,Z509⟩,⟨(R u29 Z1501 29),(R (R Z5380 u84 84) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6726,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3578,Z7723,Z3578,Z3578⟩⟩,⟨⟨Z793,(R Z4799 u86 86),Z793,Z793⟩,⟨(R u39 Z1782 39),(R Z6042 u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2575,(R (R Z6985 u44 44) u108 108),Z2575,Z2575⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4906 u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1845,(R Z6110 u80 80),Z1845,Z1845⟩,⟨(R u56 Z2647 56),(R Z7074 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z176,Z4170,Z176,Z176⟩,⟨(R u24 Z1206 24),Z5150,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u39 Z2035 39),Z6352,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3020 u60 60),(R (R Z7355 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4331 u86 86),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1411,(R (R (R Z5283 u15 15) u79 79) u126 126),Z1411,Z1411⟩,⟨(R Z2240 u108 108),(R (R Z6573 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,Z7522,Z3325,Z3325⟩⟩,⟨⟨(R Z563 u79 79),(R Z4667 u126 126),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1583 93),Z5541,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6790 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3651,(R (R Z7776 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z990 24),(R (R Z4932 u15 15) u79 79),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6152,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2750 56),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4204 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5208 u15 15) u79 79) u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,(R Z6398 u64 64),Z2074,Z2074⟩,⟨(R u124 Z3082 124),(R Z7405 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1445,(R (R Z5318 u84 84) u86 86),Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z6606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,Z7558,Z3375,Z3375⟩⟩,⟨⟨Z594,(R (R Z4751 u15 15) u79 79),Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5816 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6834,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3716,(R (R Z7801 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1006 24),Z5028,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1951,Z6212,Z1951,Z1951⟩,⟨Z2828,Z7212,Z2828,Z2828⟩⟩,⟨⟨Z286,(R (R Z4235 u15 15) u79 79),Z286,Z286⟩,⟨Z1332,(R (R Z5228 u15 15) u79 79),Z1332,Z1332⟩,⟨Z2146,Z6440,Z2146,Z2146⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7453 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z496,Z4532,Z496,Z496⟩,⟨(R u93 Z1489 93),(R Z5352 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R (R Z6646 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,(R (R Z7690 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z695,(R (R Z4775 u15 15) u79 79),Z695,Z695⟩,⟨Z1753,(R (R Z6003 u44 44) u108 108),Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R Z6880 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3762,Z7833,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4130 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1154 24),(R Z5075 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1982 39),Z6288,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7276 u44 44) u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4278 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1369,(R (R Z5253 u15 15) u79 79),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z6536,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3242,(R Z7479 u80 80),Z3242,Z3242⟩⟩,⟨⟨Z515,Z4587,Z515,Z515⟩,⟨(R u29 Z1506 29),(R Z5434 u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6753,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3595,(R (R Z7741 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z797,(R (R Z4811 u86 86) u126 126),Z797,Z797⟩,⟨(R Z1813 u103 103),Z6062,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z7002 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z4912,Z936,Z936⟩,⟨Z1851,Z6126,Z1851,Z1851⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7081 u64 64) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z185,(R Z4184 u126 126),Z185,Z185⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5192 u126 126),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u39 Z2039 39),Z6366,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3029 124),Z7371,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z383,(R Z4350 u86 86),Z383,Z383⟩,⟨Z1415,(R (R (R Z5296 u15 15) u79 79) u126 126),Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z6580,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,Z7533,Z3335,Z3335⟩⟩,⟨⟨Z567,(R Z4688 u126 126),Z567,Z567⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u108 108),Z6800,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3672,(R (R Z7780 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z994 24),(R Z4941 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1920 u103 103),Z6178,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7169 u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z256,(R (R Z4211 u15 15) u79 79),Z256,Z256⟩,⟨(R u93 Z1292 93),(R (R (R Z5212 u15 15) u79 79) u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6412,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3089 124),(R (R Z7410 u64 64) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z466,Z4492,Z466,Z466⟩,⟨(R u124 Z1452 124),(R (R (R Z5325 u84 84) u86 86) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),Z6614,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,Z7583,Z3385,Z3385⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4756,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5939,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3722,Z7808,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4087,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z5060 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z6238,Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),Z7224,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z295,(R (R (R Z4248 u15 15) u79 79) u126 126),Z295,Z295⟩,⟨Z1347,(R (R Z5234 u15 15) u79 79),Z1347,Z1347⟩,⟨(R Z2159 u44 44),Z6494,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7460 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z500,(R Z4548 u126 126),Z500,Z500⟩,⟨(R u93 Z1493 93),(R Z5363 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6654,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4782 u15 15) u79 79) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1759,Z6010,Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R Z6932 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3767⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,⟨Z1187,(R Z5081 u84 84),Z1187,Z1187⟩,⟨(R u39 Z1989 39),(R Z6314 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2946,(R Z7286 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z353,(R Z4294 u84 84),Z353,Z353⟩,⟨Z1382,(R (R Z5259 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2209,(R (R Z6542 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3261,(R (R Z7487 u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z536,Z4600,Z536,Z536⟩,⟨(R u29 Z1510 29),(R Z5454 u86 86),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6768,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3615,(R (R Z7749 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4825,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R Z6074 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z7011,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4852,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z6084,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7026 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z163,Z4152,Z163,Z163⟩,⟨(R Z1198 u88 88),Z5116,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2001 39),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2976 124),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4314 u86 86),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1396,(R (R Z5267 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2230,Z6552,Z2230,Z2230⟩,⟨(R u124 Z3309 124),Z7496,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z548,(R Z4616 u126 126),Z548,Z548⟩,⟨(R u29 Z1554 29),(R (R Z5462 u86 86) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6783 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3635,Z7754,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3984 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R (R Z4924 u15 15) u79 79),Z979,Z979⟩,⟨Z1863,Z6138,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4192 u15 15) u79 79) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1215 24),(R (R (R Z5198 u15 15) u79 79) u84 84),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u56 Z2046 56),Z6380,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3034 124),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4368 u86 86),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1425,(R (R Z5306 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6590,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R (R Z7548 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z577,Z4733,Z577,Z577⟩,⟨(R (R Z1653 u80 80) u88 88),Z5654,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3682,Z7787,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4054 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z4982,Z999,Z999⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7191 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z268,(R (R Z4219 u15 15) u79 79),Z268,Z268⟩,⟨Z1321,(R (R (R (R Z5220 u15 15) u79 79) u86 86) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3100 124),(R Z7436 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z478,Z4514,Z478,Z478⟩,⟨(R u29 Z1475 29),(R Z5331 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),(R (R Z6632 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3452,Z7606,Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4768 u15 15) u79 79) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3739,(R (R Z7823 u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4116 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R (R Z5066 u15 15) u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,(R (R Z6265 u44 44) u108 108),Z1969,Z1969⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7258 u44 44) u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z300,(R (R Z4256 u84 84) u86 86),Z300,Z300⟩,⟨Z1355,(R (R Z5241 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2180,(R (R Z6508 u44 44) u108 108),Z2180,Z2180⟩,⟨(R Z3182 u64 64),(R (R (R Z7468 u44 44) u80 80) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z506,Z4556,Z506,Z506⟩,⟨(R u93 Z1498 93),(R Z5373 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2381 u126 126),Z6690,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3506,(R (R Z7716 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z790,(R Z4788 u84 84),Z790,Z790⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z4903 u126 126),Z907,Z907⟩,⟨Z1834,(R Z6098 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z167,Z4163,Z167,Z167⟩,⟨(R u24 Z1203 24),Z5141,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z2032 39),(R Z6334 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2997 u126 126),(R (R Z7325 u44 44) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4322 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1408,(R (R Z5276 u15 15) u79 79),Z1408,Z1408⟩,⟨(R Z2237 u108 108),(R Z6566 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3319,(R (R Z7515 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z560 u79 79),Z4652,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1568 29),(R Z5480 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2469,(R Z6787 u80 80),Z2469,Z2469⟩,⟨Z3644,(R Z7762 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3992 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),(R (R Z4928 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1868 u108 108),Z6146,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2745 56),(R (R Z7153 u44 44) u108 108),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z218,(R (R (R Z4196 u15 15) u79 79) u86 86),Z218,Z218⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R (R Z5203 u15 15) u79 79) u84 84),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2067,Z6392,Z2067,Z2067⟩,⟨Z3051,(R Z7398 u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z434 65),Z4430,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,(R (R Z5315 u84 84) u86 86),Z1440,Z1440⟩,⟨(R u109 Z2317 109),(R (R Z6601 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3370,Z7553,Z3370,Z3370⟩⟩,⟨⟨(R Z590 u44 44),Z4738,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5745 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6815,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3708,(R (R Z7798 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u86 86),Z88,Z88⟩,⟨Z1003,Z5022,Z1003,Z1003⟩,⟨Z1948,(R (R Z6206 u44 44) u108 108),Z1948,Z1948⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7199 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z277,(R (R Z4231 u15 15) u79 79),Z277,Z277⟩,⟨Z1328,(R (R Z5224 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z491,Z4526,Z491,Z491⟩,⟨(R u93 Z1486 93),(R Z5341 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z6640 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3471,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z671,(R (R Z4772 u15 15) u79 79),Z671,Z671⟩,⟨Z1749,Z5998,Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6874,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3759,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4124 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5072 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1974,Z6272,Z1974,Z1974⟩,⟨(R u56 Z2852 56),(R (R Z7272 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z332,(R Z4264 u84 84),Z332,Z332⟩,⟨Z1359,(R (R Z5248 u15 15) u79 79),Z1359,Z1359⟩,⟨(R Z2185 u108 108),Z6524,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3234 u64 64),(R (R (R Z7472 u44 44) u80 80) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z510,(R Z4582 u126 126),Z510,Z510⟩,⟨(R u29 Z1503 29),(R Z5381 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),(R Z6733 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3581,(R (R Z7734 u44 44) u108 108),Z3581,Z3581⟩⟩,⟨⟨Z794,(R Z4802 u86 86),Z794,Z794⟩,⟨(R u39 Z1783 39),Z6046,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4907,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1847,Z6114,Z1847,Z1847⟩,⟨(R Z2652 u60 60),(R (R (R Z7075 u44 44) u80 80) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z178,Z4172,Z178,Z178⟩,⟨(R u24 Z1207 24),Z5158,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6358,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3023 u60 60),Z7357,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4334 u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1412,(R (R Z5284 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2241,(R (R Z6574 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3326,(R (R Z7524 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z564 u79 79),(R Z4668 u126 126),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1590 93),Z5576,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6793,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3653,(R (R Z7777 u44 44) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R (R (R Z4935 u15 15) u79 79) u126 126),Z991,Z991⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6154,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2754,(R Z7162 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z244,(R (R Z4207 u15 15) u79 79),Z244,Z244⟩,⟨(R u93 Z1281 93),(R (R (R Z5209 u15 15) u79 79) u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6406,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3083 124),(R Z7406 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z455,Z4451,Z455,Z455⟩,⟨(R u124 Z1446 124),(R (R Z5320 u84 84) u86 86),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6608,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3376,(R Z7560 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z4752 u84 84),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5879,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3718,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1007 24),(R (R (R Z5057 u15 15) u79 79) u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1954,Z6218,Z1954,Z1954⟩,⟨Z2831,(R Z7214 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z288,(R (R Z4236 u15 15) u79 79),Z288,Z288⟩,⟨Z1336,(R (R Z5229 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2156,Z6442,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z497,Z4536,Z497,Z497⟩,⟨(R u93 Z1490 93),(R Z5353 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,(R (R Z7698 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z696,(R (R Z4777 u15 15) u79 79),Z696,Z696⟩,⟨Z1755,(R (R Z6004 u44 44) u108 108),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6886 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3763,(R Z7836 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1155 24),(R Z5076 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1983 39),(R Z6294 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4286 u84 84),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1370,(R (R (R Z5256 u15 15) u79 79) u126 126),Z1370,Z1370⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨Z3244,(R Z7480 u80 80),Z3244,Z3244⟩⟩,⟨⟨Z522,Z4588,Z522,Z522⟩,⟨(R u29 Z1507 29),(R Z5436 u86 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3596,Z7742,Z3596,Z3596⟩⟩,⟨⟨(R Z798 u15 15),(R Z4812 u86 86),(R Z798 u15 15),(R Z798 u15 15)⟩,⟨(R Z1814 u103 103),Z6066,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z7004,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3970,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z4919 u126 126),Z941,Z941⟩,⟨Z1854,Z6130,Z1854,Z1854⟩,⟨(R u49 Z2687 49),(R (R Z7088 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4187,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R (R Z5193 u15 15) u79 79) u84 84) u86 86),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6368,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3030 124),(R (R Z7377 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z386,(R Z4352 u86 86),Z386,Z386⟩,⟨Z1416,(R (R Z5297 u15 15) u79 79),Z1416,Z1416⟩,⟨(R u45 Z2301 45),Z6582,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,Z7534,Z3337,Z3337⟩⟩,⟨⟨Z570,Z4692,Z570,Z570⟩,⟨(R u24 Z1620 24),Z5610,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3674,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z995 24),(R Z4957 u86 86),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1924,Z6180,Z1924,Z1924⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z7175,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z261,(R (R Z4212 u15 15) u79 79),Z261,Z261⟩,⟨(R u93 Z1299 93),(R (R (R Z5213 u15 15) u79 79) u86 86),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R u124 Z3091 124),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z471,Z4496,Z471,Z471⟩,⟨(R u124 Z1455 124),(R (R Z5326 u84 84) u86 86),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3386,(R (R Z7590 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4757,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3733,(R (R Z7818 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z5061 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z6242,Z1963,Z1963⟩,⟨(R (R Z2837 u103 103) u120 120),Z7240,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4250 u15 15) u79 79),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1348,(R (R Z5236 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2161,Z6498,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z501,Z4550,Z501,Z501⟩,⟨(R u93 Z1494 93),(R Z5364 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6656,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3500,(R (R Z7712 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4783 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1760,Z6012,Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R Z6936 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩⟩,⟨⟨⟨Z158,Z4144,Z158,Z158⟩,⟨Z1193,(R Z5089 u86 86),Z1193,Z1193⟩,⟨(R u39 Z1990 39),(R Z6316 u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2952,(R Z7289 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z354,(R Z4296 u84 84),Z354,Z354⟩,⟨Z1383,(R (R Z5261 u15 15) u79 79),Z1383,Z1383⟩,⟨(R Z2210 u44 44),(R (R Z6544 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3263,Z7490,Z3263,Z3263⟩⟩,⟨⟨Z541,Z4602,Z541,Z541⟩,⟨(R u93 Z1527 93),(R Z5455 u86 86),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R (R Z6772 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3618,(R (R Z7750 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4827,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,(R (R Z6076 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4854,Z883,Z883⟩,⟨Z1828,Z6086,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z7027,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z164,Z4155,Z164,Z164⟩,⟨(R Z1199 u88 88),Z5117,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2002 39),(R Z6326 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2986 124),(R Z7303 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u24 Z361 24),(R Z4316 u86 86),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1402,(R (R Z5268 u15 15) u79 79),Z1402,Z1402⟩,⟨Z2232,Z6554,Z2232,Z2232⟩,⟨(R (R Z3314 u120 120) u126 126),Z7498,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z554,Z4619,Z554,Z554⟩,⟨(R u29 Z1555 29),(R Z5463 u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2459 u64 64),(R Z6784 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3639,(R Z7758 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,(R Z3986 u84 84),Z35,Z35⟩,⟨Z980,(R (R Z4925 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1865 u108 108),Z6140,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,(R (R Z7138 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4193 u15 15) u79 79) u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R (R Z5199 u15 15) u79 79) u84 84),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 Z2047 56),Z6382,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3035 124),Z7383,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4382,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1427,(R (R (R Z5312 u15 15) u79 79) u126 126),Z1427,Z1427⟩,⟨(R u109 Z2314 109),Z6594,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R (R Z7550 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z579,(R (R Z4734 u15 15) u79 79),Z579,Z579⟩,⟨(R Z1655 u80 80),Z5656,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3684,(R Z7790 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4055 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1000 24),Z5005,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1945,Z6198,Z1945,Z1945⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7194 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z270,(R (R Z4220 u15 15) u79 79),Z270,Z270⟩,⟨Z1322,(R (R (R Z5221 u15 15) u79 79) u86 86),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z486,Z4518,Z486,Z486⟩,⟨(R u29 Z1483 29),(R (R Z5338 u84 84) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R (R Z6634 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,(R (R Z7612 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4769 u15 15) u79 79) u86 86),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1735,Z5990,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3741,(R (R Z7824 u44 44) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),(R (R Z5067 u15 15) u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1971,(R (R Z6266 u44 44) u108 108),Z1971,Z1971⟩,⟨(R u56 Z2846 56),Z7260,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4258 u84 84),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1356,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1356,Z1356⟩,⟨Z2182,Z6510,Z2182,Z2182⟩,⟨Z3183,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z507,Z4562,Z507,Z507⟩,⟨(R u93 Z1499 93),(R Z5375 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6694,Z2382,Z2382⟩,⟨Z3566,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z791,(R Z4790 u84 84),Z791,Z791⟩,⟨(R u39 Z1770 39),Z6034,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R (R Z4904 u15 15) u79 79),Z929,Z929⟩,⟨Z1837,Z6102,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7069 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z172,Z4164,Z172,Z172⟩,⟨(R u24 Z1204 24),Z5142,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6336 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2999,Z7345,Z2999,Z2999⟩⟩,⟨⟨(R u24 Z367 24),(R Z4326 u86 86),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1409,(R (R Z5278 u15 15) u79 79),Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6570,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,Z7516,Z3320,Z3320⟩⟩,⟨⟨(R Z561 u79 79),Z4655,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1580 93),(R (R Z5508 u86 86) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,(R Z6788 u80 80),Z2475,Z2475⟩,⟨Z3645,(R Z7765 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R (R Z4930 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1869 u108 108),Z6148,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2748 56),(R (R Z7154 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4198 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R (R (R Z5206 u15 15) u79 79) u84 84) u126 126),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2069,Z6394,Z2069,Z2069⟩,⟨(R u124 Z3079 124),(R Z7400 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1442,(R (R Z5316 u84 84) u86 86),Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R (R Z6602 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,(R Z7556 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z591 u44 44),Z4740,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1659,(R Z5752 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3710,(R (R Z7799 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4064 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,Z5023,Z1004,Z1004⟩,⟨Z1949,(R (R Z6208 u44 44) u108 108),Z1949,Z1949⟩,⟨(R u39 Z2804 39),(R (R Z7201 u64 64) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z282,(R (R Z4232 u15 15) u79 79),Z282,Z282⟩,⟨Z1329,(R (R Z5225 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2144,Z6436,Z2144,Z2144⟩,⟨Z3105,(R Z7447 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z492,Z4527,Z492,Z492⟩,⟨(R u93 Z1487 93),(R Z5342 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R (R Z6642 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3472,Z7618,Z3472,Z3472⟩⟩,⟨⟨Z682,(R (R Z4773 u15 15) u79 79),Z682,Z682⟩,⟨Z1750,(R (R Z6001 u44 44) u108 108),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6875,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3760,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1149 24),(R (R Z5073 u84 84) u86 86),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,Z6278,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7273 u44 44) u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4270 u84 84),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1360,(R (R Z5249 u15 15) u79 79),Z1360,Z1360⟩,⟨(R Z2186 u108 108),Z6528,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z511,(R Z4583 u126 126),Z511,Z511⟩,⟨(R u29 Z1504 29),(R (R Z5388 u84 84) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6743,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3582,Z7735,Z3582,Z3582⟩⟩,⟨⟨Z795,(R Z4804 u86 86),Z795,Z795⟩,⟨Z1789,Z6048,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6995,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z4910,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1848,Z6118,Z1848,Z1848⟩,⟨(R u124 Z2662 124),(R Z7077 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z180,(R Z4182 u126 126),Z180,Z180⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5163 u126 126),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z2037 39),Z6360,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3026 124),(R (R Z7363 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4336 u86 86),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1413,(R (R Z5292 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,Z7526,Z3331,Z3331⟩⟩,⟨⟨Z565,Z4671,Z565,Z565⟩,⟨(R u93 Z1592 93),Z5587,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),Z6795,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3656,(R (R Z7778 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,(R (R Z4936 u15 15) u79 79),Z992,Z992⟩,⟨(R u109 Z1905 109),Z6156,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7163,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z247,(R (R Z4208 u15 15) u79 79),Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R (R Z5210 u15 15) u79 79) u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6408,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3085 124),(R Z7407 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨(R u124 Z1449 124),(R (R Z5321 u84 84) u86 86),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),Z6610,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,Z7580,Z3378,Z3378⟩⟩,⟨⟨Z605,(R Z4753 u86 86),Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5899,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6843,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3719,Z7803,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z5058 u15 15) u79 79) u86 86),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7220 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z291,(R (R (R Z4246 u15 15) u79 79) u126 126),Z291,Z291⟩,⟨Z1341,(R (R Z5230 u15 15) u79 79),Z1341,Z1341⟩,⟨(R Z2157 u44 44),Z6444,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7455 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z498,(R Z4546 u126 126),Z498,Z498⟩,⟨(R u93 Z1491 93),(R Z5354 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3493,(R (R Z7705 u44 44) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4778 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1756,Z6006,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6896,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3764,(R Z7839 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,⟨(R u24 Z1158 24),(R Z5077 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1984 39),(R Z6298 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),Z7281,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4288 u84 84),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1374,(R (R Z5257 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2203,Z6540,Z2203,Z2203⟩,⟨Z3258,(R (R Z7482 u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z528,Z4595,Z528,Z528⟩,⟨(R u29 Z1508 29),(R Z5437 u86 86),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6759,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3613,Z7743,Z3613,Z3613⟩⟩,⟨⟨(R Z799 u15 15),Z4815,(R Z799 u15 15),(R Z799 u15 15)⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3980,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,(R (R (R Z4921 u15 15) u79 79) u84 84),Z959,Z959⟩,⟨Z1856,Z6132,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7089,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z189,Z4188,Z189,Z189⟩,⟨(R u24 Z1212 24),(R (R (R Z5194 u15 15) u79 79) u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2042 56),(R (R Z6374 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3031 124),(R (R Z7378 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z392,(R (R Z4362 u86 86) u126 126),Z392,Z392⟩,⟨Z1418,(R (R (R Z5301 u15 15) u79 79) u126 126),Z1418,Z1418⟩,⟨(R u45 Z2302 45),Z6584,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,(R (R Z7539 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z571,(R Z4703 u126 126),Z571,Z571⟩,⟨(R u24 Z1623 24),Z5618,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2493 49),Z6803,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3675,Z7783,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z996 24),(R (R Z4964 u86 86) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1936,Z6182,Z1936,Z1936⟩,⟨(R (R Z2785 u86 86) u126 126),Z7177,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z262,(R (R Z4215 u15 15) u79 79),Z262,Z262⟩,⟨Z1304,(R (R (R Z5215 u15 15) u79 79) u86 86),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6416,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3093 124),(R Z7417 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z472,(R Z4506 u126 126),Z472,Z472⟩,⟨(R u124 Z1458 124),(R Z5328 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),Z6618,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,Z7592,Z3422,Z3422⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4759,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5970 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3735,(R (R Z7819 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),(R (R Z5062 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1966,Z6250,Z1966,Z1966⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7241 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4251 u15 15) u79 79),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1350,(R (R Z5237 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2170,Z6500,Z2170,Z2170⟩,⟨(R Z3179 u64 64),(R Z7462 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z502,Z4551,Z502,Z502⟩,⟨(R u93 Z1495 93),(R Z5366 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6658,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,(R (R Z7713 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z722,(R (R Z4784 u84 84) u86 86),Z722,Z722⟩,⟨Z1761,Z6014,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z6941 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3793⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,⟨(R Z1195 u88 88),(R Z5091 u86 86),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1995 39),(R Z6318 u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2965,(R Z7292 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z355,(R (R Z4306 u84 84) u126 126),Z355,Z355⟩,⟨Z1388,(R (R Z5262 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2211 u44 44),Z6546,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3296 124),Z7492,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z542,Z4603,Z542,Z542⟩,⟨(R u93 Z1529 93),(R Z5457 u86 86),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2450,(R Z6779 u80 80),Z2450,Z2450⟩,⟨Z3619,(R (R Z7751 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4831,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28655 ok28655)
